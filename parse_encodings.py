"""Extract instruction encodings from ARM XML spec into jib2smt format.

For each encoding, produces a line like:
  ADD_32_addsub_imm 0 0 0 100010 sh:1 imm12:12 Rn:5 Rd:5

Mode fields (non-data fields with free bits, e.g. Q, size, sz, opc) are
expanded into all valid concrete combinations. Data fields (registers,
immediates) remain symbolic.
"""

import xml.etree.ElementTree as ET
import sys
from pathlib import Path

XML_DIR = Path(__file__).parent / "../ISA_A64_xml_A_profile-2025-12/ISA_A64_xml_A_profile-2025-12"

SKIP_CLASSES = {"system", "sve", "sve2", "mortlach", "mortlach2"}

# M1 features (ARMv8.5-A baseline + extensions from sysctl)
M1_FEATURES = {
    # ARMv8.0 baseline
    "FEAT_AdvSIMD", "FEAT_FP", "FEAT_EL0", "FEAT_EL1", "FEAT_EL2", "FEAT_EL3",
    "FEAT_AA64EL0", "FEAT_AA64EL1", "FEAT_AA64EL2", "FEAT_AA64EL3",
    # ARMv8.1
    "FEAT_CRC32", "FEAT_LSE", "FEAT_RDM", "FEAT_PAN", "FEAT_VHE", "FEAT_LOR",
    # ARMv8.2
    "FEAT_DotProd", "FEAT_FP16", "FEAT_FHM", "FEAT_SHA1", "FEAT_SHA256",
    "FEAT_SHA3", "FEAT_SHA512", "FEAT_AES", "FEAT_PMULL", "FEAT_RAS",
    "FEAT_DPB", "FEAT_UAO",
    # ARMv8.3
    "FEAT_FCMA", "FEAT_JSCVT", "FEAT_LRCPC", "FEAT_PAuth", "FEAT_PACIMP",
    # ARMv8.4
    "FEAT_DIT", "FEAT_FlagM", "FEAT_LRCPC2", "FEAT_LSE2",
    # ARMv8.5
    "FEAT_FlagM2", "FEAT_FRINTTS", "FEAT_SB", "FEAT_SSBS", "FEAT_DPB2",
    "FEAT_CSV2", "FEAT_CSV3", "FEAT_BTI",
}

# Fields that stay symbolic (registers, immediates, data)
DATA_FIELD_PREFIXES = ("R", "imm", "simm")
DATA_FIELDS = {"nzcv", "b5", "b40", "a", "b", "c", "d", "e", "f", "g", "h",
               "scale", "immr", "imms", "immh", "immb", "immlo", "immhi"}


def eval_feature_expr(expr):
    if "&&" in expr:
        return all(eval_feature_expr(p.strip()) for p in expr.split("&&"))
    if "||" in expr:
        return any(eval_feature_expr(p.strip()) for p in expr.split("||"))
    feat = expr.strip()
    if not feat:
        return True
    return feat in M1_FEATURES


def is_data_field(name):
    if name in DATA_FIELDS:
        return True
    return any(name.startswith(p) for p in DATA_FIELD_PREFIXES)


def parse_constraint(constraint_str):
    """Parse '!= PATTERN' into a list of excluded bit patterns (each a list of ints).
    'x' in the pattern is a wildcard that matches both 0 and 1."""
    if not constraint_str or not constraint_str.startswith("!="):
        return []
    pattern = constraint_str[2:].strip()
    excluded = []
    def expand(pos, current):
        if pos == len(pattern):
            excluded.append(current[:])
            return
        c = pattern[pos]
        if c == 'x':
            expand(pos + 1, current + [0])
            expand(pos + 1, current + [1])
        else:
            expand(pos + 1, current + [int(c)])
    expand(0, [])
    return excluded


def parse_box(box):
    """Parse a <box> element into (name_or_None, width, bits, excluded).
    bits is a list of '0'/'1'/None per bit position.
    excluded is a list of forbidden concrete bit patterns (lists of ints)."""
    width = int(box.get("width", "1"))
    name = box.get("name") if box.get("usename") else None
    excluded = parse_constraint(box.get("constraint", ""))
    cs = box.findall("c")
    if len(cs) == 1 and cs[0].get("colspan"):
        return (name, width, [None] * width, excluded)
    elif len(cs) == width:
        bits = []
        for c in cs:
            t = (c.text or "").strip()
            bits.append(t if t in ("0", "1") else None)
        return (name, width, bits, excluded)
    else:
        return (name, width, [None] * width, excluded)


def parse_regdiagram(regdiagram):
    return [parse_box(box) for box in regdiagram.findall("box")]


def apply_encoding_overrides(base_fields, encoding):
    """Apply per-encoding box overrides, merging bit-by-bit.
    Constraints from the encoding override those from the base diagram."""
    overrides = {}
    override_constraints = {}
    for box in encoding.findall("box"):
        name = box.get("name")
        if name is None:
            continue
        cs = box.findall("c")
        width = int(box.get("width", "1"))
        excluded = parse_constraint(box.get("constraint", ""))
        if excluded:
            override_constraints[name] = excluded
        if len(cs) == width:
            bits = []
            for c in cs:
                t = (c.text or "").strip()
                bits.append(t if t in ("0", "1") else None)
            overrides[name] = bits

    result = []
    for name, width, base_bits, base_excluded in base_fields:
        excluded = override_constraints.get(name, base_excluded)
        if name and name in overrides:
            merged = []
            for base, ovr in zip(base_bits, overrides[name]):
                merged.append(ovr if ovr is not None else base)
            result.append((name, width, merged, excluded))
        else:
            result.append((name, width, base_bits, excluded))
    return result


def matches_pattern(bits_ints, pattern):
    """Return True if bits_ints (list of ints) matches excluded pattern."""
    return all(p == b for p, b in zip(pattern, bits_ints))


def is_excluded(bits_ints, excluded):
    return any(matches_pattern(bits_ints, p) for p in excluded)


def expand_modes(enc_name, fields):
    """Expand mode fields into all valid concrete values, yielding (suffix, fields) pairs."""
    mode_indices = []
    for i, (name, width, bits, excluded) in enumerate(fields):
        if name and not is_data_field(name) and any(b is None for b in bits):
            mode_indices.append(i)

    if not mode_indices:
        yield "", fields
        return

    def recurse(idx, current_fields, suffix_parts):
        if idx == len(mode_indices):
            yield "_".join(suffix_parts), list(current_fields)
            return
        i = mode_indices[idx]
        name, width, bits, excluded = current_fields[i]
        # Enumerate free bits only; fixed bits are already set
        free_indices = [j for j, b in enumerate(bits) if b is None]
        for val in range(1 << len(free_indices)):
            concrete = list(bits)
            for bit_pos, free_idx in enumerate(free_indices):
                concrete[free_idx] = str((val >> (len(free_indices) - 1 - bit_pos)) & 1)
            bits_ints = [int(b) for b in concrete]
            if is_excluded(bits_ints, excluded):
                continue
            new_fields = list(current_fields)
            new_fields[i] = (name, width, concrete, excluded)
            val_str = "".join(str(b) for b in bits_ints)
            yield from recurse(idx + 1, new_fields, suffix_parts + [f"{name}{val_str}"])

    yield from recurse(0, fields, [])


def fields_to_encoding_str(fields):
    """Convert field list to encoding string."""
    parts = []
    for name, width, bits, _excluded in fields:
        if all(b is not None for b in bits):
            for b in bits:
                parts.append(b)
        elif all(b is None for b in bits):
            if name:
                parts.append(f"{name}:{width}")
            else:
                parts.append(f"_{width}")
        else:
            i = 0
            while i < len(bits):
                if bits[i] is not None:
                    parts.append(bits[i])
                    i += 1
                else:
                    j = i
                    while j < len(bits) and bits[j] is None:
                        j += 1
                    sym_width = j - i
                    if sym_width == width and name:
                        parts.append(f"{name}:{sym_width}")
                    else:
                        parts.append(f"{name}_{i}:{sym_width}" if name else f"_{sym_width}")
                    i = j
    return " ".join(parts)


def parse_file(xml_path):
    tree = ET.parse(xml_path)
    root = tree.getroot()

    if root.get("type") != "instruction":
        return []

    results = []
    for iclass in root.iter("iclass"):
        instr_class = None
        for dv in iclass.findall("docvars/docvar"):
            if dv.get("key") == "instr-class":
                instr_class = dv.get("value")
        if instr_class in SKIP_CLASSES:
            continue

        arch_variants = iclass.find("arch_variants")
        if arch_variants is not None:
            skip = False
            for av in arch_variants.findall("arch_variant"):
                feat = av.get("feature", "")
                if feat and not eval_feature_expr(feat):
                    skip = True
                    break
            if skip:
                continue

        regdiagram = iclass.find("regdiagram")
        if regdiagram is None:
            continue
        base_fields = parse_regdiagram(regdiagram)

        for enc in iclass.findall("encoding"):
            enc_name = enc.get("name")
            fields = apply_encoding_overrides(base_fields, enc)
            for suffix, expanded in expand_modes(enc_name, fields):
                full_name = f"{enc_name}_{suffix}" if suffix else enc_name
                enc_str = fields_to_encoding_str(expanded)
                results.append((full_name, enc_str))

    return results


def main():
    all_encodings = []
    for xml_file in sorted(XML_DIR.glob("*.xml")):
        all_encodings.extend(parse_file(xml_file))

    for name, enc in all_encodings:
        print(f"{name}\t{enc}")

    print(f"# Total: {len(all_encodings)} encodings", file=sys.stderr)


if __name__ == "__main__":
    main()
