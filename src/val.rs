use std::collections::HashMap;
use std::fmt;
use std::rc::Rc;

use isla_lib::ir::Name;
pub use rug::Integer as BigInt;
use rug::Integer;
pub use rug::Rational;

/// Concrete bitvector with arbitrary width.
/// Also used for booleans: `true` = 1-bit 1, `false` = 1-bit 0.
#[derive(Clone, PartialEq, Eq)]
pub struct Bv {
    width: u32,
    data: Integer,
}

pub fn bv_true() -> Bv {
    Bv {
        width: 1,
        data: Integer::from(1u64),
    }
}

pub fn bv_false() -> Bv {
    Bv {
        width: 1,
        data: Integer::new(),
    }
}

impl Bv {
    pub fn zeros(width: u32) -> Self {
        Bv {
            width,
            data: Integer::new(),
        }
    }

    pub fn from_u64(val: u64, width: u32) -> Self {
        let mut bv = Bv {
            width,
            data: Integer::from(val),
        };
        bv.mask_top();
        bv
    }

    pub fn from_bool(b: bool) -> Self {
        if b { bv_true() } else { bv_false() }
    }

    pub fn width(&self) -> u32 {
        self.width
    }

    pub fn is_zero(&self) -> bool {
        self.data == 0
    }

    pub fn to_bigint(&self) -> BigInt {
        self.data.clone()
    }

    pub fn bit(&self, i: u32) -> bool {
        self.data.get_bit(i)
    }

    pub fn set_bit(&mut self, i: u32, val: bool) {
        self.data.set_bit(i, val);
    }

    pub fn mask_top(&mut self) {
        self.data = std::mem::take(&mut self.data).keep_bits(self.width);
    }

    pub fn slice(&self, lo: u32, len: u32) -> Self {
        Bv::get_slice_int(len, &self.data, lo)
    }

    pub fn update_subrange(&self, lo: u32, val: &Bv) -> Self {
        let mut result = self.clone();
        for i in 0..val.width {
            result.set_bit(lo + i, val.bit(i));
        }
        result
    }

    pub fn append(&self, other: &Bv) -> Self {
        Bv {
            width: self.width + other.width,
            data: (self.data.clone() << other.width) | other.data.clone(),
        }
    }

    pub fn zero_extend(&self, new_width: u32) -> Self {
        assert!(
            new_width >= self.width,
            "zero_extend: new_width {} < current width {}",
            new_width,
            self.width
        );
        Bv {
            data: self.data.clone(),
            width: new_width,
        }
    }

    pub fn lower_u64(&self) -> u64 {
        self.data.clone().keep_bits(64).to_u64().unwrap()
    }

    pub fn unsigned(&self) -> BigInt {
        self.data.clone()
    }

    pub fn signed(&self) -> BigInt {
        if self.width == 0 {
            return BigInt::new();
        }
        let u = self.unsigned();
        if self.bit(self.width - 1) {
            u - (BigInt::from(1) << self.width)
        } else {
            u
        }
    }

    pub fn not(&self) -> Self {
        let mut data = (Integer::from(1u64) << self.width) - 1u64;
        data ^= &self.data;
        Bv {
            width: self.width,
            data,
        }
    }

    pub fn and(&self, other: &Bv) -> Self {
        let mut data = self.data.clone();
        data &= &other.data;
        Bv {
            width: self.width,
            data,
        }
    }

    pub fn or(&self, other: &Bv) -> Self {
        let mut data = self.data.clone();
        data |= &other.data;
        Bv {
            width: self.width,
            data,
        }
    }

    pub fn xor(&self, other: &Bv) -> Self {
        let mut data = self.data.clone();
        data ^= &other.data;
        Bv {
            width: self.width,
            data,
        }
    }

    pub fn add(&self, other: &Bv) -> Self {
        let mut data = self.data.clone();
        data += &other.data;
        let data = data.keep_bits(self.width);
        Bv {
            width: self.width,
            data,
        }
    }

    pub fn sub(&self, other: &Bv) -> Self {
        let mut data = self.data.clone();
        data -= &other.data;
        let data = data.keep_bits(self.width);
        Bv {
            width: self.width,
            data,
        }
    }

    pub fn shift_left(&self, amount: u32) -> Self {
        let mut data = self.data.clone();
        data <<= amount;
        let data = data.keep_bits(self.width);
        Bv {
            width: self.width,
            data,
        }
    }

    pub fn shift_right(&self, amount: u32) -> Self {
        let mut data = self.data.clone();
        data >>= amount;
        Bv {
            width: self.width,
            data,
        }
    }

    pub fn arith_shift_right(&self, amount: u32) -> Self {
        let mut result = self.shift_right(amount);
        if self.width > 0 && self.bit(self.width - 1) {
            for i in self.width.saturating_sub(amount)..self.width {
                result.set_bit(i, true);
            }
        }
        result
    }

    pub fn leading_zeros(&self) -> u32 {
        self.width.saturating_sub(self.data.significant_bits())
    }

    pub fn get_slice_int(len: u32, int_val: &BigInt, start: u32) -> Self {
        let mut result = Bv {
            width: len,
            data: int_val.clone() >> start,
        };
        result.mask_top();
        result
    }
}

impl fmt::Debug for Bv {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.width <= 64 {
            write!(f, "#{}x{:x}", self.width, self.lower_u64())
        } else {
            write!(f, "#{}", self.width)?;
            write!(f, "x")?;
            let hex_digits = self.width.div_ceil(4);
            for d in (0..hex_digits).rev() {
                let mut nibble = 0u8;
                for b in 0..4 {
                    let bit = d * 4 + b;
                    if bit < self.width && self.bit(bit) {
                        nibble |= 1 << b;
                    }
                }
                write!(f, "{:x}", nibble)?;
            }
            Ok(())
        }
    }
}

/// Runtime value — either concrete or symbolic.
#[derive(Clone, Debug, PartialEq)]
pub enum Val {
    Uninitialized,
    Int(BigInt),
    Bits(Bv),
    Unit,
    String(String),
    Enum(Name),
    Struct(HashMap<Name, Val>),
    Ctor(Name, Box<Val>),
    Vec(Vec<Val>),
    List(Vec<Val>),
    Real(Rational),
    SymBv(BvExpr),
    SymInt(IntExpr),
    SymReal(RealExpr),
}

/// Wrap a BvExpr as a Val, collapsing Lit back to concrete.
pub fn sym_bv(e: BvExpr) -> Val {
    match e {
        BvExpr::Lit(bv) => Val::Bits(bv),
        e => Val::SymBv(e),
    }
}

/// Wrap an IntExpr as a Val, collapsing Lit back to concrete.
pub fn sym_int(e: IntExpr) -> Val {
    match e {
        IntExpr::Lit(n) => Val::Int(n),
        e => Val::SymInt(e),
    }
}

impl Val {
    pub fn is_true(&self) -> Option<bool> {
        match self {
            Val::Bits(bv) => Some(!bv.is_zero()),
            Val::SymBv(e) => bv_is_true(e),
            _ => None,
        }
    }

    pub fn as_int(&self) -> Option<&BigInt> {
        match self {
            Val::Int(n) => Some(n),
            _ => None,
        }
    }

    pub fn as_bits(&self) -> Option<&Bv> {
        match self {
            Val::Bits(b) => Some(b),
            _ => None,
        }
    }
}

pub fn to_bv(v: Val) -> Option<BvExpr> {
    match v {
        Val::Bits(b) => Some(BvExpr::Lit(b)),
        Val::SymBv(e) => Some(e),
        _ => None,
    }
}

pub fn to_int_expr(v: Val) -> Option<IntExpr> {
    match v {
        Val::Int(n) => Some(IntExpr::Lit(n)),
        Val::SymInt(e) => Some(e),
        _ => None,
    }
}

fn rc_eq<T: PartialEq>(a: &Rc<T>, b: &Rc<T>) -> bool {
    Rc::ptr_eq(a, b) || *a == *b
}

fn rc_slice_eq<T: PartialEq>(a: &Rc<[T]>, b: &Rc<[T]>) -> bool {
    std::ptr::eq(&**a as *const [T], &**b as *const [T]) || *a == *b
}

#[derive(Clone, Debug)]
pub enum BvExpr {
    /// Named symbolic variable with a fixed width.
    Var(String, u32),
    Lit(Bv),
    /// Bit extraction, range is lo..hi (hi exclusive).
    Extract(std::ops::Range<u32>, Rc<BvExpr>),
    /// LSB-first concatenation: parts[0] is the lowest bits.
    Concat(Rc<[BvExpr]>),
    Op(BvOp, Rc<[BvExpr]>),
    /// Condition is a width-1 bitvector.
    Ite(Rc<BvExpr>, Rc<BvExpr>, Rc<BvExpr>),
    /// SMT-LIB `(_ int2bv width)`.
    Int2Bv(u32, Rc<IntExpr>),
    /// Bitvector comparison, produces width 1.
    Cmp(CmpOp, Rc<BvExpr>, Rc<BvExpr>),
    /// Integer comparison, produces width 1.
    IntCmp(CmpOp, Rc<IntExpr>, Rc<IntExpr>),
    /// Real comparison, produces width 1.
    RealCmp(CmpOp, Rc<RealExpr>, Rc<RealExpr>),
    /// Uninterpreted function applied to a bitvector argument.
    Apply(String, Rc<BvExpr>, u32),
}

impl PartialEq for BvExpr {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (BvExpr::Var(a, aw), BvExpr::Var(b, bw)) => a == b && aw == bw,
            (BvExpr::Lit(a), BvExpr::Lit(b)) => a == b,
            (BvExpr::Extract(ar, ae), BvExpr::Extract(br, be)) => ar == br && rc_eq(ae, be),
            (BvExpr::Concat(a), BvExpr::Concat(b)) => rc_slice_eq(a, b),
            (BvExpr::Op(ao, aa), BvExpr::Op(bo, ba)) => ao == bo && rc_slice_eq(aa, ba),
            (BvExpr::Ite(ac, at, ae), BvExpr::Ite(bc, bt, be)) => {
                rc_eq(ac, bc) && rc_eq(at, bt) && rc_eq(ae, be)
            }
            (BvExpr::Int2Bv(aw, ae), BvExpr::Int2Bv(bw, be)) => aw == bw && rc_eq(ae, be),
            (BvExpr::Cmp(ao, al, ar), BvExpr::Cmp(bo, bl, br)) => {
                ao == bo && rc_eq(al, bl) && rc_eq(ar, br)
            }
            (BvExpr::IntCmp(ao, al, ar), BvExpr::IntCmp(bo, bl, br)) => {
                ao == bo && rc_eq(al, bl) && rc_eq(ar, br)
            }
            (BvExpr::RealCmp(ao, al, ar), BvExpr::RealCmp(bo, bl, br)) => {
                ao == bo && rc_eq(al, bl) && rc_eq(ar, br)
            }
            (BvExpr::Apply(an, aa, aw), BvExpr::Apply(bn, ba, bw)) => {
                an == bn && aw == bw && rc_eq(aa, ba)
            }
            _ => false,
        }
    }
}

impl BvExpr {
    pub fn width(&self) -> u32 {
        match self {
            BvExpr::Var(_, w) => *w,
            BvExpr::Lit(b) => b.width(),
            BvExpr::Extract(range, _) => range.len() as u32,
            BvExpr::Concat(parts) => parts.iter().map(|a| a.width()).sum(),
            BvExpr::Op(_, args) => args[0].width(),
            BvExpr::Ite(_, t, _) => t.width(),
            BvExpr::Int2Bv(w, _) => *w,
            BvExpr::Cmp(_, _, _) | BvExpr::IntCmp(_, _, _) | BvExpr::RealCmp(_, _, _) => 1,
            BvExpr::Apply(_, _, w) => *w,
        }
    }

    pub fn extract(range: std::ops::Range<u32>, inner: impl Into<Rc<BvExpr>>) -> BvExpr {
        let inner: Rc<BvExpr> = inner.into();
        let lo = range.start;
        let hi = range.end; // exclusive
        if lo == 0 && hi == inner.width() {
            return (*inner).clone();
        }
        match &*inner {
            BvExpr::Lit(bv) => BvExpr::Lit(bv.slice(lo, hi - lo)),
            BvExpr::Concat(parts) => {
                // Parts are LSB-first: parts[0] starts at bit 0.
                let mut pos: u32 = 0;
                let mut overlapping: Vec<BvExpr> = Vec::new();
                for part in parts.iter() {
                    let part_lo = pos;
                    let part_hi = pos + part.width(); // exclusive
                    pos = part_hi;
                    if part_lo >= hi || part_hi <= lo {
                        continue;
                    }
                    let extract_lo = lo.saturating_sub(part_lo);
                    let extract_hi = if hi < part_hi {
                        hi - part_lo
                    } else {
                        part.width()
                    };
                    if extract_lo == 0 && extract_hi == part.width() {
                        overlapping.push(part.clone());
                    } else {
                        overlapping.push(BvExpr::extract(extract_lo..extract_hi, part.clone()));
                    }
                }
                BvExpr::concat(overlapping)
            }
            BvExpr::Extract(inner_range, e) => {
                BvExpr::Extract(inner_range.start + lo..inner_range.start + hi, e.clone())
            }
            _ => BvExpr::Extract(lo..hi, inner),
        }
    }

    /// Smart constructor: flattens nested Concats and merges adjacent Lits.
    pub fn concat(parts: Vec<BvExpr>) -> BvExpr {
        let mut out: Vec<BvExpr> = Vec::new();
        fn push(out: &mut Vec<BvExpr>, p: BvExpr) {
            if let BvExpr::Lit(bv) = p {
                if let Some(BvExpr::Lit(prev)) = out.last_mut() {
                    *prev = bv.append(prev);
                } else {
                    out.push(BvExpr::Lit(bv));
                }
            } else {
                out.push(p);
            }
        }
        for part in parts {
            match part {
                BvExpr::Concat(inner) => {
                    for p in inner.iter() {
                        push(&mut out, p.clone());
                    }
                }
                other => push(&mut out, other),
            }
        }
        match out.len() {
            0 => panic!("concat with no parts"),
            1 => out.remove(0),
            _ => BvExpr::Concat(out.into()),
        }
    }

    pub fn op(op: BvOp, args: Vec<BvExpr>) -> BvExpr {
        // Fold Not(Lit) and binop(Lit, Lit) concretely
        if args.len() == 1
            && let BvExpr::Lit(x) = &args[0]
        {
            return match op {
                BvOp::Not => BvExpr::Lit(x.not()),
                _ => BvExpr::Op(op, args.into()),
            };
        }
        if args.len() == 2
            && let (BvExpr::Lit(x), BvExpr::Lit(y)) = (&args[0], &args[1])
        {
            return BvExpr::Lit(match op {
                BvOp::And => x.and(y),
                BvOp::Or => x.or(y),
                BvOp::Xor => x.xor(y),
                BvOp::Add => x.add(y),
                BvOp::Sub => x.sub(y),
                _ => return BvExpr::Op(op, args.into()),
            });
        }
        BvExpr::Op(op, args.into())
    }

    pub fn cmp(op: CmpOp, a: BvExpr, b: BvExpr) -> BvExpr {
        if let (BvExpr::Lit(x), BvExpr::Lit(y)) = (&a, &b) {
            let result = match op {
                CmpOp::Eq => x == y,
                CmpOp::Neq => x != y,
                _ => return BvExpr::Cmp(op, Rc::new(a), Rc::new(b)),
            };
            return BvExpr::Lit(Bv::from_bool(result));
        }
        BvExpr::Cmp(op, Rc::new(a), Rc::new(b))
    }

    pub fn int_cmp(op: CmpOp, a: IntExpr, b: IntExpr) -> BvExpr {
        if let (IntExpr::Lit(x), IntExpr::Lit(y)) = (&a, &b) {
            let result = match op {
                CmpOp::Eq => x == y,
                CmpOp::Neq => x != y,
                CmpOp::IntLt => x < y,
                CmpOp::IntGt => x > y,
                CmpOp::IntLteq => x <= y,
                CmpOp::IntGteq => x >= y,
                _ => return BvExpr::IntCmp(op, Rc::new(a), Rc::new(b)),
            };
            return BvExpr::Lit(Bv::from_bool(result));
        }
        BvExpr::IntCmp(op, Rc::new(a), Rc::new(b))
    }

    pub fn real_cmp(op: CmpOp, a: RealExpr, b: RealExpr) -> BvExpr {
        if let (RealExpr::Lit(x), RealExpr::Lit(y)) = (&a, &b) {
            let result = match op {
                CmpOp::Eq => x == y,
                CmpOp::Neq => x != y,
                CmpOp::IntLt => x < y,
                CmpOp::IntGt => x > y,
                CmpOp::IntLteq => x <= y,
                CmpOp::IntGteq => x >= y,
                _ => return BvExpr::RealCmp(op, Rc::new(a), Rc::new(b)),
            };
            return BvExpr::Lit(Bv::from_bool(result));
        }
        BvExpr::RealCmp(op, Rc::new(a), Rc::new(b))
    }

    pub fn int2bv(width: u32, e: IntExpr) -> BvExpr {
        BvExpr::Int2Bv(width, Rc::new(e))
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum BvOp {
    Not,
    And,
    Or,
    Xor,
    Add,
    Sub,
    Lshr,
    Ashr,
    Shl,
}

#[derive(Clone, Debug, PartialEq)]
pub enum CmpOp {
    Eq,
    Neq,
    Ult,
    Ule,
    Slt,
    Sle,
    IntLt,
    IntGt,
    IntLteq,
    IntGteq,
}

#[derive(Clone, Debug, PartialEq)]
pub enum IntUnop {
    Neg,
    Abs,
}

#[derive(Clone, Debug, PartialEq)]
pub enum IntBinop {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Shl,
    Shr,
}

/// Arbitrary-precision integer expressions, matching Sail's integer type.
#[derive(Clone, Debug)]
pub enum IntExpr {
    Lit(BigInt),
    /// Unsigned bitvector to integer (`bv2nat` in SMT-LIB).
    Bv2Nat(Rc<BvExpr>),
    /// Signed bitvector to integer (`bv2int` in SMT-LIB).
    Bv2Int(Rc<BvExpr>),
    Unop(IntUnop, Rc<IntExpr>),
    Binop(IntBinop, Rc<IntExpr>, Rc<IntExpr>),
    Floor(Rc<RealExpr>),
    Ceil(Rc<RealExpr>),
    /// Condition is a width-1 bitvector.
    Ite(Rc<BvExpr>, Rc<IntExpr>, Rc<IntExpr>),
}

impl PartialEq for IntExpr {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (IntExpr::Lit(a), IntExpr::Lit(b)) => a == b,
            (IntExpr::Bv2Nat(a), IntExpr::Bv2Nat(b)) => rc_eq(a, b),
            (IntExpr::Bv2Int(a), IntExpr::Bv2Int(b)) => rc_eq(a, b),
            (IntExpr::Unop(ao, ae), IntExpr::Unop(bo, be)) => ao == bo && rc_eq(ae, be),
            (IntExpr::Binop(ao, al, ar), IntExpr::Binop(bo, bl, br)) => {
                ao == bo && rc_eq(al, bl) && rc_eq(ar, br)
            }
            (IntExpr::Floor(a), IntExpr::Floor(b)) => rc_eq(a, b),
            (IntExpr::Ceil(a), IntExpr::Ceil(b)) => rc_eq(a, b),
            (IntExpr::Ite(ac, at, ae), IntExpr::Ite(bc, bt, be)) => {
                rc_eq(ac, bc) && rc_eq(at, bt) && rc_eq(ae, be)
            }
            _ => false,
        }
    }
}

impl IntExpr {
    pub fn bv2nat(e: BvExpr) -> IntExpr {
        IntExpr::Bv2Nat(Rc::new(e))
    }

    pub fn bv2int(e: BvExpr) -> IntExpr {
        IntExpr::Bv2Int(Rc::new(e))
    }
}

impl std::ops::Add for IntExpr {
    type Output = IntExpr;
    fn add(self, rhs: IntExpr) -> IntExpr {
        IntExpr::Binop(IntBinop::Add, Rc::new(self), Rc::new(rhs))
    }
}

impl std::ops::Sub for IntExpr {
    type Output = IntExpr;
    fn sub(self, rhs: IntExpr) -> IntExpr {
        IntExpr::Binop(IntBinop::Sub, Rc::new(self), Rc::new(rhs))
    }
}

impl std::ops::Mul for IntExpr {
    type Output = IntExpr;
    fn mul(self, rhs: IntExpr) -> IntExpr {
        IntExpr::Binop(IntBinop::Mul, Rc::new(self), Rc::new(rhs))
    }
}

impl std::ops::Neg for IntExpr {
    type Output = IntExpr;
    fn neg(self) -> IntExpr {
        IntExpr::Unop(IntUnop::Neg, Rc::new(self))
    }
}

impl std::ops::Shl for IntExpr {
    type Output = IntExpr;
    fn shl(self, rhs: IntExpr) -> IntExpr {
        IntExpr::Binop(IntBinop::Shl, Rc::new(self), Rc::new(rhs))
    }
}

impl std::ops::Shr for IntExpr {
    type Output = IntExpr;
    fn shr(self, rhs: IntExpr) -> IntExpr {
        IntExpr::Binop(IntBinop::Shr, Rc::new(self), Rc::new(rhs))
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum RealUnop {
    Neg,
    Abs,
    Sqrt,
}

#[derive(Clone, Debug, PartialEq)]
pub enum RealBinop {
    Add,
    Sub,
    Mul,
    Div,
}

#[derive(Clone, Debug)]
pub enum RealExpr {
    Lit(Rational),
    FromInt(Rc<IntExpr>),
    Unop(RealUnop, Rc<RealExpr>),
    Binop(RealBinop, Rc<RealExpr>, Rc<RealExpr>),
    Pow(Rc<RealExpr>, Rc<IntExpr>),
    /// Condition is a width-1 bitvector.
    Ite(Rc<BvExpr>, Rc<RealExpr>, Rc<RealExpr>),
}

impl PartialEq for RealExpr {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (RealExpr::Lit(a), RealExpr::Lit(b)) => a == b,
            (RealExpr::FromInt(a), RealExpr::FromInt(b)) => rc_eq(a, b),
            (RealExpr::Unop(ao, ae), RealExpr::Unop(bo, be)) => ao == bo && rc_eq(ae, be),
            (RealExpr::Binop(ao, al, ar), RealExpr::Binop(bo, bl, br)) => {
                ao == bo && rc_eq(al, bl) && rc_eq(ar, br)
            }
            (RealExpr::Pow(ab, ae), RealExpr::Pow(bb, be)) => rc_eq(ab, bb) && rc_eq(ae, be),
            (RealExpr::Ite(ac, at, ae), RealExpr::Ite(bc, bt, be)) => {
                rc_eq(ac, bc) && rc_eq(at, bt) && rc_eq(ae, be)
            }
            _ => false,
        }
    }
}

pub fn sym_real(e: RealExpr) -> Val {
    match e {
        RealExpr::Lit(r) => Val::Real(r),
        e => Val::SymReal(e),
    }
}

/// Try to resolve a symbolic bitvector condition.
/// Detects patterns like `NOT(real_expr / 2^k >= 2)` or `NOT(real_expr * 2^k < 1)`
/// where k is large enough that the comparison is determined for any bounded input.
fn bv_is_true(e: &BvExpr) -> Option<bool> {
    // Unwrap NOT(cmp) → invert result of inner
    if let BvExpr::Op(BvOp::Not, args) = e
        && args.len() == 1
    {
        return bv_is_true(&args[0]).map(|b| !b);
    }

    try_real_halving_loop(e)
}

/// Detect `RealCmp(op, expr / 2^k, Lit(threshold))` or `* 2^k` patterns.
fn try_real_halving_loop(e: &BvExpr) -> Option<bool> {
    let (op, real_expr, lit) = match e {
        BvExpr::RealCmp(op, a, b) => {
            if let RealExpr::Lit(r) = &**b {
                (op, &**a, r)
            } else if let RealExpr::Lit(r) = &**a {
                (op, &**b, r)
            } else {
                return None;
            }
        }
        _ => return None,
    };

    let (depth, is_div, base) = count_real_halving(real_expr);
    if depth == 0 {
        return None;
    }

    let max_bv_width = max_bv_width_in_real(base)? as u64;

    // Conservative bound: after depth halvings/doublings, the value is
    // shifted by 2^depth. If depth exceeds the bitvector width + 64 bits
    // of headroom, the comparison is determined.
    match (is_div, op) {
        (true, CmpOp::IntGteq) if *lit > 0 => {
            if depth as u64 > max_bv_width + 64 { return Some(false); }
        }
        (true, CmpOp::IntLt) if *lit > 0 => {
            if depth as u64 > max_bv_width + 64 { return Some(true); }
        }
        (false, CmpOp::IntLt) if *lit > 0 => {
            if depth as u64 > max_bv_width + 64 { return Some(false); }
        }
        (false, CmpOp::IntGteq) if *lit > 0 => {
            if depth as u64 > max_bv_width + 64 { return Some(true); }
        }
        _ => {}
    }
    None
}

/// Count how many times the outermost operation is Div(_, Lit(2)) or Mul(_, Lit(2)).
/// Returns (depth, is_div, inner_expr).
fn count_real_halving(e: &RealExpr) -> (u32, bool, &RealExpr) {
    match e {
        RealExpr::Binop(RealBinop::Div, inner, divisor) if matches!(&**divisor, RealExpr::Lit(r) if *r == 2) => {
            let (d, is_div, base) = count_real_halving(inner);
            if d == 0 || is_div {
                (d + 1, true, base)
            } else {
                (1, true, e)
            }
        }
        RealExpr::Binop(RealBinop::Mul, inner, factor) if matches!(&**factor, RealExpr::Lit(r) if *r == 2) => {
            let (d, is_div, base) = count_real_halving(inner);
            if d == 0 || !is_div {
                (d + 1, false, base)
            } else {
                (1, false, e)
            }
        }
        _ => (0, false, e),
    }
}

/// Find the maximum bitvector width referenced in a RealExpr (via Bv2Nat/Bv2Int/FromInt chains).
/// Returns None if no bitvector is found.
fn max_bv_width_in_real(e: &RealExpr) -> Option<u32> {
    match e {
        RealExpr::Lit(_) => None,
        RealExpr::FromInt(i) => max_bv_width_in_int(i),
        RealExpr::Unop(_, inner) => max_bv_width_in_real(inner),
        RealExpr::Binop(_, a, b) => {
            [max_bv_width_in_real(a), max_bv_width_in_real(b)].into_iter().flatten().max()
        }
        RealExpr::Pow(base, exp) => {
            [max_bv_width_in_real(base), max_bv_width_in_int(exp)].into_iter().flatten().max()
        }
        RealExpr::Ite(c, t, e) => {
            [max_bv_width_in_bv(c), max_bv_width_in_real(t), max_bv_width_in_real(e)]
                .into_iter()
                .flatten()
                .max()
        }
    }
}

fn max_bv_width_in_int(e: &IntExpr) -> Option<u32> {
    match e {
        IntExpr::Lit(_) => None,
        IntExpr::Bv2Nat(bv) | IntExpr::Bv2Int(bv) => Some(bv.width()),
        IntExpr::Unop(_, inner) => max_bv_width_in_int(inner),
        IntExpr::Binop(_, a, b) => {
            [max_bv_width_in_int(a), max_bv_width_in_int(b)].into_iter().flatten().max()
        }
        IntExpr::Floor(r) | IntExpr::Ceil(r) => max_bv_width_in_real(r),
        IntExpr::Ite(c, t, e) => {
            [max_bv_width_in_bv(c), max_bv_width_in_int(t), max_bv_width_in_int(e)]
                .into_iter()
                .flatten()
                .max()
        }
    }
}

fn max_bv_width_in_bv(e: &BvExpr) -> Option<u32> {
    match e {
        BvExpr::Var(_, w) => Some(*w),
        BvExpr::Lit(_) => None,
        BvExpr::Extract(_, inner) => max_bv_width_in_bv(inner),
        BvExpr::Concat(parts) => parts.iter().filter_map(max_bv_width_in_bv).max(),
        BvExpr::Op(_, args) => args.iter().filter_map(max_bv_width_in_bv).max(),
        BvExpr::Ite(c, t, e) => [c, t, e].iter().filter_map(|x| max_bv_width_in_bv(x)).max(),
        BvExpr::Int2Bv(_, i) => max_bv_width_in_int(i),
        BvExpr::Cmp(_, a, b) => {
            [max_bv_width_in_bv(a), max_bv_width_in_bv(b)].into_iter().flatten().max()
        }
        BvExpr::IntCmp(_, a, b) => {
            [max_bv_width_in_int(a), max_bv_width_in_int(b)].into_iter().flatten().max()
        }
        BvExpr::RealCmp(_, a, b) => {
            [max_bv_width_in_real(a), max_bv_width_in_real(b)].into_iter().flatten().max()
        }
        BvExpr::Apply(_, arg, _) => max_bv_width_in_bv(arg),
    }
}

pub fn to_real_expr(v: Val) -> Option<RealExpr> {
    match v {
        Val::Real(r) => Some(RealExpr::Lit(r)),
        Val::SymReal(e) => Some(e),
        Val::Int(n) => Some(RealExpr::FromInt(Rc::new(IntExpr::Lit(n)))),
        Val::SymInt(e) => Some(RealExpr::FromInt(Rc::new(e))),
        _ => None,
    }
}
