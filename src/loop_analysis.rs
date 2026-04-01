use isla_lib::{
    bitvector::b64::B64,
    ir::{Instr, Name},
};
use std::collections::{BTreeMap, HashMap};

pub struct LoopAnalysis {
    /// Maps the PC of a back-edge Jump/Goto to (loop ID, header PC).
    pub back_edge_loop: HashMap<usize, (usize, usize)>,
    /// Keys are block-start PCs (all blocks). Value is the loop IDs whose body contains that block.
    pc_loops: BTreeMap<usize, Vec<usize>>,
    pub n_loops: usize,
}

impl LoopAnalysis {
    pub fn new(body: &[Instr<Name, B64>]) -> Self {
        if body.is_empty() {
            return Self {
                back_edge_loop: HashMap::new(),
                pc_loops: BTreeMap::new(),
                n_loops: 0,
            };
        }

        let starts = block_starts(body);
        let n = starts.len();
        let succs = build_succs(body, &starts);
        let preds = build_preds(n, &succs);
        let back_edges = find_back_edges(n, &succs);

        // Group back edges by header and union their natural loop bodies.
        let mut loops_by_header: HashMap<usize, (Vec<usize>, Vec<bool>)> = HashMap::new();
        for (src, header) in back_edges {
            let (srcs, in_loop) = loops_by_header
                .entry(header)
                .or_insert_with(|| (vec![], vec![false; n]));
            srcs.push(src);
            for b in natural_loop(src, header, &preds) {
                in_loop[b] = true;
            }
        }

        let loops: Vec<(usize, Vec<usize>, Vec<bool>)> = loops_by_header
            .into_iter()
            .map(|(header, (srcs, in_loop))| (header, srcs, in_loop))
            .collect();

        let mut back_edge_loop = HashMap::new();
        let mut pc_loops: BTreeMap<usize, Vec<usize>> =
            starts.iter().map(|&s| (s, vec![])).collect();

        for (loop_id, (header_block, back_edge_srcs, in_loop)) in loops.iter().enumerate() {
            let header_pc = starts[*header_block];
            for &src in back_edge_srcs {
                let src_end = block_end(src, &starts, body.len());
                back_edge_loop.insert(src_end, (loop_id, header_pc));
            }
            for (block, &member) in in_loop.iter().enumerate() {
                if member {
                    pc_loops.get_mut(&starts[block]).unwrap().push(loop_id);
                }
            }
        }

        let n_loops = loops.len();
        Self {
            back_edge_loop,
            pc_loops,
            n_loops,
        }
    }

    /// Returns the loop IDs of all loops whose body contains `pc`.
    pub fn loops_at(&self, pc: usize) -> &[usize] {
        self.pc_loops
            .range(..=pc)
            .next_back()
            .map(|(_, ids)| ids.as_slice())
            .unwrap_or(&[])
    }

    /// If the Jump or Goto at `pc` is a back edge, returns (loop ID, header PC).
    pub fn loop_of_back_edge(&self, pc: usize) -> Option<(usize, usize)> {
        self.back_edge_loop.get(&pc).copied()
    }
}

// ── helpers ──────────────────────────────────────────────────────────────────

fn block_starts(body: &[Instr<Name, B64>]) -> Vec<usize> {
    let mut starts = vec![false; body.len()];
    starts[0] = true;
    for (i, instr) in body.iter().enumerate() {
        let target = match instr {
            Instr::Jump(_, t, _) | Instr::Goto(t) => Some(*t),
            _ => None,
        };
        if let Some(t) = target {
            starts[t] = true;
            if i + 1 < body.len() {
                starts[i + 1] = true;
            }
        }
    }
    starts
        .iter()
        .enumerate()
        .filter(|&(_, &s)| s)
        .map(|(i, _)| i)
        .collect()
}

fn block_of(pc: usize, starts: &[usize]) -> usize {
    starts.partition_point(|&s| s <= pc) - 1
}

fn block_end(block: usize, starts: &[usize], body_len: usize) -> usize {
    if block + 1 < starts.len() {
        starts[block + 1] - 1
    } else {
        body_len - 1
    }
}

fn build_succs(body: &[Instr<Name, B64>], starts: &[usize]) -> Vec<Vec<usize>> {
    (0..starts.len())
        .map(|i| {
            let end = block_end(i, starts, body.len());
            match &body[end] {
                Instr::Jump(_, target, _) => {
                    let mut s = vec![block_of(*target, starts)];
                    if end + 1 < body.len() {
                        s.push(block_of(end + 1, starts));
                    }
                    s
                }
                Instr::Goto(target) => vec![block_of(*target, starts)],
                Instr::Exit(..) | Instr::End => vec![],
                _ => {
                    if end + 1 < body.len() {
                        vec![block_of(end + 1, starts)]
                    } else {
                        vec![]
                    }
                }
            }
        })
        .collect()
}

fn build_preds(n: usize, succs: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut preds = vec![vec![]; n];
    for (u, ss) in succs.iter().enumerate() {
        for &v in ss {
            preds[v].push(u);
        }
    }
    preds
}

/// Iterative DFS from block 0; returns all back edges as (src, header) block pairs.
fn find_back_edges(n: usize, succs: &[Vec<usize>]) -> Vec<(usize, usize)> {
    let mut state = vec![0u8; n]; // 0=white, 1=gray, 2=black
    let mut back_edges = vec![];
    let mut stack: Vec<(usize, usize)> = vec![(0, 0)]; // (block, next-succ-index)
    state[0] = 1;
    while let Some((u, si)) = stack.last_mut() {
        let u = *u;
        if *si < succs[u].len() {
            let v = succs[u][*si];
            *si += 1;
            match state[v] {
                0 => {
                    state[v] = 1;
                    stack.push((v, 0));
                }
                1 => {
                    back_edges.push((u, v));
                }
                _ => {}
            }
        } else {
            state[u] = 2;
            stack.pop();
        }
    }
    back_edges
}

/// All blocks in the natural loop of back edge (src -> header).
/// Uses reverse reachability from src, stopping at (but including) header.
fn natural_loop(src: usize, header: usize, preds: &[Vec<usize>]) -> Vec<usize> {
    let mut in_loop = vec![false; preds.len()];
    in_loop[header] = true;
    in_loop[src] = true;
    let mut worklist = if src != header { vec![src] } else { vec![] };
    while let Some(b) = worklist.pop() {
        for &p in &preds[b] {
            if !in_loop[p] {
                in_loop[p] = true;
                worklist.push(p);
            }
        }
    }
    in_loop
        .iter()
        .enumerate()
        .filter(|&(_, &m)| m)
        .map(|(i, _)| i)
        .collect()
}
