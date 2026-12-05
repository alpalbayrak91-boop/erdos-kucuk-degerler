use std::collections::HashMap;
use std::env;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
use std::time::Instant;

// Known OEIS A001411(n) for n = L-1 (L = 1..20, n = 0..19)
const A001411: [u64; 20] = [
    1, 4, 12,
    36,
    100,
    284,
    780,
    2172,
    5916,
    16268,
    44100,
    120292,
    324932,
    881500,
    2374444,
    6416596,
    17245332,
    46466676,
    124658732,
    335116620,
];

const GRID_DIM: usize = 64; // supports L up to 31 (center at 32,32)
const CENTER: usize = 32;

struct SawEnumerator {
    l: usize,
    pair_bit: [[i8; 24]; 24],
    grid: [i8; GRID_DIM * GRID_DIM],
    xs: [usize; 24],
    ys: [usize; 24],
    total_saws: u64,
    cmap_counts: HashMap<u128, u32>,
}

impl SawEnumerator {
    fn new(l: usize) -> (Self, Vec<(usize, usize)>) {
        let mut pair_bit = [[-1i8; 24]; 24];
        let mut pairs = Vec::new();
        for i in 0..l {
            for j in (i + 3)..l {
                if ((i + j) & 1) == 1 {
                    let id = pairs.len();
                    assert!(id < 128, "Contact pairs exceed 128 bits");
                    pair_bit[i][j] = id as i8;
                    pair_bit[j][i] = id as i8;
                    pairs.push((i, j));
                }
            }
        }
        let mut grid = [-1i8; GRID_DIM * GRID_DIM];
        let mut xs = [0usize; 24];
        let mut ys = [0usize; 24];
        // Fix monomer 0 at (CENTER, CENTER) and monomer 1 at (CENTER+1, CENTER)
        xs[0] = CENTER;
        ys[0] = CENTER;
        xs[1] = CENTER + 1;
        ys[1] = CENTER;
        grid[CENTER * GRID_DIM + CENTER] = 0;
        grid[CENTER * GRID_DIM + (CENTER + 1)] = 1;

        (
            Self {
                l,
                pair_bit,
                grid,
                xs,
                ys,
                total_saws: 0,
                cmap_counts: HashMap::with_capacity(1 << 16),
            },
            pairs,
        )
    }

    fn dfs(&mut self, step: usize, turned: bool, cur_mask: u128) {
        if step == self.l {
            self.total_saws += 1;
            *self.cmap_counts.entry(cur_mask).or_insert(0) += 1;
            return;
        }
        let x = self.xs[step - 1];
        let y = self.ys[step - 1];
        let dirs: [(isize, isize); 4] = [(1, 0), (-1, 0), (0, 1), (0, -1)];
        for &(dx, dy) in &dirs {
            let nx = (x as isize + dx) as usize;
            let ny = (y as isize + dy) as usize;
            if !turned && ny < CENTER {
                continue;
            }
            let idx = ny * GRID_DIM + nx;
            if self.grid[idx] != -1 {
                continue;
            }
            let mut next_mask = cur_mask;
            let n1 = self.grid[idx + 1];
            if n1 >= 0 && (n1 as usize) + 3 <= step {
                next_mask |= 1u128 << (self.pair_bit[n1 as usize][step] as u32);
            }
            let n2 = self.grid[idx - 1];
            if n2 >= 0 && (n2 as usize) + 3 <= step {
                next_mask |= 1u128 << (self.pair_bit[n2 as usize][step] as u32);
            }
            let n3 = self.grid[idx + GRID_DIM];
            if n3 >= 0 && (n3 as usize) + 3 <= step {
                next_mask |= 1u128 << (self.pair_bit[n3 as usize][step] as u32);
            }
            let n4 = self.grid[idx - GRID_DIM];
            if n4 >= 0 && (n4 as usize) + 3 <= step {
                next_mask |= 1u128 << (self.pair_bit[n4 as usize][step] as u32);
            }

            self.grid[idx] = step as i8;
            self.xs[step] = nx;
            self.ys[step] = ny;
            let nturned = turned || (ny > CENTER);
            self.dfs(step + 1, nturned, next_mask);
            self.grid[idx] = -1;
        }
    }
}

#[derive(Clone, Copy)]
struct CMapEntry {
    mask: u128,
    mult: u32,
    size: u8,
}

#[inline]
fn rev_seq(s: u32, l: usize) -> u32 {
    let mut r = 0u32;
    for i in 0..l {
        if ((s >> i) & 1) != 0 {
            r |= 1u32 << (l - 1 - i);
        }
    }
    r
}

fn seq_to_string(s: u32, l: usize) -> String {
    (0..l)
        .map(|i| if ((s >> i) & 1) != 0 { 'H' } else { 'P' })
        .collect()
}

fn analyze_length(l: usize, n_threads: usize) {
    let t0 = Instant::now();
    let (mut enumerator, pairs) = SawEnumerator::new(l);
    enumerator.dfs(2, false, 0u128);
    let t_saw = t0.elapsed().as_secs_f64();

    let total_saws = enumerator.total_saws;
    let expected_a001411 = 8 * total_saws - 4;
    if l - 1 < A001411.len() {
        assert_eq!(
            expected_a001411,
            A001411[l - 1],
            "A001411 mismatch at L={}: got {}, expected {}",
            l,
            expected_a001411,
            A001411[l - 1]
        );
    }

    let num_cmaps = enumerator.cmap_counts.len();

    let mut cmaps: Vec<CMapEntry> = enumerator
        .cmap_counts
        .into_iter()
        .map(|(mask, mult)| CMapEntry {
            mask,
            mult,
            size: mask.count_ones() as u8,
        })
        .collect();
    cmaps.sort_unstable_by(|a, b| b.size.cmp(&a.size).then_with(|| a.mask.cmp(&b.mask)));

    let mut pair_rev_bit = [0u32; 128];
    let mut pair_id_map = [[-1i8; 24]; 24];
    for (id, &(i, j)) in pairs.iter().enumerate() {
        pair_id_map[i][j] = id as i8;
        pair_id_map[j][i] = id as i8;
    }
    for (id, &(i, j)) in pairs.iter().enumerate() {
        let ri = l - 1 - j;
        let rj = l - 1 - i;
        pair_rev_bit[id] = pair_id_map[ri][rj] as u32;
    }

    let mut mask_to_idx: HashMap<u128, u32> = HashMap::with_capacity(num_cmaps);
    for (idx, cm) in cmaps.iter().enumerate() {
        mask_to_idx.insert(cm.mask, idx as u32);
    }
    let mut rev_cmap_idx: Vec<u32> = vec![0; num_cmaps];
    for (idx, cm) in cmaps.iter().enumerate() {
        let mut rmask = 0u128;
        let mut m = cm.mask;
        while m != 0 {
            let bit = m.trailing_zeros() as usize;
            rmask |= 1u128 << pair_rev_bit[bit];
            m &= m - 1;
        }
        let ridx = *mask_to_idx
            .get(&rmask)
            .expect("Reversed contact map must exist");
        assert_eq!(cmaps[idx].mult, cmaps[ridx as usize].mult);
        rev_cmap_idx[idx] = ridx;
    }
    drop(mask_to_idx);

    let mut site_pair_mask = [0u128; 24];
    for (id, &(i, j)) in pairs.iter().enumerate() {
        site_pair_mask[i] |= 1u128 << id;
        site_pair_mask[j] |= 1u128 << id;
    }

    let total_seqs = 1usize << l;
    let mut canon_seqs: Vec<u32> = Vec::with_capacity((total_seqs >> 1) + (1 << ((l + 1) / 2)));
    for s in 0..(total_seqs as u32) {
        if s <= rev_seq(s, l) {
            canon_seqs.push(s);
        }
    }

    let t_eval_start = Instant::now();
    let chunk_size = 512usize;
    let next_idx = AtomicUsize::new(0);
    let cmaps_ref = &cmaps;
    let canon_ref = &canon_seqs;
    let site_mask_ref = &site_pair_mask;

    let results: Vec<Vec<(u32, u32, u8)>> = thread::scope(|scope| {
        let mut handles = Vec::with_capacity(n_threads);
        for _ in 0..n_threads {
            handles.push(scope.spawn(|| {
                let mut local_unique: Vec<(u32, u32, u8)> = Vec::new();
                let n_canon = canon_ref.len();
                let n_cmaps = cmaps_ref.len();

                loop {
                    let start = next_idx.fetch_add(chunk_size, Ordering::Relaxed);
                    if start >= n_canon {
                        break;
                    }
                    let end = (start + chunk_size).min(n_canon);

                    for &s in &canon_ref[start..end] {
                        let mut s_mask = 0u128;
                        let mut seen = 0u128;
                        let mut hb = s;
                        while hb != 0 {
                            let i = hb.trailing_zeros() as usize;
                            hb &= hb - 1;
                            let pm = site_mask_ref[i];
                            s_mask |= seen & pm;
                            seen |= pm;
                        }

                        if s_mask == 0 {
                            continue;
                        }
                        let max_possible = s_mask.count_ones() as u8;
                        let mut best_c: u8 = 0;
                        let mut best_mult: u32 = 0;
                        let mut best_idx: u32 = 0;

                        for idx in 0..n_cmaps {
                            let entry = unsafe { *cmaps_ref.get_unchecked(idx) };
                            if entry.size < best_c {
                                break;
                            }
                            if entry.size == best_c && best_mult >= 2 {
                                break;
                            }
                            let c = (s_mask & entry.mask).count_ones() as u8;
                            if c > best_c {
                                best_c = c;
                                best_mult = entry.mult;
                                best_idx = idx as u32;
                                if best_c == max_possible && best_mult >= 2 {
                                    break;
                                }
                            } else if c == best_c {
                                best_mult += entry.mult;
                                if entry.size == best_c && best_mult >= 2 {
                                    break;
                                }
                            }
                        }

                        if best_c > 0 && best_mult == 1 {
                            local_unique.push((s, best_idx, best_c));
                        }
                    }
                }
                local_unique
            }));
        }
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let t_eval = t_eval_start.elapsed().as_secs_f64();

    let mut native_idx: Vec<i32> = vec![-1; total_seqs];
    let mut native_e: Vec<u8> = vec![0; total_seqs];
    let mut u_count: usize = 0;

    for chunk in results {
        for (s, idx, e) in chunk {
            native_idx[s as usize] = idx as i32;
            native_e[s as usize] = e;
            u_count += 1;
            let rs = rev_seq(s, l);
            if rs != s {
                native_idx[rs as usize] = rev_cmap_idx[idx as usize] as i32;
                native_e[rs as usize] = e;
                u_count += 1;
            }
        }
    }

    let mut used_str: Vec<bool> = vec![false; num_cmaps];
    let mut d_str: usize = 0;
    for s in 0..total_seqs {
        let idx = native_idx[s];
        if idx >= 0 {
            if !used_str[idx as usize] {
                used_str[idx as usize] = true;
                d_str += 1;
            }
        }
    }

    let mut iso: usize = 0;
    let mut fs_edge: usize = 0;
    let mut neut_edge_2: usize = 0;
    let mut int_fs: usize = 0;
    let mut end_fs: usize = 0;
    let mut end_de2: usize = 0;
    let mut end_dk1: usize = 0;
    let mut pal_fs: usize = 0;
    let mut violations: usize = 0;
    let mut is_fs_seq: Vec<bool> = vec![false; total_seqs];
    let mut witnesses_end_de2: Vec<String> = Vec::new();
    let mut witnesses_pal_fs: Vec<String> = Vec::new();

    let seq_to_mask = |s: u32| -> u128 {
        let mut seen = 0u128;
        let mut s_mask = 0u128;
        let mut hb = s;
        while hb != 0 {
            let i = hb.trailing_zeros() as usize;
            hb &= hb - 1;
            let pm = site_pair_mask[i];
            s_mask |= seen & pm;
            seen |= pm;
        }
        s_mask
    };

    for s_usize in 0..total_seqs {
        let idx_old = native_idx[s_usize];
        if idx_old < 0 {
            continue;
        }
        let s = s_usize as u32;
        let mut deg: usize = 0;
        for bit in 0..l {
            let nb = s ^ (1u32 << bit);
            let idx_new = native_idx[nb as usize];
            if idx_new >= 0 {
                deg += 1;
                if idx_new == idx_old {
                    neut_edge_2 += 1;
                } else if ((s >> bit) & 1) == 0 {
                    fs_edge += 1;
                    is_fs_seq[s_usize] = true;
                    is_fs_seq[nb as usize] = true;

                    let m_old = cmaps[idx_old as usize].mask;
                    let m_new = cmaps[idx_new as usize].mask;
                    let sm_old = seq_to_mask(s);
                    let sm_new = seq_to_mask(nb);

                    let e_old_old = native_e[s_usize] as i32;
                    let e_new_new = native_e[nb as usize] as i32;
                    let e_old_new = (sm_old & m_new).count_ones() as i32;
                    let e_new_old = (sm_new & m_old).count_ones() as i32;

                    let dk_old = ((sm_new ^ sm_old) & m_old).count_ones() as i32;
                    let dk_new = ((sm_new ^ sm_old) & m_new).count_ones() as i32;

                    assert_eq!(e_new_old, e_old_old + dk_old);
                    assert_eq!(e_new_new, e_old_new + dk_new);

                    let de = e_new_new - e_old_old;
                    let is_end = bit == 0 || bit == l - 1;
                    if is_end {
                        end_fs += 1;
                        if !(dk_old <= 1 && (2..=3).contains(&dk_new) && (1..=2).contains(&de)) {
                            violations += 1;
                        }
                        if de == 2 {
                            end_de2 += 1;
                            if witnesses_end_de2.len() < 4 {
                                witnesses_end_de2.push(format!(
                                    "{}->{} pos={} e:{}->{} dk:{}->{}",
                                    seq_to_string(s, l),
                                    seq_to_string(nb, l),
                                    bit,
                                    e_old_old,
                                    e_new_new,
                                    dk_old,
                                    dk_new
                                ));
                            }
                        }
                        if dk_old == 1 {
                            end_dk1 += 1;
                        }
                    } else {
                        int_fs += 1;
                        if !(dk_old == 0
                            && dk_new == 2
                            && de == 1
                            && e_old_new + 1 == e_old_old
                            && e_new_old + 1 == e_new_new)
                        {
                            violations += 1;
                        }
                        if (l & 1) == 1 && bit == l / 2 && s == rev_seq(s, l) {
                            pal_fs += 1;
                            if witnesses_pal_fs.len() < 4 {
                                witnesses_pal_fs.push(format!(
                                    "{}->{} pos={} e:{}->{}",
                                    seq_to_string(s, l),
                                    seq_to_string(nb, l),
                                    bit,
                                    e_old_old,
                                    e_new_new
                                ));
                            }
                        }
                    }
                }
            }
        }
        if deg == 0 {
            iso += 1;
        }
    }

    let fs_seq = is_fs_seq.iter().filter(|&&b| b).count();
    let neut_edge = neut_edge_2 / 2;
    let t_tot = t0.elapsed().as_secs_f64();

    println!(
        "L={:2} | SAWs={:9} | cmaps={:7} | U={:6} | D_str={:5} | iso={:4} | FS_edge={:5} | FS_seq={:5} | Neut={:6} | Int={:5} | End={:4} | dE2={:3} | dk1={:3} | PalFS={:2} | Viol={} | t={:.3}s (saw={:.3}s eval={:.3}s)",
        l,
        total_saws,
        num_cmaps,
        u_count,
        d_str,
        iso,
        fs_edge,
        fs_seq,
        neut_edge,
        int_fs,
        end_fs,
        end_de2,
        end_dk1,
        pal_fs,
        violations,
        t_tot,
        t_saw,
        t_eval
    );
    if !witnesses_end_de2.is_empty() && l >= 16 {
        println!("  END_dE2 witnesses (L={}): {:?}", l, witnesses_end_de2);
    }
    if !witnesses_pal_fs.is_empty() {
        println!("  PAL_FS witnesses (L={}): {:?}", l, witnesses_pal_fs);
    }
    assert_eq!(violations, 0, "Selection rule violation at L={}!", l);
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let l_min: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(4);
    let l_max: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(18);
    let n_threads: usize = args
        .get(3)
        .and_then(|s| s.parse().ok())
        .unwrap_or_else(|| thread::available_parallelism().map(|n| n.get()).unwrap_or(2));

    println!(
        "=== 2D HP Fold-Switching Clean-Room u128 Rust Verifier (L={}..{}, threads={}) ===",
        l_min, l_max, n_threads
    );
    for l in l_min..=l_max {
        analyze_length(l, n_threads);
    }
}
