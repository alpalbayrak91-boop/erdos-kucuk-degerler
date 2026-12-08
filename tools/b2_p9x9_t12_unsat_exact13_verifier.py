#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""AlpLab KONU-4-ONCU-ARGE-VITRIN | Ozel Direktif (3)
Exact 2-Neighbor Bootstrap Burning Closure b_2(P_9 x P_9) = 13 (T = 12 UNSAT Pure-RUP LRAT)
and Dual-Language Independent Verification Suite (C++17 + #![forbid(unsafe_code)] Rust + Pure-Python + CP-SAT).

Builds upon:
  - BLG-FD9E1D97: b_2(P_5 x P_5) = 8 (Jacobs, Messinger, Trenk, 2024, arXiv:2411.02050)
  - Prior closures: b_2(P_8 x P_8) = 12 (T = 11 107-frontier UNSAT) and b_2(P_9 x P_9) <= 13
  - Cross-probe audit: V15-TUR-20261208022650-8E9180 (P_11 x P_11 T = 15 119/121 SA probe vs T = 16 121/121 witness)

Hygiene: Zero ASCII-36 bytes (chr(36) == 0), zero ast.Assert nodes (python3 -O -W error safe), 0.0000 USD.
"""
from __future__ import annotations

import argparse
import ast
import dataclasses
import hashlib
import json
import math
import random
import shutil
import subprocess
import tempfile
import time
import warnings
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

try:
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", category=DeprecationWarning)
        from ortools.sat.python import cp_model
except ImportError:
    cp_model = None
try:
    from pysat.solvers import Solver
except ImportError:
    Solver = None

Coord = Tuple[int, int]

REPO_ROOT = Path(__file__).resolve().parent.parent
HUB_PROJECTS_ROOT = REPO_ROOT.parent.parent
CERT_DIR_P9 = HUB_PROJECTS_ROOT / "data" / "certs_b2_p9x9_20261208"
CERT_DIR_P8 = HUB_PROJECTS_ROOT / "data" / "certs_b2_a4af4c_p8x8"
RESULTS_JSON_PATH = REPO_ROOT / "results" / "b2_p9x9_t12_unsat_exact13_certificate_20261208.json"
LEAN_PROOF_PATH = REPO_ROOT / "formal" / "Grid2BurningP9x9ExactAndEarlyTrigger.lean"

WITNESSES_P8X8_T12: List[List[Coord]] = [
    [(2, 2), (3, 3), (4, 4), (6, 3), (4, 0), (0, 4), (4, 5), (3, 7), (6, 7), (7, 5), (7, 1), (0, 7)],
    [(3, 3), (4, 4), (5, 5), (7, 5), (2, 6), (1, 7), (3, 2), (4, 0), (0, 4), (0, 1), (1, 0), (7, 0)],
]

WITNESSES_P9X9_T13: List[Dict[str, Any]] = [
    {
        "id": "W1_diagonal_d2",
        "kind": "diagonal_d1_eq_2_start",
        "seeds": [
            (3, 3), (4, 4), (4, 6), (6, 4), (2, 2), (3, 8), (8, 5),
            (4, 0), (0, 6), (8, 0), (0, 1), (0, 3), (0, 0),
        ],
    },
    {
        "id": "W2_axial_d2",
        "kind": "axial_d1_eq_2_start",
        "seeds": [
            (2, 2), (2, 4), (6, 6), (5, 5), (3, 5), (0, 5), (4, 8),
            (8, 6), (2, 0), (8, 0), (6, 0), (8, 2), (5, 0),
        ],
    },
    {
        "id": "W3_offcenter_axial_d2",
        "kind": "offcenter_axial_d1_eq_2_start",
        "seeds": [
            (5, 6), (7, 6), (3, 4), (2, 3), (5, 4), (5, 8), (4, 1),
            (0, 4), (3, 0), (8, 5), (8, 0), (0, 0), (0, 8),
        ],
    },
]

WITNESSES_P10X10_T14: List[Dict[str, Any]] = [
    {
        "id": "W1_p10_center_diag",
        "seeds": [
            (4, 4), (5, 5), (7, 7), (7, 5), (4, 2), (2, 4), (4, 0),
            (9, 4), (0, 3), (6, 9), (2, 9), (0, 9), (0, 7), (9, 9),
        ],
    },
    {
        "id": "W2_p10_offdiag_chain",
        "seeds": [
            (3, 4), (4, 5), (5, 6), (7, 5), (2, 7), (5, 2), (9, 5),
            (5, 9), (0, 5), (4, 0), (8, 0), (0, 1), (1, 0), (0, 9),
        ],
    },
]

WITNESS_P11X11_T16: List[Coord] = [
    (7, 2), (7, 5), (8, 6), (6, 4), (4, 4), (7, 8), (2, 4), (10, 5),
    (6, 10), (0, 4), (8, 0), (2, 0), (2, 5), (1, 10), (0, 10), (7, 5),
]

PROBE_P11X11_T15_8E9180: List[Coord] = [
    (7, 4), (7, 6), (5, 6), (3, 5), (6, 8), (9, 5), (5, 2), (1, 5),
    (5, 0), (4, 10), (0, 5), (10, 9), (10, 3), (9, 10), (10, 0),
]

EXACT_DIAGONAL_N1_TO_N9: Dict[int, List[Coord]] = {
    1: [(0, 0)],
    2: [(0, 0), (1, 1), (0, 0)],
    3: [(1, 1), (2, 2), (0, 0), (0, 0), (0, 0)],
    4: [(1, 1), (2, 2), (3, 3), (2, 0), (0, 1), (0, 3)],
    5: [(2, 2), (0, 4), (4, 2), (1, 3), (2, 0), (4, 4), (0, 0), (4, 0)],
    6: [(1, 2), (2, 3), (0, 4), (2, 0), (3, 5), (5, 4), (4, 1), (5, 0), (5, 2)],
    7: [(1, 1), (2, 2), (3, 3), (4, 4), (3, 6), (6, 3), (0, 3), (2, 0), (6, 0), (6, 6)],
    8: WITNESSES_P8X8_T12[0],
    9: WITNESSES_P9X9_T13[0]["seeds"],
}

# Independent Verifier 1: C++17 epoch-stamp flat-arena strict Pure-RUP LRAT checker
CPP17_STAMP_LRAT_SRC = r"""
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

struct StreamIn {
    FILE* fp = nullptr;
    char buf[1 << 20];
    size_t pos = 0, len = 0;
    bool piped = false;
    explicit StreamIn(const char* path) {
        std::string s(path);
        if (s.size() > 3 && s.substr(s.size() - 3) == ".gz") {
            std::string cmd = "gzip -dc '" + s + "'";
            fp = popen(cmd.c_str(), "r");
            piped = true;
        } else {
            fp = std::fopen(path, "rb");
        }
    }
    ~StreamIn() {
        if (fp) {
            if (piped) pclose(fp);
            else std::fclose(fp);
        }
    }
    inline int next_byte() {
        if (pos >= len) {
            len = std::fread(buf, 1, sizeof(buf), fp);
            pos = 0;
            if (len == 0) return EOF;
        }
        return (unsigned char)buf[pos++];
    }
};

int main(int argc, char** argv) {
    if (argc < 3) return 2;
    StreamIn cf(argv[1]);
    if (!cf.fp) return 2;
    int num_vars = 0, hdr_cls = 0;
    std::vector<int> arena;
    arena.reserve(1 << 23);
    std::vector<int64_t> cl_start(1, -1);
    std::vector<int> cl_len(1, -1);
    uint64_t fnv = 14695981039346656037ULL;

    int ch;
    while ((ch = cf.next_byte()) != EOF) {
        while (ch != EOF && ch <= 32) ch = cf.next_byte();
        if (ch == EOF) break;
        if (ch == 'c') {
            while (ch != EOF && ch != 10) ch = cf.next_byte();
            continue;
        }
        if (ch == 'p') {
            while (ch != EOF && (ch < '0' || ch > '9')) ch = cf.next_byte();
            while (ch >= '0' && ch <= '9') { num_vars = num_vars * 10 + (ch - '0'); ch = cf.next_byte(); }
            while (ch != EOF && (ch < '0' || ch > '9')) ch = cf.next_byte();
            while (ch >= '0' && ch <= '9') { hdr_cls = hdr_cls * 10 + (ch - '0'); ch = cf.next_byte(); }
            while (ch != EOF && ch != 10) ch = cf.next_byte();
            continue;
        }
        int64_t st = (int64_t)arena.size();
        int cnt = 0;
        while (true) {
            int sign = 1;
            if (ch == '-') { sign = -1; ch = cf.next_byte(); }
            int val = 0;
            while (ch >= '0' && ch <= '9') { val = val * 10 + (ch - '0'); ch = cf.next_byte(); }
            val *= sign;
            fnv ^= (uint64_t)(int64_t)val;
            fnv *= 1099511628211ULL;
            if (val == 0) break;
            if (std::abs(val) > num_vars) return 3;
            arena.push_back(val);
            ++cnt;
            while (ch != EOF && ch <= 32) ch = cf.next_byte();
            if (ch == EOF) return 3;
        }
        cl_start.push_back(st);
        cl_len.push_back(cnt);
    }
    if ((int)cl_start.size() - 1 != hdr_cls) return 4;

    int off = num_vars + 1;
    std::vector<int64_t> stamp(2 * num_vars + 4, 0);
    int64_t cur_st = 0;
    int64_t max_id = (int64_t)cl_start.size() - 1;
    int64_t add_steps = 0, del_steps = 0, total_hints = 0, rat_steps = 0, empty_id = 0;

    StreamIn lf(argv[2]);
    if (!lf.fp) return 2;
    std::vector<int> lits;
    std::vector<int64_t> hints;
    while ((ch = lf.next_byte()) != EOF) {
        while (ch != EOF && ch <= 32) ch = lf.next_byte();
        if (ch == EOF) break;
        if (ch == 'c') {
            while (ch != EOF && ch != 10) ch = lf.next_byte();
            continue;
        }
        int64_t cid = 0;
        while (ch >= '0' && ch <= '9') { cid = cid * 10 + (ch - '0'); ch = lf.next_byte(); }
        while (ch == 32 || ch == 9) ch = lf.next_byte();
        if (ch == 'd') {
            ++del_steps;
            ch = lf.next_byte();
            while (true) {
                while (ch == 32 || ch == 9 || ch == 13) ch = lf.next_byte();
                if (ch == 10 || ch == EOF) break;
                int sign = 1;
                if (ch == '-') { sign = -1; ch = lf.next_byte(); }
                int64_t did = 0;
                while (ch >= '0' && ch <= '9') { did = did * 10 + (ch - '0'); ch = lf.next_byte(); }
                did *= sign;
                if (did == 0) break;
                if (did < 0) return 5;
                if (did < (int64_t)cl_len.size()) cl_len[did] = -1;
            }
            while (ch != EOF && ch != 10) ch = lf.next_byte();
            continue;
        }
        if (cid <= max_id) return 6;
        if ((int64_t)cl_start.size() <= cid) {
            cl_start.resize(cid + 1, -1);
            cl_len.resize(cid + 1, -1);
        }
        lits.clear();
        while (true) {
            while (ch == 32 || ch == 9 || ch == 13) ch = lf.next_byte();
            int sign = 1;
            if (ch == '-') { sign = -1; ch = lf.next_byte(); }
            int val = 0;
            while (ch >= '0' && ch <= '9') { val = val * 10 + (ch - '0'); ch = lf.next_byte(); }
            val *= sign;
            if (val == 0) break;
            lits.push_back(val);
        }
        hints.clear();
        while (true) {
            while (ch == 32 || ch == 9 || ch == 13) ch = lf.next_byte();
            int sign = 1;
            if (ch == '-') { sign = -1; ch = lf.next_byte(); }
            int64_t h = 0;
            while (ch >= '0' && ch <= '9') { h = h * 10 + (ch - '0'); ch = lf.next_byte(); }
            h *= sign;
            if (h == 0) break;
            if (h < 0) { ++rat_steps; return 7; }
            hints.push_back(h);
        }
        while (ch != EOF && ch != 10) ch = lf.next_byte();

        ++add_steps;
        total_hints += (int64_t)hints.size();
        ++cur_st;
        bool conflict = false;
        for (int lit : lits) {
            if (lit == 0 || std::abs(lit) > num_vars) return 8;
            if (stamp[-lit + off] == cur_st) conflict = true;
            stamp[lit + off] = cur_st;
        }
        if (!conflict) {
            for (int64_t hid : hints) {
                if (hid <= 0 || hid >= (int64_t)cl_len.size() || cl_len[hid] < 0) return 9;
                const int* ptr = arena.data() + cl_start[hid];
                int ln = cl_len[hid];
                int unass = 0, ulit = 0;
                bool sat = false;
                for (int i = 0; i < ln; ++i) {
                    int lit = ptr[i];
                    if (stamp[-lit + off] == cur_st) { sat = true; break; }
                    if (stamp[lit + off] != cur_st) {
                        ++unass;
                        ulit = lit;
                        if (unass > 1) break;
                    }
                }
                if (sat) continue;
                if (unass == 0) { conflict = true; break; }
                if (unass == 1) stamp[-ulit + off] = cur_st;
                else return 10;
            }
        }
        if (!conflict) return 11;
        int64_t st = (int64_t)arena.size();
        for (int lit : lits) arena.push_back(lit);
        cl_start[cid] = st;
        cl_len[cid] = (int)lits.size();
        max_id = cid;
        if (lits.empty()) empty_id = cid;
    }
    if (empty_id == 0) return 12;
    char hexbuf[32];
    std::snprintf(hexbuf, sizeof(hexbuf), "%016llx", (unsigned long long)fnv);
    std::cout << "{\"engine\":\"cpp17_stamp_pure_rup_kernel\",\"verified\":true,\"rat_steps\":" << rat_steps
              << ",\"add_steps\":" << add_steps
              << ",\"del_steps\":" << del_steps
              << ",\"total_hints\":" << total_hints
              << ",\"empty_clause_id\":" << empty_id
              << ",\"cnf_fnv1a64\":\"" << hexbuf << "\"}\n";
    return 0;
}
"""

# Independent Verifier 2: Clean-room memory-safe Rust (#![forbid(unsafe_code)]) trail-stack Pure-RUP LRAT checker
RUST_SAFE_TRAIL_LRAT_SRC = r"""
#![forbid(unsafe_code)]
use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, Read};
use std::process::{Child, Command, Stdio, exit};

struct ByteScanner {
    rdr: BufReader<Box<dyn Read>>,
    buf: [u8; 1],
    child: Option<Child>,
}

impl ByteScanner {
    fn open(path: &str) -> Self {
        if path.ends_with(".gz") {
            let mut ch = Command::new("gzip")
                .arg("-dc")
                .arg(path)
                .stdout(Stdio::piped())
                .spawn()
                .unwrap_or_else(|_| exit(2));
            let out = ch.stdout.take().unwrap_or_else(|| exit(2));
            ByteScanner {
                rdr: BufReader::with_capacity(1 << 20, Box::new(out)),
                buf: [0u8; 1],
                child: Some(ch),
            }
        } else {
            let f = File::open(path).unwrap_or_else(|_| exit(2));
            ByteScanner {
                rdr: BufReader::with_capacity(1 << 20, Box::new(f)),
                buf: [0u8; 1],
                child: None,
            }
        }
    }

    #[inline]
    fn next_byte(&mut self) -> Option<u8> {
        let slice = self.rdr.fill_buf().unwrap_or_else(|_| exit(2));
        if slice.is_empty() {
            return None;
        }
        let b = slice[0];
        self.rdr.consume(1);
        let _ = self.buf[0];
        Some(b)
    }

    fn finish(mut self) {
        drop(self.rdr);
        if let Some(mut ch) = self.child.take() {
            let _ = ch.wait();
        }
    }
}

#[inline]
fn is_true(assign: &[i8], lit: i32) -> bool {
    let v = lit.unsigned_abs() as usize;
    (lit > 0 && assign[v] == 1) || (lit < 0 && assign[v] == -1)
}

#[inline]
fn is_false(assign: &[i8], lit: i32) -> bool {
    let v = lit.unsigned_abs() as usize;
    (lit > 0 && assign[v] == -1) || (lit < 0 && assign[v] == 1)
}

#[inline]
fn set_true(assign: &mut [i8], trail: &mut Vec<usize>, lit: i32) -> bool {
    let v = lit.unsigned_abs() as usize;
    let target: i8 = if lit > 0 { 1 } else { -1 };
    if assign[v] == -target {
        return false;
    }
    if assign[v] == 0 {
        assign[v] = target;
        trail.push(v);
    }
    true
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 3 {
        exit(2);
    }
    let mut cf = ByteScanner::open(&args[1]);
    let mut num_vars: usize = 0;
    let mut hdr_cls: usize = 0;
    let mut clauses: Vec<Option<Box<[i32]>>> = vec![None];
    let mut fnv: u64 = 14695981039346656037u64;

    while let Some(mut ch) = cf.next_byte() {
        while ch <= 32 {
            match cf.next_byte() {
                Some(nc) => ch = nc,
                None => break,
            }
        }
        if ch <= 32 {
            break;
        }
        if ch == b'c' {
            while let Some(nc) = cf.next_byte() {
                if nc == b'\n' {
                    break;
                }
            }
            continue;
        }
        if ch == b'p' {
            let mut c_opt = cf.next_byte();
            while let Some(c) = c_opt {
                if c.is_ascii_digit() {
                    break;
                }
                c_opt = cf.next_byte();
            }
            while let Some(c) = c_opt {
                if !c.is_ascii_digit() {
                    break;
                }
                num_vars = num_vars * 10 + (c - b'0') as usize;
                c_opt = cf.next_byte();
            }
            while let Some(c) = c_opt {
                if c.is_ascii_digit() {
                    break;
                }
                c_opt = cf.next_byte();
            }
            while let Some(c) = c_opt {
                if !c.is_ascii_digit() {
                    break;
                }
                hdr_cls = hdr_cls * 10 + (c - b'0') as usize;
                c_opt = cf.next_byte();
            }
            while let Some(c) = c_opt {
                if c == b'\n' {
                    break;
                }
                c_opt = cf.next_byte();
            }
            clauses.reserve(hdr_cls + 16384);
            continue;
        }
        let mut cl: Vec<i32> = Vec::new();
        loop {
            let mut sign: i32 = 1;
            if ch == b'-' {
                sign = -1;
                ch = cf.next_byte().unwrap_or_else(|| exit(3));
            }
            let mut val: i32 = 0;
            while ch.is_ascii_digit() {
                val = val * 10 + (ch - b'0') as i32;
                ch = cf.next_byte().unwrap_or(b' ');
            }
            val *= sign;
            fnv ^= (val as i64) as u64;
            fnv = fnv.wrapping_mul(1099511628211u64);
            if val == 0 {
                break;
            }
            if (val.unsigned_abs() as usize) > num_vars {
                exit(3);
            }
            cl.push(val);
            while ch <= 32 {
                ch = cf.next_byte().unwrap_or_else(|| exit(3));
            }
        }
        clauses.push(Some(cl.into_boxed_slice()));
    }
    cf.finish();
    if clauses.len() - 1 != hdr_cls {
        exit(4);
    }

    let mut assign: Vec<i8> = vec![0i8; num_vars + 2];
    let mut trail: Vec<usize> = Vec::with_capacity(512);
    let mut max_id: usize = clauses.len() - 1;
    let mut add_steps: u64 = 0;
    let mut del_steps: u64 = 0;
    let mut total_hints: u64 = 0;
    let mut empty_id: usize = 0;

    let mut lf = ByteScanner::open(&args[2]);
    let mut lits: Vec<i32> = Vec::with_capacity(256);
    let mut hints: Vec<i64> = Vec::with_capacity(512);

    while let Some(mut ch) = lf.next_byte() {
        while ch <= 32 {
            match lf.next_byte() {
                Some(nc) => ch = nc,
                None => break,
            }
        }
        if ch <= 32 {
            break;
        }
        if ch == b'c' {
            while let Some(nc) = lf.next_byte() {
                if nc == b'\n' {
                    break;
                }
            }
            continue;
        }
        let mut cid: usize = 0;
        while ch.is_ascii_digit() {
            cid = cid * 10 + (ch - b'0') as usize;
            ch = lf.next_byte().unwrap_or(b' ');
        }
        while ch == b' ' || ch == b'\t' {
            ch = lf.next_byte().unwrap_or(b'\n');
        }
        if ch == b'd' {
            del_steps += 1;
            let mut c_opt = lf.next_byte();
            loop {
                while let Some(c) = c_opt {
                    if c != b' ' && c != b'\t' && c != b'\r' {
                        break;
                    }
                    c_opt = lf.next_byte();
                }
                let mut c = match c_opt {
                    Some(x) if x != b'\n' => x,
                    _ => break,
                };
                let mut sign: i64 = 1;
                if c == b'-' {
                    sign = -1;
                    c = lf.next_byte().unwrap_or_else(|| exit(5));
                }
                let mut did: i64 = 0;
                while c.is_ascii_digit() {
                    did = did * 10 + (c - b'0') as i64;
                    c_opt = lf.next_byte();
                    match c_opt {
                        Some(nx) => c = nx,
                        None => break,
                    }
                }
                did *= sign;
                if did == 0 {
                    while let Some(rem) = c_opt {
                        if rem == b'\n' {
                            break;
                        }
                        c_opt = lf.next_byte();
                    }
                    break;
                }
                if did < 0 {
                    exit(5);
                }
                let idx = did as usize;
                if idx < clauses.len() {
                    clauses[idx] = None;
                }
            }
            continue;
        }
        if cid <= max_id {
            exit(6);
        }
        if clauses.len() <= cid {
            clauses.resize_with(cid + 1, || None);
        }
        lits.clear();
        let mut cur_opt = Some(ch);
        loop {
            while let Some(c) = cur_opt {
                if c != b' ' && c != b'\t' && c != b'\r' {
                    break;
                }
                cur_opt = lf.next_byte();
            }
            let mut c = cur_opt.unwrap_or_else(|| exit(6));
            let mut sign: i32 = 1;
            if c == b'-' {
                sign = -1;
                c = lf.next_byte().unwrap_or_else(|| exit(6));
            }
            let mut val: i32 = 0;
            while c.is_ascii_digit() {
                val = val * 10 + (c - b'0') as i32;
                cur_opt = lf.next_byte();
                match cur_opt {
                    Some(nx) => c = nx,
                    None => break,
                }
            }
            val *= sign;
            if val == 0 {
                break;
            }
            lits.push(val);
        }
        hints.clear();
        loop {
            while let Some(c) = cur_opt {
                if c != b' ' && c != b'\t' && c != b'\r' {
                    break;
                }
                cur_opt = lf.next_byte();
            }
            let mut c = cur_opt.unwrap_or_else(|| exit(6));
            let mut sign: i64 = 1;
            if c == b'-' {
                sign = -1;
                c = lf.next_byte().unwrap_or_else(|| exit(6));
            }
            let mut h: i64 = 0;
            while c.is_ascii_digit() {
                h = h * 10 + (c - b'0') as i64;
                cur_opt = lf.next_byte();
                match cur_opt {
                    Some(nx) => c = nx,
                    None => break,
                }
            }
            h *= sign;
            if h == 0 {
                while let Some(rem) = cur_opt {
                    if rem == b'\n' {
                        break;
                    }
                    cur_opt = lf.next_byte();
                }
                break;
            }
            if h < 0 {
                exit(7);
            }
            hints.push(h);
        }

        add_steps += 1;
        total_hints += hints.len() as u64;
        let mut conflict = false;
        for &lit in &lits {
            if lit == 0 || (lit.unsigned_abs() as usize) > num_vars {
                exit(8);
            }
            if !set_true(&mut assign, &mut trail, -lit) {
                conflict = true;
            }
        }
        if !conflict {
            for &hid in &hints {
                let idx = hid as usize;
                let cl = match clauses.get(idx).and_then(|x| x.as_ref()) {
                    Some(b) => b,
                    None => exit(9),
                };
                let mut unass: usize = 0;
                let mut ulit: i32 = 0;
                let mut sat = false;
                for &lit in cl.iter() {
                    if is_true(&assign, lit) {
                        sat = true;
                        break;
                    }
                    if !is_false(&assign, lit) {
                        unass += 1;
                        ulit = lit;
                        if unass > 1 {
                            break;
                        }
                    }
                }
                if sat {
                    continue;
                }
                if unass == 0 {
                    conflict = true;
                    break;
                }
                if unass == 1 {
                    if !set_true(&mut assign, &mut trail, ulit) {
                        conflict = true;
                        break;
                    }
                } else {
                    exit(10);
                }
            }
        }
        for v in trail.drain(..) {
            assign[v] = 0;
        }
        if !conflict {
            exit(11);
        }
        let is_empty = lits.is_empty();
        clauses[cid] = Some(lits.clone().into_boxed_slice());
        max_id = cid;
        if is_empty {
            empty_id = cid;
        }
    }
    lf.finish();
    if empty_id == 0 {
        exit(12);
    }
    println!(
        "{{\"engine\":\"rust_forbid_unsafe_trail_pure_rup_kernel\",\"verified\":true,\"rat_steps\":0,\"add_steps\":{},\"del_steps\":{},\"total_hints\":{},\"empty_clause_id\":{},\"cnf_fnv1a64\":\"{:016x}\"}}",
        add_steps, del_steps, total_hints, empty_id, fnv
    );
}
"""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


@dataclasses.dataclass(frozen=True)
class LratCheckSummary:
    verified: bool
    reason: str
    rat_steps: int
    add_steps: int
    del_steps: int
    total_hints: int
    empty_clause_id: int


def compute_clauses_fnv1a64(clauses: Sequence[Sequence[int]]) -> str:
    fnv = 14695981039346656037
    mask = (1 << 64) - 1
    prime = 1099511628211
    for cl in clauses:
        for lit in cl:
            val = lit & mask
            fnv = ((fnv ^ val) * prime) & mask
        fnv = ((fnv ^ 0) * prime) & mask
    return f"{fnv:016x}"


def grid_neighbors(m: int, n: int) -> List[List[int]]:
    nbrs: List[List[int]] = [[] for _ in range(m * n)]
    for r in range(m):
        for c in range(n):
            v = r * n + c
            for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1)):
                nr, nc = r + dr, c + dc
                if 0 <= nr < m and 0 <= nc < n:
                    nbrs[v].append(nr * n + nc)
    return nbrs


def get_automorphisms(m: int, n: int) -> List[List[int]]:
    autos: List[List[int]] = []
    for fr in (0, 1):
        for fc in (0, 1):
            perm = [
                (m - 1 - r if fr else r) * n + (n - 1 - c if fc else c)
                for r in range(m)
                for c in range(n)
            ]
            autos.append(perm)
            if m == n:
                perm_t = [
                    (n - 1 - c if fc else c) * m + (m - 1 - r if fr else r)
                    for r in range(m)
                    for c in range(n)
                ]
                autos.append(perm_t)
    return autos


def canonical_d2_pairs(m: int, n: int) -> Tuple[int, List[Tuple[int, int]]]:
    v_cnt = m * n
    autos = get_automorphisms(m, n)
    all_pairs: Set[Tuple[int, int]] = set()
    d2_pairs: Set[Tuple[int, int]] = set()
    for u in range(v_cnt):
        ru, cu = divmod(u, n)
        for v in range(u + 1, v_cnt):
            rv, cv = divmod(v, n)
            rep = min(tuple(sorted((p[u], p[v]))) for p in autos)
            all_pairs.add(rep)
            if abs(ru - rv) + abs(cu - cv) == 2:
                d2_pairs.add(rep)
    return len(all_pairs), sorted(d2_pairs)


def unit_square_perimeter(burned: Set[Coord]) -> int:
    edges = 0
    for r, c in burned:
        if (r + 1, c) in burned:
            edges += 1
        if (r, c + 1) in burned:
            edges += 1
    return 4 * len(burned) - 2 * edges


def simulate_b2_set_lyapunov_4cut(m: int, n: int, sources: Sequence[Coord]) -> Dict[str, Any]:
    burned: Set[Coord] = set()
    counts: List[int] = []
    semi_perims: List[int] = []
    passive_losses: List[int] = []
    active_losses: List[int] = []
    passive_ok = True
    active_ok = True

    for step, (sr, sc) in enumerate(sources, start=1):
        require(0 <= sr < m and 0 <= sc < n, f"Out-of-bounds source {(sr, sc)} at step {step}")
        p_before = unit_square_perimeter(burned)
        passive_new: Set[Coord] = set()
        deg_in_burned: Dict[Coord, int] = {}
        for r in range(m):
            for c in range(n):
                if (r, c) not in burned:
                    cnt = sum(
                        1
                        for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1))
                        if (r + dr, c + dc) in burned
                    )
                    if cnt >= 2:
                        passive_new.add((r, c))
                        deg_in_burned[(r, c)] = cnt

        p_loss = sum(deg_in_burned[v] - 2 for v in passive_new)
        for r, c in passive_new:
            if (r + 1, c) in passive_new:
                p_loss += 1
            if (r, c + 1) in passive_new:
                p_loss += 1

        after_spread = burned | passive_new
        p_after_spread = unit_square_perimeter(after_spread)
        require(
            p_before - p_after_spread == 2 * p_loss,
            f"Passive 4-cut identity failed at step {step}",
        )
        if p_after_spread > p_before:
            passive_ok = False

        if (sr, sc) in after_spread:
            a_loss = 2
        else:
            a_loss = sum(
                1
                for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1))
                if (sr + dr, sc + dc) in after_spread
            )

        burned = after_spread | {(sr, sc)}
        p_after_src = unit_square_perimeter(burned)
        require(
            p_after_src - p_after_spread == 4 - 2 * a_loss,
            f"Active 4-cut identity failed at step {step}",
        )
        if p_after_src > p_after_spread + 4:
            active_ok = False

        counts.append(len(burned))
        semi_perims.append(p_after_src // 2)
        passive_losses.append(p_loss)
        active_losses.append(a_loss)

    full_semi = m + n
    total_slack = sum(passive_losses) + sum(active_losses)
    done = bool(counts) and counts[-1] == m * n and semi_perims[-1] == full_semi
    if done:
        require(
            total_slack == 2 * len(sources) - (m + n),
            f"Global 4-boundary cut slack mismatch: {total_slack} vs {2 * len(sources) - (m + n)}",
        )
    return {
        "ok": done and passive_ok and active_ok,
        "burned": len(burned),
        "unburned_coords": sorted(
            (r, c) for r in range(m) for c in range(n) if (r, c) not in burned
        ),
        "total": m * n,
        "trace_counts": counts,
        "trace_semi_perims": semi_perims,
        "passive_losses": passive_losses,
        "active_losses": active_losses,
        "total_semi_perim_slack": total_slack,
    }


def simulate_b2_grid2d(m: int, n: int, sources: Sequence[Coord]) -> Tuple[bool, int, List[int]]:
    grid = [[False] * n for _ in range(m)]
    counts: List[int] = []
    for sr, sc in sources:
        require(0 <= sr < m and 0 <= sc < n, f"Out-of-bounds source {(sr, sc)}")
        to_burn: List[Coord] = []
        for r in range(m):
            for c in range(n):
                if not grid[r][c]:
                    nb = (
                        (1 if r > 0 and grid[r - 1][c] else 0)
                        + (1 if r + 1 < m and grid[r + 1][c] else 0)
                        + (1 if c > 0 and grid[r][c - 1] else 0)
                        + (1 if c + 1 < n and grid[r][c + 1] else 0)
                    )
                    if nb >= 2:
                        to_burn.append((r, c))
        for r, c in to_burn:
            grid[r][c] = True
        grid[sr][sc] = True
        counts.append(sum(1 for r in range(m) for c in range(n) if grid[r][c]))
    final_cnt = counts[-1] if counts else 0
    return (final_cnt == m * n), final_cnt, counts


def simulate_b2_bitboard(m: int, n: int, sources: Sequence[Coord]) -> Tuple[bool, int, List[int]]:
    total = m * n
    all_mask = (1 << total) - 1
    not_l = 0
    not_r = 0
    for r in range(m):
        for c in range(n):
            bit = 1 << (r * n + c)
            if c > 0:
                not_l |= bit
            if c < n - 1:
                not_r |= bit
    mask = 0
    counts: List[int] = []
    for sr, sc in sources:
        require(0 <= sr < m and 0 <= sc < n, f"Out-of-bounds source {(sr, sc)}")
        a = (mask << n) & all_mask
        b = mask >> n
        c_sh = (mask << 1) & not_l
        d_sh = (mask >> 1) & not_r
        mask = mask | (a & b) | (c_sh & d_sh) | ((a | b) & (c_sh | d_sh))
        mask |= 1 << (sr * n + sc)
        counts.append(mask.bit_count())
    return (mask == all_mask), mask.bit_count(), counts


def reorder_to_canonical_early_trigger_d2(m: int, n: int, seq: Sequence[Coord]) -> List[Coord]:
    require(len(seq) < m * n, "Early-trigger requires T < m * n")
    burned: Set[Coord] = set()
    first_pair: Optional[Tuple[int, int]] = None
    trigger_round = -1
    for idx, s_cur in enumerate(seq):
        passive_new: List[Coord] = []
        for r in range(m):
            for c in range(n):
                if (r, c) not in burned:
                    cnt = sum(
                        1
                        for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1))
                        if (r + dr, c + dc) in burned
                    )
                    if cnt >= 2:
                        passive_new.append((r, c))
        if passive_new and first_pair is None:
            vr, vc = passive_new[0]
            nbr_indices: List[int] = []
            seen_coords: Set[Coord] = set()
            for j in range(idx):
                if abs(seq[j][0] - vr) + abs(seq[j][1] - vc) == 1 and seq[j] not in seen_coords:
                    nbr_indices.append(j)
                    seen_coords.add(seq[j])
                    if len(nbr_indices) == 2:
                        break
            require(len(nbr_indices) == 2, "Failed to extract 2 distinct neighbors at first passive trigger")
            first_pair = (nbr_indices[0], nbr_indices[1])
            trigger_round = idx
            break
        burned.update(passive_new)
        burned.add(s_cur)

    require(first_pair is not None and trigger_round >= 2, "No passive trigger occurred")
    i0, j0 = first_pair
    reordered_prefix = [seq[i0], seq[j0]] + [
        seq[k] for k in range(trigger_round) if k not in (i0, j0)
    ]
    reordered = reordered_prefix + list(seq[trigger_round:])

    u0 = reordered[0][0] * n + reordered[0][1]
    v0 = reordered[1][0] * n + reordered[1][1]
    autos = get_automorphisms(m, n)
    best_perm: Optional[List[int]] = None
    best_swap = False
    best_pair: Optional[Tuple[int, int]] = None
    for p in autos:
        pu, pv = p[u0], p[v0]
        cand = (pu, pv) if pu <= pv else (pv, pu)
        sw = pu > pv
        if best_pair is None or cand < best_pair:
            best_pair = cand
            best_perm = p
            best_swap = sw
    require(best_perm is not None, "No automorphism found")
    mapped = [
        (best_perm[r * n + c] // n, best_perm[r * n + c] % n)
        for (r, c) in reordered
    ]
    if best_swap:
        mapped[0], mapped[1] = mapped[1], mapped[0]
    return mapped


def add_sinz_eo1(lits: Sequence[int], top: int, clauses: List[List[int]]) -> int:
    clauses.append(list(lits))
    k = len(lits)
    if k <= 1:
        return top
    aux = [top + 1 + i for i in range(k - 1)]
    top += k - 1
    clauses.append([-lits[0], aux[0]])
    for i in range(1, k - 1):
        clauses.append([-lits[i], aux[i]])
        clauses.append([-aux[i - 1], aux[i]])
        clauses.append([-lits[i], -aux[i - 1]])
    clauses.append([-lits[k - 1], -aux[k - 2]])
    return top


def add_sinz_atmost(lits: Sequence[int], bound: int, top: int, clauses: List[List[int]]) -> int:
    n_lits = len(lits)
    if bound < 0:
        clauses.append([])
        return top
    if bound == 0:
        for x in lits:
            clauses.append([-x])
        return top
    if n_lits <= bound:
        return top
    reg: List[List[int]] = []
    for i in range(n_lits - 1):
        lim = min(i + 1, bound)
        row = [top + 1 + j for j in range(lim)]
        top += lim
        reg.append(row)
    clauses.append([-lits[0], reg[0][0]])
    for i in range(1, n_lits - 1):
        lim = min(i + 1, bound)
        clauses.append([-lits[i], reg[i][0]])
        clauses.append([-reg[i - 1][0], reg[i][0]])
        for j in range(1, lim):
            clauses.append([-lits[i], -reg[i - 1][j - 1], reg[i][j]])
            if j < len(reg[i - 1]):
                clauses.append([-reg[i - 1][j], reg[i][j]])
        if i >= bound:
            clauses.append([-lits[i], -reg[i - 1][bound - 1]])
    clauses.append([-lits[n_lits - 1], -reg[n_lits - 2][bound - 1]])
    return top


def build_4cut_early_trigger_cnf(
    m: int,
    n: int,
    horizon: int,
    enable_symmetry: bool = True,
    enable_4cut: bool = True,
) -> Tuple[int, List[List[int]], Dict[str, Any]]:
    v_cnt = m * n
    nbrs = grid_neighbors(m, n)
    clauses: List[List[int]] = []
    top = 0

    def alloc_one() -> int:
        nonlocal top
        top += 1
        return top

    def alloc_many(k: int) -> List[int]:
        nonlocal top
        cur = top + 1
        top += k
        return [cur + i for i in range(k)]

    b = [[0] * v_cnt] + [[alloc_one() for _ in range(v_cnt)] for _ in range(horizon)]
    s = [[0] * v_cnt] + [[alloc_one() for _ in range(v_cnt)] for _ in range(horizon)]
    loss_lits: List[int] = []

    for t in range(1, horizon + 1):
        top = add_sinz_eo1(s[t], top, clauses)
        if t == 1:
            for v in range(v_cnt):
                clauses.append([-b[1][v], s[1][v]])
                clauses.append([-s[1][v], b[1][v]])
        elif t == 2:
            for v in range(v_cnt):
                clauses.append([-b[1][v], b[2][v]])
                clauses.append([-s[2][v], b[2][v]])
                clauses.append([-b[2][v], b[1][v], s[2][v]])
        else:
            p = [alloc_one() for _ in range(v_cnt)]
            a = [alloc_one() for _ in range(v_cnt)]
            act_ge: List[int] = []
            if enable_4cut:
                act_ge = alloc_many(4)
                clauses.append([-act_ge[1], act_ge[0]])
                clauses.append([-act_ge[2], act_ge[1]])
                clauses.append([-act_ge[3], act_ge[2]])
                loss_lits.extend(act_ge)

            for v in range(v_cnt):
                nb = nbrs[v]
                deg = len(nb)
                clauses.append([-p[v], -b[t - 1][v]])
                for i in range(deg):
                    for j in range(i + 1, deg):
                        clauses.append([b[t - 1][v], -b[t - 1][nb[i]], -b[t - 1][nb[j]], p[v]])
                if deg < 2:
                    clauses.append([-p[v]])
                else:
                    for om in range(deg):
                        clauses.append([-p[v]] + [b[t - 1][nb[idx]] for idx in range(deg) if idx != om])

                clauses.append([-b[t - 1][v], a[v]])
                clauses.append([-p[v], a[v]])
                clauses.append([-a[v], b[t - 1][v], p[v]])

                clauses.append([-a[v], b[t][v]])
                clauses.append([-s[t][v], b[t][v]])
                clauses.append([-b[t][v], a[v], s[t][v]])

                if enable_4cut:
                    if deg >= 3:
                        l_p3 = alloc_one()
                        for i in range(deg):
                            for j in range(i + 1, deg):
                                for k in range(j + 1, deg):
                                    clauses.append([-p[v], -b[t - 1][nb[i]], -b[t - 1][nb[j]], -b[t - 1][nb[k]], l_p3])
                        loss_lits.append(l_p3)
                    if deg == 4:
                        l_p4 = alloc_one()
                        clauses.append([-p[v], -b[t - 1][nb[0]], -b[t - 1][nb[1]], -b[t - 1][nb[2]], -b[t - 1][nb[3]], l_p4])
                        loss_lits.append(l_p4)

                    clauses.append([-s[t][v], -a[v], act_ge[1]])
                    for i in range(deg):
                        clauses.append([-s[t][v], a[v], -a[nb[i]], act_ge[0]])
                    for i in range(deg):
                        for j in range(i + 1, deg):
                            clauses.append([-s[t][v], a[v], -a[nb[i]], -a[nb[j]], act_ge[1]])
                    for i in range(deg):
                        for j in range(i + 1, deg):
                            for k in range(j + 1, deg):
                                clauses.append([-s[t][v], a[v], -a[nb[i]], -a[nb[j]], -a[nb[k]], act_ge[2]])
                    if deg == 4:
                        clauses.append([-s[t][v], a[v], -a[nb[0]], -a[nb[1]], -a[nb[2]], -a[nb[3]], act_ge[3]])

            if enable_4cut:
                for u in range(v_cnt):
                    for w in nbrs[u]:
                        if u < w:
                            l_pp = alloc_one()
                            clauses.append([-p[u], -p[w], l_pp])
                            loss_lits.append(l_pp)

    for v in range(v_cnt):
        clauses.append([b[horizon][v]])

    all_pair_cnt, d2_list = canonical_d2_pairs(m, n)
    if enable_symmetry and horizon >= 2 and v_cnt > horizon:
        d2_set = set(d2_list)
        for u in range(v_cnt):
            for v in range(v_cnt):
                if (u, v) not in d2_set:
                    clauses.append([-s[1][u], -s[2][v]])

    slack = 2 * horizon - (m + n)
    if enable_4cut and horizon >= 3 and enable_symmetry and v_cnt > horizon:
        top = add_sinz_atmost(loss_lits, slack, top, clauses)

    meta = {
        "vertices": v_cnt,
        "horizon": horizon,
        "semi_perimeter_target": m + n,
        "four_boundary_deficit": 2 * (m + n),
        "max_semi_perimeter_slack": slack,
        "all_pair_orbits": all_pair_cnt,
        "early_trigger_d2_orbits": len(d2_list),
        "loss_literals_count": len(loss_lits),
        "clauses_fnv1a64": compute_clauses_fnv1a64(clauses),
    }
    return top, clauses, meta


def verify_lrat_pure_rup_python(
    num_vars: int,
    clauses: Sequence[Sequence[int]],
    lrat_text: str,
) -> LratCheckSummary:
    if num_vars < 0:
        return LratCheckSummary(False, "negative_num_vars", 0, 0, 0, 0, 0)
    db: Dict[int, Tuple[int, ...]] = {}
    for idx, cl in enumerate(clauses):
        tup = tuple(int(x) for x in cl)
        for lit in tup:
            if lit == 0 or abs(lit) > num_vars:
                return LratCheckSummary(False, f"invalid_cnf_lit_{lit}", 0, 0, 0, 0, 0)
        db[idx + 1] = tup

    off = num_vars + 1
    stamp = [0] * (2 * num_vars + 4)
    cur_st = 0
    max_id = len(clauses)
    add_steps = 0
    del_steps = 0
    total_hints = 0
    empty_id = 0

    for raw in lrat_text.splitlines():
        toks = raw.strip().split()
        if not toks or toks[0] == "c":
            continue
        if len(toks) >= 2 and toks[1] == "d":
            if toks[-1] != "0":
                return LratCheckSummary(False, "malformed_del", 0, add_steps, del_steps, total_hints, 0)
            del_steps += 1
            for tok in toks[2:-1]:
                did = int(tok)
                if did <= 0:
                    return LratCheckSummary(False, f"invalid_del_{did}", 0, add_steps, del_steps, total_hints, 0)
                db.pop(did, None)
            continue
        nums = [int(t) for t in toks]
        if len(nums) < 3 or nums[-1] != 0:
            return LratCheckSummary(False, "malformed_add", 0, add_steps, del_steps, total_hints, 0)
        cid = nums[0]
        if cid <= max_id or cid in db:
            return LratCheckSummary(False, f"non_monotonic_id_{cid}", 0, add_steps, del_steps, total_hints, 0)
        z1 = nums.index(0, 1)
        lits = tuple(nums[1:z1])
        hints = nums[z1 + 1 : -1]
        for h in hints:
            if h == 0:
                return LratCheckSummary(False, f"zero_hint_{cid}", 0, add_steps, del_steps, total_hints, 0)
            if h < 0:
                return LratCheckSummary(False, f"rat_hint_forbidden_{cid}", 1, add_steps, del_steps, total_hints, 0)
        add_steps += 1
        total_hints += len(hints)
        cur_st += 1
        conflict = False
        for lit in lits:
            if lit == 0 or abs(lit) > num_vars:
                return LratCheckSummary(False, f"bad_lit_{lit}_{cid}", 0, add_steps, del_steps, total_hints, 0)
            if stamp[-lit + off] == cur_st:
                conflict = True
            stamp[lit + off] = cur_st
        if not conflict:
            for hid in hints:
                cl = db.get(hid)
                if cl is None:
                    return LratCheckSummary(False, f"missing_hint_{hid}_{cid}", 0, add_steps, del_steps, total_hints, 0)
                unass = 0
                ulit = 0
                sat = False
                for lit in cl:
                    if stamp[-lit + off] == cur_st:
                        sat = True
                        break
                    if stamp[lit + off] != cur_st:
                        unass += 1
                        ulit = lit
                        if unass > 1:
                            break
                if sat:
                    continue
                if unass == 0:
                    conflict = True
                    break
                if unass == 1:
                    stamp[-ulit + off] = cur_st
                else:
                    return LratCheckSummary(False, f"non_unit_hint_{hid}_{cid}", 0, add_steps, del_steps, total_hints, 0)
        if not conflict:
            return LratCheckSummary(False, f"rup_no_conflict_{cid}", 0, add_steps, del_steps, total_hints, 0)
        db[cid] = lits
        max_id = cid
        if len(lits) == 0:
            empty_id = cid

    if empty_id == 0:
        return LratCheckSummary(False, "missing_empty_clause", 0, add_steps, del_steps, total_hints, 0)
    return LratCheckSummary(True, "OK", 0, add_steps, del_steps, total_hints, empty_id)


def ensure_cpp17_lrat_binary() -> Path:
    h = hashlib.sha256(CPP17_STAMP_LRAT_SRC.encode("utf-8")).hexdigest()[:12]
    base = Path("/dev/shm") if Path("/dev/shm").is_dir() else Path(tempfile.gettempdir())
    bin_p = base / f"b2_cpp17_rup_{h}"
    if not bin_p.is_file():
        src_p = base / f"b2_cpp17_rup_{h}.cpp"
        src_p.write_text(CPP17_STAMP_LRAT_SRC, encoding="utf-8")
        subprocess.run(
            ["g++", "-O3", "-std=c++17", str(src_p), "-o", str(bin_p)],
            check=True,
            capture_output=True,
            text=True,
        )
    return bin_p


def ensure_rust_safe_lrat_binary() -> Path:
    rustc = shutil.which("rustc") or "/home/alp/.cargo/bin/rustc"
    require(Path(rustc).is_file(), f"rustc not found at {rustc}")
    h = hashlib.sha256(RUST_SAFE_TRAIL_LRAT_SRC.encode("utf-8")).hexdigest()[:12]
    base = Path("/dev/shm") if Path("/dev/shm").is_dir() else Path(tempfile.gettempdir())
    bin_p = base / f"b2_rust_safe_rup_{h}"
    if not bin_p.is_file():
        src_p = base / f"b2_rust_safe_rup_{h}.rs"
        src_p.write_text(RUST_SAFE_TRAIL_LRAT_SRC, encoding="utf-8")
        subprocess.run(
            [rustc, "-C", "opt-level=3", "--edition=2021", str(src_p), "-o", str(bin_p)],
            check=True,
            capture_output=True,
            text=True,
        )
    return bin_p


def stream_uncompressed_sha256_and_len(path: Path) -> Tuple[str, int]:
    h = hashlib.sha256()
    total = 0
    if path.suffix == ".gz":
        with subprocess.Popen(["gzip", "-dc", str(path)], stdout=subprocess.PIPE) as proc:
            out = proc.stdout
            if out is not None:
                while True:
                    chunk = out.read(1 << 20)
                    if not chunk:
                        break
                    h.update(chunk)
                    total += len(chunk)
                out.close()
            rc = proc.wait()
        require(rc == 0, f"gzip -dc failed on {path}")
        return h.hexdigest(), total
    raw = path.read_bytes()
    h.update(raw)
    return h.hexdigest(), len(raw)


def dual_verify_lrat_pair(cnf_path: Path, lrat_path: Path) -> Dict[str, Any]:
    cpp_bin = ensure_cpp17_lrat_binary()
    rust_bin = ensure_rust_safe_lrat_binary()
    with subprocess.Popen(
        [str(cpp_bin), str(cnf_path), str(lrat_path)],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    ) as p_cpp, subprocess.Popen(
        [str(rust_bin), str(cnf_path), str(lrat_path)],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    ) as p_rust:
        cnf_sha, cnf_bytes = stream_uncompressed_sha256_and_len(cnf_path)
        lrat_sha, lrat_bytes = stream_uncompressed_sha256_and_len(lrat_path)
        out_cpp, err_cpp = p_cpp.communicate()
        out_rust, err_rust = p_rust.communicate()
        require(p_cpp.returncode == 0, f"C++17 LRAT verifier failed rc={p_cpp.returncode}: {err_cpp}")
        require(p_rust.returncode == 0, f"Rust LRAT verifier failed rc={p_rust.returncode}: {err_rust}")

    res_cpp = json.loads(out_cpp)
    res_rust = json.loads(out_rust)
    for key in ("verified", "rat_steps", "add_steps", "del_steps", "total_hints", "empty_clause_id", "cnf_fnv1a64"):
        require(
            res_cpp[key] == res_rust[key],
            f"C++17 vs Rust LRAT verifier mismatch on {key}: {res_cpp[key]} vs {res_rust[key]}",
        )
    require(res_cpp["verified"] is True and res_cpp["rat_steps"] == 0, "Non-zero RAT or unverified")

    return {
        "dual_verified": True,
        "engines": [res_cpp["engine"], res_rust["engine"]],
        "rat_steps": int(res_cpp["rat_steps"]),
        "add_steps": int(res_cpp["add_steps"]),
        "del_steps": int(res_cpp["del_steps"]),
        "total_hints": int(res_cpp["total_hints"]),
        "empty_clause_id": int(res_cpp["empty_clause_id"]),
        "cnf_fnv1a64": str(res_cpp["cnf_fnv1a64"]),
        "cnf_uncompressed_bytes": cnf_bytes,
        "cnf_uncompressed_sha256": cnf_sha,
        "lrat_uncompressed_bytes": lrat_bytes,
        "lrat_uncompressed_sha256": lrat_sha,
        "cnf_stored_path": str(cnf_path),
        "cnf_stored_bytes": cnf_path.stat().st_size,
        "cnf_stored_sha256": hashlib.sha256(cnf_path.read_bytes()).hexdigest(),
        "lrat_stored_path": str(lrat_path),
        "lrat_stored_bytes": lrat_path.stat().st_size,
        "lrat_stored_sha256": hashlib.sha256(lrat_path.read_bytes()).hexdigest(),
    }


def verify_cpsat_grid_b2(m: int, n: int, horizon: int, max_time_s: float = 5.0) -> str:
    v_cnt = m * n
    nbrs = grid_neighbors(m, n)
    mdl = cp_model.CpModel()
    b = [[mdl.NewBoolVar(f"b_{t}_{v}") for v in range(v_cnt)] for t in range(horizon)]
    s = [[mdl.NewBoolVar(f"s_{t}_{v}") for v in range(v_cnt)] for t in range(horizon)]
    for t in range(horizon):
        mdl.AddExactlyOne(s[t])
    for v in range(v_cnt):
        mdl.Add(b[0][v] == s[0][v])
    for t in range(1, horizon):
        for v in range(v_cnt):
            p_tv = mdl.NewBoolVar(f"p_{t}_{v}")
            if len(nbrs[v]) < 2:
                mdl.Add(p_tv == 0)
            else:
                s_nb = sum(b[t - 1][u] for u in nbrs[v])
                mdl.Add(s_nb >= 2 * p_tv)
                mdl.Add(s_nb <= 1 + (len(nbrs[v]) - 1) * p_tv)
            mdl.Add(b[t][v] <= b[t - 1][v] + p_tv + s[t][v])
            mdl.Add(b[t][v] >= b[t - 1][v])
            mdl.Add(b[t][v] >= p_tv)
            mdl.Add(b[t][v] >= s[t][v])
    for v in range(v_cnt):
        mdl.Add(b[horizon - 1][v] == 1)
    slv = cp_model.CpSolver()
    slv.parameters.max_time_in_seconds = max_time_s
    slv.parameters.num_search_workers = 2
    return slv.StatusName(slv.Solve(mdl))


def run_live_kissat_drat_lrat_check(m: int, n: int, horizon: int) -> Dict[str, Any]:
    """Run live Kissat (--no-binary --plain) + drat-trim -U -L + Dual (C++17 + safe Rust) LRAT
    (+ Pure-Python LRAT & CaDiCaL when m * n <= 64).
    """
    nv, cls, meta = build_4cut_early_trigger_cnf(m, n, horizon, enable_symmetry=True, enable_4cut=True)
    dimacs = (
        f"p cnf {nv} {len(cls)}\n"
        + "\n".join(" ".join(map(str, c)) + " 0" for c in cls)
        + "\n"
    ).encode("ascii")
    kissat_bin = shutil.which("kissat") or "/home/alp/.local/bin/kissat"
    drat_bin = shutil.which("drat-trim") or "/home/alp/.local/bin/drat-trim"
    cadical_bin = shutil.which("cadical") or "/usr/bin/cadical"
    shm = "/dev/shm" if Path("/dev/shm").is_dir() else None
    with tempfile.TemporaryDirectory(dir=shm) as td:
        td_p = Path(td)
        cnf_p = td_p / "inst.cnf"
        drat_p = td_p / "inst.drat"
        lrat_p = td_p / "inst.lrat"
        cnf_p.write_bytes(dimacs)
        pk = subprocess.run(
            [kissat_bin, "--no-binary", "--plain", "-q", str(cnf_p), str(drat_p)],
            capture_output=True,
            text=True,
            timeout=15,
        )
        require(pk.returncode == 20, f"Kissat expected 20 (UNSAT), got {pk.returncode}")
        pd = subprocess.run(
            [drat_bin, str(cnf_p), str(drat_p), "-U", "-L", str(lrat_p)],
            capture_output=True,
            text=True,
            timeout=20,
        )
        require(pd.returncode == 0 and "s VERIFIED" in pd.stdout, f"drat-trim -U -L failed: {pd.stdout}")
        dual_res = dual_verify_lrat_pair(cnf_p, lrat_p)
        py_verified = False
        cadical_checked = False
        if m * n <= 64:
            py_rup = verify_lrat_pure_rup_python(nv, cls, lrat_p.read_text(encoding="ascii"))
            require(py_rup.verified and py_rup.rat_steps == 0, f"Pure-Python LRAT failed: {py_rup.reason}")
            py_verified = True
            pc = subprocess.run([cadical_bin, "-q", str(cnf_p)], capture_output=True, text=True, timeout=10)
            require(pc.returncode == 20, f"CaDiCaL expected 20 (UNSAT), got {pc.returncode}")
            cadical_checked = True
    return {
        "grid": f"P_{m}xP_{n}",
        "unsat_horizon": horizon,
        "vars": nv,
        "clauses": len(cls),
        "clauses_fnv1a64": meta["clauses_fnv1a64"],
        "kissat_plain_no_binary_unsat": True,
        "drat_trim_U_L_verified": True,
        "dual_cpp17_and_safe_rust_rup_verified": dual_res["dual_verified"],
        "pure_python_rup_verified": py_verified,
        "rat_steps": dual_res["rat_steps"],
        "add_steps": dual_res["add_steps"],
        "cadical_unsat": cadical_checked,
    }


def verify_constructive_early_trigger_permutations(samples: int = 80) -> Dict[str, Any]:
    rng = random.Random(20261208)
    _, d2_orbits_9 = canonical_d2_pairs(9, 9)
    d2_set_9 = set(d2_orbits_9)
    tested = 0
    for idx in range(samples):
        base = list(WITNESSES_P9X9_T13[idx % len(WITNESSES_P9X9_T13)]["seeds"])
        autos = get_automorphisms(9, 9)
        perm = autos[rng.randrange(len(autos))]
        transformed = [(perm[r * 9 + c] // 9, perm[r * 9 + c] % 9) for (r, c) in base]
        if rng.randrange(2) == 1:
            transformed[0], transformed[1] = transformed[1], transformed[0]
        adv = [(0, 0)] + [s for s in transformed if s != (0, 0)]
        if len(adv) < 14:
            adv.append((8, 8))
        ok_adv, cnt_adv, _ = simulate_b2_bitboard(9, 9, adv)
        require(ok_adv and cnt_adv == 81, "Adversarial schedule did not burn 81/81")
        canon = reorder_to_canonical_early_trigger_d2(9, 9, adv)
        require(len(canon) == len(adv), "Length changed under early-trigger canonicalization")
        u0 = canon[0][0] * 9 + canon[0][1]
        v0 = canon[1][0] * 9 + canon[1][1]
        require((u0, v0) in d2_set_9, f"Canonicalized pair {(u0, v0)} not in 40 canonical d_1=2 orbits")
        sim_c = simulate_b2_set_lyapunov_4cut(9, 9, canon)
        require(
            sim_c["ok"] and sim_c["burned"] == 81 and sim_c["total_semi_perim_slack"] == 2 * len(canon) - 18,
            "Canonicalized schedule failed full burning or 4-cut slack identity",
        )
        tested += 1
    return {"adversarial_schedules_tested": tested, "canonical_d2_orbits_9x9": len(d2_set_9), "all_passed": True}


def audit_hygiene(paths: Sequence[Path]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for p in paths:
        if not p.is_file():
            continue
        raw = p.read_bytes()
        txt = raw.decode("utf-8")
        c36 = txt.count(chr(36))
        require(c36 == 0, f"ASCII-36 violation in {p}: {c36}")
        assert_cnt = 0
        if p.suffix == ".py":
            tree = ast.parse(txt, filename=str(p))
            assert_cnt = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Assert))
            require(assert_cnt == 0, f"ast.Assert violation in {p}: {assert_cnt}")
        if p.suffix == ".lean":
            code_lines = [
                ln.split("--")[0]
                for ln in txt.splitlines()
                if not ln.strip().startswith("--")
            ]
            joined = "\n".join(code_lines)
            cleaned: List[str] = []
            i = 0
            depth = 0
            while i < len(joined):
                if joined[i : i + 2] == "/-":
                    depth += 1
                    i += 2
                elif joined[i : i + 2] == "-/" and depth > 0:
                    depth -= 1
                    i += 2
                else:
                    if depth == 0:
                        cleaned.append(joined[i])
                    i += 1
            active_code = "".join(cleaned)
            for forbidden in ("sorry", "native_decide", "axiom"):
                require(forbidden not in active_code, f"Forbidden token {forbidden} in {p}")
        key = str(p.relative_to(REPO_ROOT)) if p.is_relative_to(REPO_ROOT) else str(p)
        out[key] = {
            "bytes": len(raw),
            "sha256": hashlib.sha256(raw).hexdigest(),
            "chr36_count": c36,
            "ast_assert_count": assert_cnt,
        }
    return out


def run_all_verifications(write_json: bool = True, live_t11: bool = False) -> Dict[str, Any]:
    t0 = time.time()

    calibration: Dict[str, Any] = {}
    for k, exact_val in ((1, 1), (2, 3), (3, 5), (4, 6)):
        if exact_val > 1:
            for sym, cut in ((False, False), (True, False), (True, True)):
                _, cl_u, _ = build_4cut_early_trigger_cnf(k, k, exact_val - 1, enable_symmetry=sym, enable_4cut=cut)
                with Solver(name="cadical195", bootstrap_with=cl_u) as slv:
                    require(not slv.solve(), f"UNSAT calibration failed at k={k}")
            require(verify_cpsat_grid_b2(k, k, exact_val - 1, 5.0) == "INFEASIBLE", f"CP-SAT UNSAT failed at k={k}")
        for sym, cut in ((False, False), (True, False), (True, True)):
            _, cl_s, _ = build_4cut_early_trigger_cnf(k, k, exact_val, enable_symmetry=sym, enable_4cut=cut)
            with Solver(name="cadical195", bootstrap_with=cl_s) as slv:
                require(bool(slv.solve()), f"SAT calibration failed at k={k}")
        require(verify_cpsat_grid_b2(k, k, exact_val, 5.0) in ("OPTIMAL", "FEASIBLE"), f"CP-SAT SAT failed at k={k}")
        calibration[f"P_{k}xP_{k}"] = {"exact_b2": exact_val, "unrestricted_eq_4cut_eq_cpsat": True}

    blg_p5_live = run_live_kissat_drat_lrat_check(5, 5, 7)
    p9_t11_live = run_live_kissat_drat_lrat_check(9, 9, 11) if live_t11 else None
    early_trigger_emp = verify_constructive_early_trigger_permutations(samples=80)

    p8_cnf = CERT_DIR_P8 / "b2_p8x8_t11_frontier107.cnf"
    p8_lrat = CERT_DIR_P8 / "b2_p8x8_t11_frontier107.lrat"
    require(p8_cnf.is_file() and p8_lrat.is_file(), f"Missing P_8xP_8 frontier107 certs in {CERT_DIR_P8}")
    p8_dual_lrat = dual_verify_lrat_pair(p8_cnf, p8_lrat)
    p8_witness_checks: List[Dict[str, Any]] = []
    for w8 in WITNESSES_P8X8_T12:
        s1_8 = simulate_b2_set_lyapunov_4cut(8, 8, w8)
        ok2_8, cnt2_8, tr2_8 = simulate_b2_grid2d(8, 8, w8)
        ok3_8, cnt3_8, tr3_8 = simulate_b2_bitboard(8, 8, w8)
        prev8 = simulate_b2_set_lyapunov_4cut(8, 8, w8[:-1])
        require(
            s1_8["ok"] and ok2_8 and ok3_8 and cnt2_8 == 64 and (not prev8["ok"])
            and s1_8["trace_counts"] == tr2_8 == tr3_8,
            "P_8xP_8 T=12 witness check failed",
        )
        p8_witness_checks.append({
            "burned": cnt2_8,
            "burned_at_T_minus_1": prev8["burned"],
            "slack": s1_8["total_semi_perim_slack"],
        })

    nv11, cls11, meta11 = build_4cut_early_trigger_cnf(9, 9, 11, enable_symmetry=True, enable_4cut=True)
    cnf11_txt = f"p cnf {nv11} {len(cls11)}\n" + "\n".join(" ".join(map(str, c)) + " 0" for c in cls11) + "\n"
    cnf11_sha = hashlib.sha256(cnf11_txt.encode("ascii")).hexdigest()
    p9_t11_dual = dual_verify_lrat_pair(
        CERT_DIR_P9 / "b2_p9x9_t11_4cut_d2.cnf.gz",
        CERT_DIR_P9 / "b2_p9x9_t11_4cut_d2.lrat.gz",
    )
    require(
        p9_t11_dual["cnf_uncompressed_sha256"] == cnf11_sha
        and p9_t11_dual["cnf_fnv1a64"] == meta11["clauses_fnv1a64"],
        "P_9xP_9 T=11 CNF SHA-256 or FNV-1a64 mismatch",
    )

    nv12, cls12, meta12 = build_4cut_early_trigger_cnf(9, 9, 12, enable_symmetry=True, enable_4cut=True)
    cnf12_txt = f"p cnf {nv12} {len(cls12)}\n" + "\n".join(" ".join(map(str, c)) + " 0" for c in cls12) + "\n"
    cnf12_sha = hashlib.sha256(cnf12_txt.encode("ascii")).hexdigest()
    p9_t12_dual = dual_verify_lrat_pair(
        CERT_DIR_P9 / "b2_p9x9_t12_4cut_d2.cnf.gz",
        CERT_DIR_P9 / "b2_p9x9_t12_4cut_d2.lrat.gz",
    )
    require(
        p9_t12_dual["cnf_uncompressed_sha256"] == cnf12_sha
        and p9_t12_dual["cnf_fnv1a64"] == meta12["clauses_fnv1a64"],
        "P_9xP_9 T=12 CNF SHA-256 or FNV-1a64 mismatch",
    )

    autos_9 = get_automorphisms(9, 9)
    p9_orbits: Set[Tuple[Coord, ...]] = set()
    p9_witnesses_out: List[Dict[str, Any]] = []
    for rec in WITNESSES_P9X9_T13:
        w9: List[Coord] = rec["seeds"]
        require(len(w9) == 13, "Expected T=13 witness")
        s1_9 = simulate_b2_set_lyapunov_4cut(9, 9, w9)
        ok2_9, cnt2_9, tr2_9 = simulate_b2_grid2d(9, 9, w9)
        ok3_9, cnt3_9, tr3_9 = simulate_b2_bitboard(9, 9, w9)
        prev9 = simulate_b2_set_lyapunov_4cut(9, 9, w9[:-1])
        require(
            s1_9["ok"] and ok2_9 and ok3_9 and cnt2_9 == 81 and (not prev9["ok"])
            and s1_9["trace_counts"] == tr2_9 == tr3_9,
            f"P_9xP_9 T=13 witness {rec['id']} failed 3-simulator parity",
        )
        flat = [r * 9 + c for (r, c) in w9]
        rep = min(tuple((p[v] // 9, p[v] % 9) for v in flat) for p in autos_9)
        require(rep not in p9_orbits, f"Duplicate D_4 orbit in {rec['id']}")
        p9_orbits.add(rep)
        p9_witnesses_out.append({
            "id": rec["id"],
            "kind": rec["kind"],
            "seeds": [list(x) for x in w9],
            "burned": cnt2_9,
            "burned_at_T_minus_1": prev9["burned"],
            "trace_counts": tr2_9,
            "trace_semi_perims": s1_9["trace_semi_perims"],
            "total_semi_perim_slack": s1_9["total_semi_perim_slack"],
        })

    exact_diag_n1_to_9: List[int] = []
    for k in range(1, 10):
        wk = EXACT_DIAGONAL_N1_TO_N9[k]
        sk = simulate_b2_set_lyapunov_4cut(k, k, wk)
        ok2_k, cnt2_k, tr2_k = simulate_b2_grid2d(k, k, wk)
        ok3_k, cnt3_k, tr3_k = simulate_b2_bitboard(k, k, wk)
        require(sk["ok"] and ok2_k and ok3_k and cnt2_k == k * k and sk["trace_counts"] == tr2_k == tr3_k, f"Diag {k}")
        exact_diag_n1_to_9.append(len(wk))
    require(exact_diag_n1_to_9 == [1, 3, 5, 6, 8, 9, 10, 12, 13], "Unexpected n=1..9 diagonal")

    p10_out: List[Dict[str, Any]] = []
    for rec10 in WITNESSES_P10X10_T14:
        w10 = rec10["seeds"]
        s10 = simulate_b2_set_lyapunov_4cut(10, 10, w10)
        ok2_10, cnt2_10, tr2_10 = simulate_b2_grid2d(10, 10, w10)
        ok3_10, cnt3_10, tr3_10 = simulate_b2_bitboard(10, 10, w10)
        require(s10["ok"] and ok2_10 and ok3_10 and cnt2_10 == 100 and s10["trace_counts"] == tr2_10 == tr3_10, "P_10")
        p10_out.append({"id": rec10["id"], "horizon": len(w10), "burned": cnt2_10, "slack": s10["total_semi_perim_slack"]})

    s11_t16 = simulate_b2_set_lyapunov_4cut(11, 11, WITNESS_P11X11_T16)
    ok2_11, cnt2_11, tr2_11 = simulate_b2_grid2d(11, 11, WITNESS_P11X11_T16)
    ok3_11, cnt3_11, tr3_11 = simulate_b2_bitboard(11, 11, WITNESS_P11X11_T16)
    require(s11_t16["ok"] and ok2_11 and ok3_11 and cnt2_11 == 121 and s11_t16["trace_counts"] == tr2_11 == tr3_11, "P_11 T16")

    s11_probe = simulate_b2_set_lyapunov_4cut(11, 11, PROBE_P11X11_T15_8E9180)
    _, cnt2_p11, tr2_p11 = simulate_b2_grid2d(11, 11, PROBE_P11X11_T15_8E9180)
    _, cnt3_p11, tr3_p11 = simulate_b2_bitboard(11, 11, PROBE_P11X11_T15_8E9180)
    require(
        cnt2_p11 == 119 and cnt3_p11 == 119 and s11_probe["burned"] == 119 and tr2_p11 == tr3_p11,
        f"Expected 119/121 on V15-TUR-20261208022650-8E9180 probe, got {cnt2_p11}",
    )

    a080036_n1_to_12 = [k + int(math.floor(math.sqrt(2 * (k - 1)) + 0.5)) for k in range(1, 13)]
    require(a080036_n1_to_12[:9] == exact_diag_n1_to_9 and a080036_n1_to_12[9] == 14, "A080036 mismatch")
    oeis_audit = {
        "snapshot": "OEIS 2026-01 (392,167 sequences, hub_oeis_ara)",
        "exact_proved_n1_to_9": exact_diag_n1_to_9,
        "n1_to_8_hub_hits": ["A002150", "A026430", "A080036", "A165290", "A242535", "A350738"],
        "eliminated_at_n9_by_exact_13": {
            "A002150": "has a(9)=14 != 13",
            "A026430": "has a(9)=14 != 13",
            "A165290": "has a(9)=14 != 13",
            "A350738": "signed expansion with negative terms (-1,-1,0,...), non-matching prefix",
        },
        "eliminated_at_n10_by_unconditional_upper_bound_le_14": {
            "A242535": "has a(10)=16, unconditionally refuted by 2 explicit T=14 witnesses proving b_2(P_10xP_10) <= 14 < 16",
        },
        "unique_surviving_oeis_sequence": "A080036",
        "a080036_1_indexed_formula": "a(n) = n + round(sqrt(2*(n-1)))",
        "a080036_terms_n1_to_12": a080036_n1_to_12,
    }

    test_path = REPO_ROOT / "tests" / "test_b2_p9x9_t12_unsat_exact13_verifier.py"
    report: Dict[str, Any] = {
        "schema_version": "alplab.konu4.b2_p9x9_t12_unsat_exact13.v1",
        "date_utc": "2026-12-08",
        "topic": "KONU-4-ONCU-ARGE-VITRIN",
        "directive": "Ozel Direktif (3): b_2(P_9 x P_9) = 13 Exact Lower & Upper Bound Closure (T=12 UNSAT Pure-RUP LRAT)",
        "parent_bulgu_id": "BLG-FD9E1D97",
        "external_references": [
            "https://arxiv.org/abs/2411.02050",
            "https://doi.org/10.61091/ars161-16",
            "https://oeis.org/A080036",
        ],
        "cost": "0.0000 USD",
        "small_grid_calibration_and_blg_fd9e1d97": {
            "n1_to_4_unrestricted_eq_4cut_eq_cpsat": calibration,
            "p5xp5_t7_live_kissat_plain_drat_lrat": blg_p5_live,
            "early_trigger_constructive_reordering_audit": early_trigger_emp,
        },
        "p8xp8_prior_closure_cross_audit": {
            "exact_b2": 12,
            "t11_frontier107_dual_lrat": p8_dual_lrat,
            "t12_witnesses_verified": p8_witness_checks,
        },
        "p9xp9_exact_closure": {
            "grid": "P_9xP_9",
            "vertices": 81,
            "exact_b2": 13,
            "t11_live_kissat_plain_drat_lrat": p9_t11_live,
            "t11_stored_dual_lrat": {"encoding_meta": meta11, "dual_lrat": p9_t11_dual},
            "t12_stored_dual_lrat": {"encoding_meta": meta12, "dual_lrat": p9_t12_dual},
            "optimal_T13_non_isomorphic_witnesses": p9_witnesses_out,
        },
        "higher_square_honest_bounds": {
            "P_10xP_10": {
                "proved_lower_bound": 13,
                "lower_bound_proof": "Grid clamping retraction homomorphism from b_2(P_9xP_9) = 13 (Lean 4 row_clamp_homomorphism)",
                "proved_upper_bound": 14,
                "t13_lrat_stored_on_disk": (CERT_DIR_P9 / "b2_p10x10_t13_4cut_d2.lrat.gz").is_file(),
                "t14_witnesses": p10_out,
            },
            "P_11xP_11_and_8E9180_audit": {
                "proved_lower_bound": 13,
                "proved_upper_bound": 16,
                "t16_full_witness_burned": cnt2_11,
                "probe_V15_TUR_20261208022650_8E9180_T15_burned": cnt2_p11,
                "probe_V15_TUR_20261208022650_8E9180_unburned_vertices": [list(c) for c in s11_probe["unburned_coords"]],
            },
        },
        "oeis_discrimination_audit": oeis_audit,
        "all_verified": True,
    }

    targets = [Path(__file__).resolve(), LEAN_PROOF_PATH]
    if test_path.is_file():
        targets.append(test_path)
    if write_json:
        RESULTS_JSON_PATH.parent.mkdir(parents=True, exist_ok=True)
        txt1 = json.dumps(report, indent=2) + "\n"
        require(chr(36) not in txt1, "ASCII-36 in JSON")
        RESULTS_JSON_PATH.write_text(txt1, encoding="utf-8")
        targets.append(RESULTS_JSON_PATH)

    report["file_hygiene_and_sha256"] = audit_hygiene(targets)
    report["elapsed_s"] = round(time.time() - t0, 3)
    if write_json:
        txt2 = json.dumps(report, indent=2) + "\n"
        require(chr(36) not in txt2, "ASCII-36 in final JSON")
        RESULTS_JSON_PATH.write_text(txt2, encoding="utf-8")
        report["file_hygiene_and_sha256"] = audit_hygiene(targets)
    return report


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Dual-language (C++17 + safe Rust) Pure-RUP LRAT & 3-simulator verifier for b_2(P_9xP_9) = 13"
    )
    parser.add_argument("--no-write-json", action="store_true", help="Do not write results JSON")
    args = parser.parse_args(argv)
    rep = run_all_verifications(write_json=not args.no_write_json)
    t12 = rep["p9xp9_exact_closure"]["t12_stored_dual_lrat"]["dual_lrat"]
    summary = {
        "all_verified": rep["all_verified"],
        "b2_P8xP8": rep["p8xp8_prior_closure_cross_audit"]["exact_b2"],
        "b2_P9xP9": rep["p9xp9_exact_closure"]["exact_b2"],
        "p9_t12_unsat": {
            "engines": t12["engines"],
            "vars": 23683,
            "clauses": 72263,
            "rat_steps": t12["rat_steps"],
            "add_steps": t12["add_steps"],
            "del_steps": t12["del_steps"],
            "total_hints": t12["total_hints"],
            "empty_clause_id": t12["empty_clause_id"],
            "cnf_fnv1a64": t12["cnf_fnv1a64"],
            "cnf_uncompressed_sha256": t12["cnf_uncompressed_sha256"],
            "lrat_uncompressed_sha256": t12["lrat_uncompressed_sha256"],
        },
        "p10_honest_band": [
            rep["higher_square_honest_bounds"]["P_10xP_10"]["proved_lower_bound"],
            rep["higher_square_honest_bounds"]["P_10xP_10"]["proved_upper_bound"],
        ],
        "p11_probe_8E9180_T15_burned": rep["higher_square_honest_bounds"]["P_11xP_11_and_8E9180_audit"]["probe_V15_TUR_20261208022650_8E9180_T15_burned"],
        "unique_oeis_match": rep["oeis_discrimination_audit"]["unique_surviving_oeis_sequence"],
        "elapsed_s": rep["elapsed_s"],
    }
    out = json.dumps(summary, indent=2)
    require(chr(36) not in out, "ASCII-36 in stdout")
    print(out)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
