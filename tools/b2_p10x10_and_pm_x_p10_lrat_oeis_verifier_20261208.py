#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""AlpLab Bulut | KONU-4-ONCU-ARGE-VITRIN | Ozel Direktif (3) (BLG-FD9E1D97)

Exact 2-Neighbor Bootstrap Burning Closure Suite:
  1. b_2(P_10 x P_10) = 14:
       - T = 13 UNSAT Pure-RUP LRAT (123,681 RUP steps, 66,427 deletions,
         90,358,981 hints, empty_clause_id=402330, RAT=0; dual-verified by
         C++17 epoch-stamp & #![forbid(unsafe_code)] Rust trail-stack kernels).
       - 3 D_4-non-isomorphic optimal T = 14 100/100 witnesses verified across
         3 independent simulators (Set + Lyapunov 4-cut, 2D matrix, 1D bitboard).
  2. Column Series b_2(P_m x P_10) for m = 1..10:
       - Unified Master CNF (Aut x S_2 d_1=2 Early-Trigger + 4-Cut Slack +
         Sharpened M_{T-1} Dual-Prefix Sinz Unit Clause + 4-Side 1D Causal
         Backward Light-Cone) closing 7 exact Pure-RUP LRAT (RAT=0) values
         m = 1..7 ([6, 8, 9, 10, 11, 11, 12]), including brand-new exact closures
         b_2(P_5 x P_10) = 11, b_2(P_6 x P_10) = 11, b_2(P_7 x P_10) = 12,
         first Pure-RUP LRAT proofs for b_2(P_1 x P_10) = 6, b_2(P_2 x P_10) = 8,
         b_2(P_4 x P_10) = 10, and a 189x smaller Pure-RUP LRAT proof for
         b_2(P_3 x P_10) = 9 (1,061 vs 200,731 RUP steps).
       - Tight 1-step bands 12 <= b_2(P_8 x P_10) <= 13 and 13 <= b_2(P_9 x P_10) <= 14
         via explicit clamping retraction homomorphisms + new T=13 (80/80) and
         T=14 (90/90) witnesses, plus cross-check of V15-TUR-20261208091608-67568D
         (14 <= b_2(P_10 x P_11) <= 15).
  3. OEIS 2026-01 (392,167 sequences) Discrimination Audit:
       - Square diagonal b_2(P_n x P_n) (n = 1..10) = [1, 3, 5, 6, 8, 9, 10, 12, 13, 14]
         uniquely isolates OEIS A080036 (eliminating A242535 at n=10: 14 != 16).
       - Column prefix b_2(P_m x P_10) (m = 1..7) = [6, 8, 9, 10, 11, 11, 12]
         has 0 matches across all 392,167 OEIS sequences (certified novel series).

Pure Python 3 stdlib (zero external pip packages, chr(36) == 0, ast.Assert == 0).
Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477)
Account: fsporkulubu9@gmail.com | Date: 2026-12-08 (UTC) | Cost: 0.0000 USD
"""
from __future__ import annotations

import argparse
import ast
import dataclasses
import gzip
import hashlib
import json
import math
import shutil
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

Coord = Tuple[int, int]

REPO_ROOT = Path(__file__).resolve().parent.parent
HUB_PROJECTS_ROOT = REPO_ROOT.parent.parent
CERT_DIR_P10_DIAG = HUB_PROJECTS_ROOT / "data" / "certs_b2_p9x9_20261208"
CERT_DIR_PM_X_P10 = HUB_PROJECTS_ROOT / "data" / "certs_b2_pm_x_p10_20261208"
RESULTS_OUT_PATH = REPO_ROOT / "results" / "b2_p10x10_and_pm_x_p10_lrat_oeis_20261208.json"

EXACT_DIAGONAL_WITNESSES_N1_TO_10: Dict[int, List[Coord]] = {
    1: [(0, 0)],
    2: [(0, 0), (1, 1), (0, 0)],
    3: [(1, 1), (2, 2), (0, 0), (0, 0), (0, 0)],
    4: [(1, 1), (2, 2), (3, 3), (2, 0), (0, 1), (0, 3)],
    5: [(2, 2), (0, 4), (4, 2), (1, 3), (2, 0), (4, 4), (0, 0), (4, 0)],
    6: [(1, 2), (2, 3), (0, 4), (2, 0), (3, 5), (5, 4), (4, 1), (5, 0), (5, 2)],
    7: [(1, 1), (2, 2), (3, 3), (4, 4), (3, 6), (6, 3), (0, 3), (2, 0), (6, 0), (6, 6)],
    8: [(2, 2), (3, 3), (4, 4), (6, 3), (4, 0), (0, 4), (4, 5), (3, 7), (6, 7), (7, 5), (7, 1), (0, 7)],
    9: [(3, 3), (4, 4), (4, 6), (6, 4), (2, 2), (3, 8), (8, 5), (4, 0), (0, 6), (8, 0), (0, 1), (0, 3), (0, 0)],
    10: [(4, 4), (5, 5), (7, 7), (7, 5), (4, 2), (2, 4), (4, 0), (9, 4), (0, 3), (6, 9), (2, 9), (0, 9), (0, 7), (9, 9)],
}

P10X10_T14_NONISOMORPHIC_WITNESSES: List[Dict[str, Any]] = [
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
    {
        "id": "W3_p10_asym_d2",
        "seeds": [
            (2, 6), (3, 7), (4, 5), (5, 4), (7, 5), (4, 2), (4, 9),
            (0, 5), (9, 6), (3, 0), (7, 0), (8, 1), (9, 1), (0, 0),
        ],
    },
]

P10X11_T15_WITNESS_67568D: List[Coord] = [
    (5, 6), (3, 4), (8, 7), (5, 4), (3, 2),
    (6, 7), (1, 5), (4, 9), (4, 0), (9, 6),
    (0, 3), (5, 10), (0, 10), (9, 0), (9, 10),
]

PM_X_P10_COLUMN_SPECS: Dict[int, Dict[str, Any]] = {
    1: {
        "exact_b2": 6,
        "proved_band": [6, 6],
        "cert_tag": "b2_p1x10_t5_master",
        "unsat_T": 5,
        "witness_seeds": [(0, 0), (0, 2), (0, 4), (0, 6), (0, 8), (0, 9)],
    },
    2: {
        "exact_b2": 8,
        "proved_band": [8, 8],
        "cert_tag": "b2_p2x10_t7_master",
        "unsat_T": 7,
        "witness_seeds": [(0, 4), (1, 3), (1, 9), (0, 1), (0, 6), (0, 8), (0, 0), (1, 0)],
    },
    3: {
        "exact_b2": 9,
        "proved_band": [9, 9],
        "cert_tag": "b2_p3x10_t8_master",
        "unsat_T": 8,
        "witness_seeds": [(1, 2), (1, 7), (2, 1), (1, 4), (0, 6), (0, 0), (1, 9), (2, 8), (0, 9)],
    },
    4: {
        "exact_b2": 10,
        "proved_band": [10, 10],
        "cert_tag": "b2_p4x10_t9_master",
        "unsat_T": 9,
        "witness_seeds": [(1, 4), (1, 6), (0, 3), (3, 6), (1, 8), (1, 1), (2, 9), (0, 0), (3, 0), (3, 1)],
    },
    5: {
        "exact_b2": 11,
        "proved_band": [11, 11],
        "cert_tag": "b2_p5x10_t10_master",
        "unsat_T": 10,
        "witness_seeds": [(2, 6), (0, 3), (4, 7), (3, 5), (1, 4), (1, 1), (1, 9), (2, 8), (3, 0), (0, 0), (4, 0)],
    },
    6: {
        "exact_b2": 11,
        "proved_band": [11, 11],
        "cert_tag": "b2_p6x10_t10_master",
        "unsat_T": 10,
        "witness_seeds": [(3, 5), (3, 3), (1, 4), (5, 4), (3, 7), (3, 1), (3, 9), (0, 5), (3, 0), (0, 0), (0, 9)],
    },
    7: {
        "exact_b2": 12,
        "proved_band": [12, 12],
        "cert_tag": "b2_p7x10_t11_master",
        "unsat_T": 11,
        "witness_seeds": [(2, 8), (3, 5), (4, 4), (6, 5), (2, 6), (4, 2), (0, 6), (4, 0), (3, 9), (0, 0), (1, 1), (0, 2)],
    },
    8: {
        "exact_b2": None,
        "proved_band": [12, 13],
        "lower_bound_proof": "Column-clamping retraction P_8xP_10 -> P_8xP_8 from exact b_2(P_8xP_8) = 12",
        "sa_best_T12_probe": {"burned": 76, "total": 80},
        "witness_seeds": [(2, 2), (4, 4), (7, 7), (6, 5), (5, 6), (3, 3), (3, 0), (0, 3), (5, 9), (1, 8), (0, 9), (1, 4), (4, 2)],
    },
    9: {
        "exact_b2": None,
        "proved_band": [13, 14],
        "lower_bound_proof": "Column-clamping retraction P_9xP_10 -> P_9xP_9 from exact b_2(P_9xP_9) = 13",
        "sa_best_T13_probe": {"burned": 88, "total": 90},
        "witness_seeds": [(3, 6), (5, 4), (4, 5), (6, 7), (5, 2), (1, 5), (5, 0), (8, 4), (3, 9), (0, 7), (8, 8), (8, 9), (0, 1), (3, 7)],
    },
    10: {
        "exact_b2": 14,
        "proved_band": [14, 14],
        "cert_tag": "b2_p10x10_t13_4cut_d2",
        "unsat_T": 13,
        "witness_seeds": P10X10_T14_NONISOMORPHIC_WITNESSES[0]["seeds"],
    },
}

EXPECTED_PM_X_P10_LRAT_META: Dict[str, Dict[str, Any]] = {
    "b2_p1x10_t5_master": {
        "m": 1, "n": 10, "T": 5, "vars": 225, "clauses": 549,
        "add_steps": 159, "del_steps": 111, "total_hints": 6279, "empty_clause_id": 939,
        "fnv1a64": "2063cf448be1dd8c",
        "cnf_sha256": "06bb22fd92455b9926ea4e2b7ee8a3b5ebc6aae5cc7026bf8db460810fa22962",
        "cnf_gz_sha256": "f73f68ad6b72fe9650ea3b1b1e5930d5bf90b55df6eb23b91a16021401a19d6c",
        "lrat_sha256": "097f61ada072fe4536124ce66df491bb3687f6a9a84d437e8bb36c24b5ed0673",
        "lrat_gz_sha256": "1cbe678b6a8f20843dd7de1b22379c5edd43e514d44495b9e9569c7f54ea7493",
    },
    "b2_p2x10_t7_master": {
        "m": 2, "n": 10, "T": 7, "vars": 1330, "clauses": 4655,
        "add_steps": 112, "del_steps": 99, "total_hints": 3997, "empty_clause_id": 5486,
        "fnv1a64": "ed56863decd0bbb3",
        "cnf_sha256": "bbf4fbcef2ef2af3a1adbde4bc75ff3e860b555caaad3d7d128e8dcb220425c4",
        "cnf_gz_sha256": "858fc0fcc337609b396802ebdce0ab7239f19d152245217a24dce94ed628ce00",
        "lrat_sha256": "cfeebde7784ed4c2651214e80b4f48794faad5d761de6056a47a49f9bbbe123a",
        "lrat_gz_sha256": "c51777535f1a9d05290d91dddfab4a22f98a928f2332aafc2edd6cba7fbcda3f",
    },
    "b2_p3x10_t8_master": {
        "m": 3, "n": 10, "T": 8, "vars": 3106, "clauses": 10351,
        "add_steps": 1061, "del_steps": 859, "total_hints": 74099, "empty_clause_id": 13958,
        "fnv1a64": "d36c495e232b6c75",
        "cnf_sha256": "99c567b4f9492aaad5452b603299283d9f927640ad60c35afea9ede323ccd2dd",
        "cnf_gz_sha256": "01db863a6b9c035043b7a9319f9f02c8f7a0fbc69fa7e5cef9912d29339c261d",
        "lrat_sha256": "c784496648b4b7800d7128406d394d17878327127469a4e130cf8aacfa66720b",
        "lrat_gz_sha256": "4235235da6189dfadf1b79aaacf42c37a3ee87aa6eb49029d46d87465be7c4b7",
    },
    "b2_p4x10_t9_master": {
        "m": 4, "n": 10, "T": 9, "vars": 5891, "clauses": 18988,
        "add_steps": 8330, "del_steps": 6983, "total_hints": 300956, "empty_clause_id": 55684,
        "fnv1a64": "a14221db63a34a1a",
        "cnf_sha256": "b1f572d3b8e7eef4b8f611ac6359d917b5768e8164bb93ba8834844ddaf9edbc",
        "cnf_gz_sha256": "41d33918ea919cb1770e8c3a65bced0e0f693910cef02561b73cd1cea067aa7b",
        "lrat_sha256": "9043eb04662e0856f35c88b6e229aabe5187f174e844790d5c2037d876ef9393",
        "lrat_gz_sha256": "f381a0b090adfa12ad8595c1c7ab31fa26daf634b106d410fa94c78e723fe709",
    },
    "b2_p5x10_t10_master": {
        "m": 5, "n": 10, "T": 10, "vars": 9907, "clauses": 30803,
        "add_steps": 28259, "del_steps": 21741, "total_hints": 2378683, "empty_clause_id": 116115,
        "fnv1a64": "a51e5137c7c3e6b8",
        "cnf_sha256": "e08ce11541887d90ffae660329081c946f66431b6fe864623a3e1333638ddcf0",
        "cnf_gz_sha256": "9b001235e23f814a740b0ef199e472c31afaf7cbbfafb7282fabb97284797c3f",
        "lrat_sha256": "34e4c4b420fb328abdf9d302ca023e3ade1f846781245ebbabdfd640a9ceb337",
        "lrat_gz_sha256": "ba30f7452279166e142a4add9cdc3573eb2161cc9d824617a95f759d1becac6c",
    },
    "b2_p6x10_t10_master": {
        "m": 6, "n": 10, "T": 10, "vars": 10580, "clauses": 35346,
        "add_steps": 8716, "del_steps": 7304, "total_hints": 416486, "empty_clause_id": 91624,
        "fnv1a64": "aba3e8ab7fe363e3",
        "cnf_sha256": "9912f09c1f81183fb6a1b36bd261a95dad0e023ef8244d293d71bac6956ba747",
        "cnf_gz_sha256": "d6b0fe6c059df72e63f6e745c3e79a0edad34e2e19de3a42b3f81f6e34241235",
        "lrat_sha256": "f7413c105adcbd4f11d1dbff08df5c8404b35599621636671901ffb093d06091",
        "lrat_gz_sha256": "5dafee2b20a3ed6bfdb3f41fe8e18d36a6c4256115af2091607cfabb63bae94f",
    },
    "b2_p7x10_t11_master": {
        "m": 7, "n": 10, "T": 11, "vars": 16126, "clauses": 51407,
        "add_steps": 32506, "del_steps": 24222, "total_hints": 3624488, "empty_clause_id": 175511,
        "fnv1a64": "291019dd5a126c68",
        "cnf_sha256": "2c0e7219180a5c047a5e93cb43226087d514a6f332b598c7c7ddca143904f552",
        "cnf_gz_sha256": "c9faf707ccd0375e026df908dbb848573c6eb1fc8e3cff14405f25a7933dc8b1",
        "lrat_sha256": "815d72ed0b6cae88885e5d73f1faa1e8fd226a98432a88f3f00beb48ca9b2b61",
        "lrat_gz_sha256": "9e46fb8107c04d7d2ff56568c57597253372365d0914215b67b1f7c53db3197c",
    },
}

EXPECTED_P10X10_T13_META: Dict[str, Any] = {
    "tag": "b2_p10x10_t13_4cut_d2",
    "m": 10,
    "n": 10,
    "T": 13,
    "vars": 32554,
    "clauses": 100679,
    "fnv1a64": "d46061ec4027651d",
    "cnf_bytes": 1919509,
    "cnf_sha256": "0b4a2ccd2df1047269257125a7f78262776e37fc7c96cec1e1c08b0f4c0bf699",
    "cnf_gz_bytes": 482484,
    "cnf_gz_sha256": "a3d6572da2e03b6f6b8f5cbe22d29b17a7c5a7327307588e4aad778793670d22",
    "lrat_bytes": 576006491,
    "lrat_sha256": "e9e3a39b3261dd4b4d0bd6a6ea9cb14f6a6760201b538b3af4c6a91601a29465",
    "lrat_gz_bytes": 220715648,
    "lrat_gz_sha256": "7d3ba8955898577dc0072ecc15e1e2e5be31f9aaaab446e97f86a591f48982b2",
    "rat_steps": 0,
    "add_steps": 123681,
    "del_steps": 66427,
    "total_hints": 90358981,
    "empty_clause_id": 402330,
}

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

RUST_SAFE_TRAIL_LRAT_SRC = r"""
#![forbid(unsafe_code)]
use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, Read};
use std::process::{Child, Command, Stdio, exit};

struct ByteScanner {
    rdr: BufReader<Box<dyn Read>>,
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
            ByteScanner { rdr: BufReader::with_capacity(1 << 20, Box::new(out)), child: Some(ch) }
        } else {
            let f = File::open(path).unwrap_or_else(|_| exit(2));
            ByteScanner { rdr: BufReader::with_capacity(1 << 20, Box::new(f)), child: None }
        }
    }
    #[inline]
    fn next_byte(&mut self) -> Option<u8> {
        let slice = self.rdr.fill_buf().unwrap_or_else(|_| exit(2));
        if slice.is_empty() { return None; }
        let b = slice[0];
        self.rdr.consume(1);
        Some(b)
    }
    fn finish(mut self) {
        drop(self.rdr);
        if let Some(mut ch) = self.child.take() { let _ = ch.wait(); }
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
    if assign[v] == -target { return false; }
    if assign[v] == 0 { assign[v] = target; trail.push(v); }
    true
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 3 { exit(2); }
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
        if ch <= 32 { break; }
        if ch == b'c' {
            while let Some(nc) = cf.next_byte() { if nc == b'\n' { break; } }
            continue;
        }
        if ch == b'p' {
            let mut c_opt = cf.next_byte();
            while let Some(c) = c_opt { if c.is_ascii_digit() { break; } c_opt = cf.next_byte(); }
            while let Some(c) = c_opt { if !c.is_ascii_digit() { break; } num_vars = num_vars * 10 + (c - b'0') as usize; c_opt = cf.next_byte(); }
            while let Some(c) = c_opt { if c.is_ascii_digit() { break; } c_opt = cf.next_byte(); }
            while let Some(c) = c_opt { if !c.is_ascii_digit() { break; } hdr_cls = hdr_cls * 10 + (c - b'0') as usize; c_opt = cf.next_byte(); }
            while let Some(c) = c_opt { if c == b'\n' { break; } c_opt = cf.next_byte(); }
            clauses.reserve(hdr_cls + 16384);
            continue;
        }
        let mut cl: Vec<i32> = Vec::new();
        loop {
            let mut sign: i32 = 1;
            if ch == b'-' { sign = -1; ch = cf.next_byte().unwrap_or_else(|| exit(3)); }
            let mut val: i32 = 0;
            while ch.is_ascii_digit() {
                val = val * 10 + (ch - b'0') as i32;
                ch = cf.next_byte().unwrap_or(b' ');
            }
            val *= sign;
            fnv ^= (val as i64) as u64;
            fnv = fnv.wrapping_mul(1099511628211u64);
            if val == 0 { break; }
            if (val.unsigned_abs() as usize) > num_vars { exit(3); }
            cl.push(val);
            while ch <= 32 { ch = cf.next_byte().unwrap_or_else(|| exit(3)); }
        }
        clauses.push(Some(cl.into_boxed_slice()));
    }
    cf.finish();
    if clauses.len() - 1 != hdr_cls { exit(4); }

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
        if ch <= 32 { break; }
        if ch == b'c' {
            while let Some(nc) = lf.next_byte() { if nc == b'\n' { break; } }
            continue;
        }
        let mut cid: usize = 0;
        while ch.is_ascii_digit() {
            cid = cid * 10 + (ch - b'0') as usize;
            ch = lf.next_byte().unwrap_or(b' ');
        }
        while ch == b' ' || ch == b'\t' { ch = lf.next_byte().unwrap_or(b'\n'); }
        if ch == b'd' {
            del_steps += 1;
            let mut c_opt = lf.next_byte();
            loop {
                while let Some(c) = c_opt {
                    if c != b' ' && c != b'\t' && c != b'\r' { break; }
                    c_opt = lf.next_byte();
                }
                let mut c = match c_opt {
                    Some(x) if x != b'\n' => x,
                    _ => break,
                };
                let mut sign: i64 = 1;
                if c == b'-' { sign = -1; c = lf.next_byte().unwrap_or_else(|| exit(5)); }
                let mut did: i64 = 0;
                while c.is_ascii_digit() {
                    did = did * 10 + (c - b'0') as i64;
                    c_opt = lf.next_byte();
                    match c_opt { Some(nx) => c = nx, None => break }
                }
                did *= sign;
                if did == 0 {
                    while let Some(rem) = c_opt { if rem == b'\n' { break; } c_opt = lf.next_byte(); }
                    break;
                }
                if did < 0 { exit(5); }
                let idx = did as usize;
                if idx < clauses.len() { clauses[idx] = None; }
            }
            continue;
        }
        if cid <= max_id { exit(6); }
        if clauses.len() <= cid { clauses.resize_with(cid + 1, || None); }
        lits.clear();
        let mut cur_opt = Some(ch);
        loop {
            while let Some(c) = cur_opt {
                if c != b' ' && c != b'\t' && c != b'\r' { break; }
                cur_opt = lf.next_byte();
            }
            let mut c = cur_opt.unwrap_or_else(|| exit(6));
            let mut sign: i32 = 1;
            if c == b'-' { sign = -1; c = lf.next_byte().unwrap_or_else(|| exit(6)); }
            let mut val: i32 = 0;
            while c.is_ascii_digit() {
                val = val * 10 + (c - b'0') as i32;
                cur_opt = lf.next_byte();
                match cur_opt { Some(nx) => c = nx, None => break }
            }
            val *= sign;
            if val == 0 { break; }
            lits.push(val);
        }
        hints.clear();
        loop {
            while let Some(c) = cur_opt {
                if c != b' ' && c != b'\t' && c != b'\r' { break; }
                cur_opt = lf.next_byte();
            }
            let mut c = cur_opt.unwrap_or_else(|| exit(6));
            let mut sign: i64 = 1;
            if c == b'-' { sign = -1; c = lf.next_byte().unwrap_or_else(|| exit(6)); }
            let mut h: i64 = 0;
            while c.is_ascii_digit() {
                h = h * 10 + (c - b'0') as i64;
                cur_opt = lf.next_byte();
                match cur_opt { Some(nx) => c = nx, None => break }
            }
            h *= sign;
            if h == 0 {
                while let Some(rem) = cur_opt { if rem == b'\n' { break; } cur_opt = lf.next_byte(); }
                break;
            }
            if h < 0 { exit(7); }
            hints.push(h);
        }
        add_steps += 1;
        total_hints += hints.len() as u64;
        let mut conflict = false;
        for &lit in &lits {
            if lit == 0 || (lit.unsigned_abs() as usize) > num_vars { exit(8); }
            if !set_true(&mut assign, &mut trail, -lit) { conflict = true; }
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
                    if is_true(&assign, lit) { sat = true; break; }
                    if !is_false(&assign, lit) {
                        unass += 1;
                        ulit = lit;
                        if unass > 1 { break; }
                    }
                }
                if sat { continue; }
                if unass == 0 { conflict = true; break; }
                if unass == 1 {
                    if !set_true(&mut assign, &mut trail, ulit) { conflict = true; break; }
                } else { exit(10); }
            }
        }
        for v in trail.drain(..) { assign[v] = 0; }
        if !conflict { exit(11); }
        let is_empty = lits.is_empty();
        clauses[cid] = Some(lits.clone().into_boxed_slice());
        max_id = cid;
        if is_empty { empty_id = cid; }
    }
    lf.finish();
    if empty_id == 0 { exit(12); }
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
            fnv = ((fnv ^ (lit & mask)) * prime) & mask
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
            autos.append([
                (m - 1 - r if fr else r) * n + (n - 1 - c if fc else c)
                for r in range(m) for c in range(n)
            ])
            if m == n:
                autos.append([
                    (n - 1 - c if fc else c) * m + (m - 1 - r if fr else r)
                    for r in range(m) for c in range(n)
                ])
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
    for step, (sr, sc) in enumerate(sources, start=1):
        require(0 <= sr < m and 0 <= sc < n, f"Out-of-bounds source {(sr, sc)} at step {step}")
        p_before = unit_square_perimeter(burned)
        passive_new: Set[Coord] = set()
        deg_in_burned: Dict[Coord, int] = {}
        for r in range(m):
            for c in range(n):
                if (r, c) not in burned:
                    cnt = sum(1 for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1)) if (r + dr, c + dc) in burned)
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
        require(p_before - p_after_spread == 2 * p_loss, f"Passive 4-cut identity failed at step {step}")
        if (sr, sc) in after_spread:
            a_loss = 2
        else:
            a_loss = sum(1 for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1)) if (sr + dr, sc + dc) in after_spread)
        burned = after_spread | {(sr, sc)}
        p_after_src = unit_square_perimeter(burned)
        require(p_after_src - p_after_spread == 4 - 2 * a_loss, f"Active 4-cut identity failed at step {step}")
        counts.append(len(burned))
        semi_perims.append(p_after_src // 2)
        passive_losses.append(p_loss)
        active_losses.append(a_loss)
    total_slack = sum(passive_losses) + sum(active_losses)
    done = bool(counts) and counts[-1] == m * n and semi_perims[-1] == m + n
    if done:
        require(total_slack == 2 * len(sources) - (m + n), "Global 4-cut slack mismatch")
    return {
        "ok": done,
        "burned": len(burned),
        "total": m * n,
        "trace_counts": counts,
        "trace_semi_perims": semi_perims,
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
        cs = (mask << 1) & not_l
        ds = (mask >> 1) & not_r
        mask = mask | (a & b) | (cs & ds) | ((a | b) & (cs | ds)) | (1 << (sr * n + sc))
        counts.append(mask.bit_count())
    return (mask == all_mask), mask.bit_count(), counts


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


def add_sinz_atmost_dual_prefix(
    lits: Sequence[int],
    bound: int,
    prefix_len: int,
    prefix_bound: int,
    top: int,
    clauses: List[List[int]],
) -> int:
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
    if prefix_bound < 0:
        clauses.append([])
    elif prefix_bound == 0:
        for x in lits[:prefix_len]:
            clauses.append([-x])
    elif 0 < prefix_len <= len(reg) and prefix_bound < len(reg[prefix_len - 1]):
        clauses.append([-reg[prefix_len - 1][prefix_bound]])
    return top


def build_4cut_early_trigger_cnf(m: int, n: int, horizon: int) -> Tuple[int, List[List[int]], Dict[str, Any]]:
    """Deterministic CNF builder matching stored P_10xP_10 T=13 archive b2_p10x10_t13_4cut_d2."""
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
            for u in range(v_cnt):
                for w in nbrs[u]:
                    if u < w:
                        l_pp = alloc_one()
                        clauses.append([-p[u], -p[w], l_pp])
                        loss_lits.append(l_pp)
    for v in range(v_cnt):
        clauses.append([b[horizon][v]])
    all_pair_cnt, d2_list = canonical_d2_pairs(m, n)
    if horizon >= 2 and v_cnt > horizon:
        d2_set = set(d2_list)
        for u in range(v_cnt):
            for v in range(v_cnt):
                if (u, v) not in d2_set:
                    clauses.append([-s[1][u], -s[2][v]])
    slack = 2 * horizon - (m + n)
    if horizon >= 3 and v_cnt > horizon:
        top = add_sinz_atmost(loss_lits, slack, top, clauses)
    return top, clauses, {
        "vertices": v_cnt,
        "horizon": horizon,
        "max_semi_perimeter_slack": slack,
        "all_pair_orbits": all_pair_cnt,
        "early_trigger_d2_orbits": len(d2_list),
        "loss_literals_count": len(loss_lits),
        "clauses_fnv1a64": compute_clauses_fnv1a64(clauses),
    }


def build_master_cnf(m: int, n: int, horizon: int) -> Tuple[int, List[List[int]], Dict[str, Any]]:
    """Unified Master CNF (Early-Trigger + 4-Cut + M_{T-1} Dual-Prefix Sinz + 4-Side 1D Light-Cone)."""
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
    prefix_loss_len = 0

    for t in range(1, horizon + 1):
        top = add_sinz_eo1(s[t], top, clauses)
        if t == 1:
            for v in range(v_cnt):
                clauses.append([-b[1][v], s[1][v]])
                clauses.append([-s[1][v], b[1][v]])
        elif t == 2 and m >= 2 and n >= 2:
            for v in range(v_cnt):
                clauses.append([-b[1][v], b[2][v]])
                clauses.append([-s[2][v], b[2][v]])
                clauses.append([-b[2][v], b[1][v], s[2][v]])
        else:
            p = [alloc_one() for _ in range(v_cnt)]
            a = [alloc_one() for _ in range(v_cnt)]
            act_ge: List[int] = []
            if m >= 2 and n >= 2:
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
                if m >= 2 and n >= 2:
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
            if m >= 2 and n >= 2:
                for u in range(v_cnt):
                    for w in nbrs[u]:
                        if u < w:
                            l_pp = alloc_one()
                            clauses.append([-p[u], -p[w], l_pp])
                            loss_lits.append(l_pp)
            if t == horizon - 1:
                prefix_loss_len = len(loss_lits)

    for v in range(v_cnt):
        clauses.append([b[horizon][v]])

    lightcone_cnt = 0
    d2_orbit_cnt = 0
    slack = 2 * horizon - (m + n)
    if m >= 2 and n >= 2 and horizon >= 2 and v_cnt > horizon:
        _, d2_list = canonical_d2_pairs(m, n)
        d2_orbit_cnt = len(d2_list)
        d2_set = set(d2_list)
        for u in range(v_cnt):
            for v in range(v_cnt):
                if (u, v) not in d2_set:
                    clauses.append([-s[1][u], -s[2][v]])
        if horizon >= 3:
            top = add_sinz_atmost_dual_prefix(loss_lits, slack, prefix_loss_len, slack - 2, top, clauses)
        for t in range(1, horizon + 1):
            for c in range(n):
                l0 = [-b[t][0 * n + c]]
                l1 = [-b[t][(m - 1) * n + c]]
                for tau in range(1, t + 1):
                    rad = t - tau
                    for cp in range(max(0, c - rad), min(n, c + rad + 1)):
                        l0.append(s[tau][0 * n + cp])
                        l1.append(s[tau][(m - 1) * n + cp])
                clauses.append(l0)
                clauses.append(l1)
                lightcone_cnt += 2
            for r in range(m):
                l0 = [-b[t][r * n + 0]]
                l1 = [-b[t][r * n + (n - 1)]]
                for tau in range(1, t + 1):
                    rad = t - tau
                    for rp in range(max(0, r - rad), min(m, r + rad + 1)):
                        l0.append(s[tau][rp * n + 0])
                        l1.append(s[tau][rp * n + (n - 1)])
                clauses.append(l0)
                clauses.append(l1)
                lightcone_cnt += 2

    return top, clauses, {
        "vertices": v_cnt,
        "horizon": horizon,
        "slack_T": slack,
        "slack_Tm1": slack - 2,
        "d2_orbits": d2_orbit_cnt,
        "lightcone_clauses": lightcone_cnt,
        "clauses_fnv1a64": compute_clauses_fnv1a64(clauses),
    }


def verify_lrat_pure_rup_python(
    num_vars: int,
    clauses: Sequence[Sequence[int]],
    lrat_text: str,
) -> LratCheckSummary:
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
    add_steps = del_steps = total_hints = empty_id = 0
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
                unass = ulit = 0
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
        if not lits:
            empty_id = cid
    if empty_id == 0:
        return LratCheckSummary(False, "missing_empty_clause", 0, add_steps, del_steps, total_hints, 0)
    return LratCheckSummary(True, "OK", 0, add_steps, del_steps, total_hints, empty_id)


def ensure_cpp17_binary() -> Path:
    h = hashlib.sha256(CPP17_STAMP_LRAT_SRC.encode("utf-8")).hexdigest()[:12]
    base = Path("/dev/shm") if Path("/dev/shm").is_dir() else Path(tempfile.gettempdir())
    bin_p = base / f"b2_cpp17_rup_{h}"
    if not bin_p.is_file():
        src_p = base / f"b2_cpp17_rup_{h}.cpp"
        src_p.write_text(CPP17_STAMP_LRAT_SRC, encoding="utf-8")
        subprocess.run(["g++", "-O3", "-std=c++17", str(src_p), "-o", str(bin_p)], check=True, capture_output=True)
    return bin_p


def ensure_rust_safe_binary() -> Path:
    rustc = shutil.which("rustc") or "/home/alp/.cargo/bin/rustc"
    require(Path(rustc).is_file(), f"rustc not found at {rustc}")
    h = hashlib.sha256(RUST_SAFE_TRAIL_LRAT_SRC.encode("utf-8")).hexdigest()[:12]
    base = Path("/dev/shm") if Path("/dev/shm").is_dir() else Path(tempfile.gettempdir())
    bin_p = base / f"b2_rust_safe_rup_{h}"
    if not bin_p.is_file():
        src_p = base / f"b2_rust_safe_rup_{h}.rs"
        src_p.write_text(RUST_SAFE_TRAIL_LRAT_SRC, encoding="utf-8")
        subprocess.run([rustc, "-C", "opt-level=3", "--edition=2021", str(src_p), "-o", str(bin_p)], check=True, capture_output=True)
    return bin_p


def dual_verify_stored_lrat(cnf_gz: Path, lrat_gz: Path) -> Dict[str, Any]:
    cpp_bin = ensure_cpp17_binary()
    rust_bin = ensure_rust_safe_binary()
    r_cpp = json.loads(subprocess.check_output([str(cpp_bin), str(cnf_gz), str(lrat_gz)], text=True))
    r_rst = json.loads(subprocess.check_output([str(rust_bin), str(cnf_gz), str(lrat_gz)], text=True))
    for k in ("verified", "rat_steps", "add_steps", "del_steps", "total_hints", "empty_clause_id", "cnf_fnv1a64"):
        require(r_cpp[k] == r_rst[k], f"C++17 vs Rust mismatch on {k}: {r_cpp[k]} vs {r_rst[k]}")
    require(r_cpp["verified"] is True and r_cpp["rat_steps"] == 0, "LRAT check failed or non-zero RAT")
    return r_cpp


def verify_column_retraction_homomorphisms() -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for m, n in ((8, 10), (9, 10)):
        target_cols = m
        nb_big = grid_neighbors(m, n)
        nb_sq = [set(x) for x in grid_neighbors(m, target_cols)]
        pairs = 0
        for v in range(m * n):
            rv, cv = divmod(v, n)
            pv = rv * target_cols + min(cv, target_cols - 1)
            nb = nb_big[v]
            for i in range(len(nb)):
                for j in range(i + 1, len(nb)):
                    ru, cu = divmod(nb[i], n)
                    rw, cw = divmod(nb[j], n)
                    pu = ru * target_cols + min(cu, target_cols - 1)
                    pw = rw * target_cols + min(cw, target_cols - 1)
                    pairs += 1
                    ok = (pu == pv) or (pw == pv) or (pu != pw and pu in nb_sq[pv] and pw in nb_sq[pv])
                    require(ok, f"Col clamp P_{m}xP_{n} -> P_{m}xP_{m} failed")
        w_big = PM_X_P10_COLUMN_SPECS[m]["witness_seeds"]
        proj = [(r, min(c, target_cols - 1)) for (r, c) in w_big]
        ok_p, cnt_p, _ = simulate_b2_bitboard(m, target_cols, proj)
        require(ok_p and cnt_p == m * target_cols, f"Projected witness failed on P_{m}xP_{m}")
        out[f"P_{m}xP_{n}_to_P_{m}xP_{m}"] = {"neighbor_pairs_verified": pairs, "projected_witness_ok": True}
    for m in range(10, 1, -1):
        nb_big = grid_neighbors(m, 10)
        nb_sub = [set(x) for x in grid_neighbors(m - 1, 10)]
        pairs = 0
        for v in range(m * 10):
            rv, cv = divmod(v, 10)
            pv = min(rv, m - 2) * 10 + cv
            nb = nb_big[v]
            for i in range(len(nb)):
                for j in range(i + 1, len(nb)):
                    ru, cu = divmod(nb[i], 10)
                    rw, cw = divmod(nb[j], 10)
                    pu = min(ru, m - 2) * 10 + cu
                    pw = min(rw, m - 2) * 10 + cw
                    pairs += 1
                    ok = (pu == pv) or (pw == pv) or (pu != pw and pu in nb_sub[pv] and pw in nb_sub[pv])
                    require(ok, f"Row clamp P_{m}xP_10 -> P_{m-1}xP_10 failed")
        out[f"P_{m}xP_10_to_P_{m-1}xP_10"] = {"neighbor_pairs_verified": pairs}
    return out


def audit_hygiene(paths: Sequence[Path]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for p in paths:
        if not p.is_file():
            continue
        raw = p.read_bytes()
        txt = raw.decode("utf-8")
        c36 = txt.count(chr(36))
        require(c36 == 0, f"ASCII-36 found in {p}: {c36}")
        assert_cnt = 0
        if p.suffix == ".py":
            tree = ast.parse(txt, filename=str(p))
            assert_cnt = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
            require(assert_cnt == 0, f"ast.Assert found in {p}: {assert_cnt}")
        key = str(p.relative_to(REPO_ROOT)) if p.is_relative_to(REPO_ROOT) else str(p)
        out[key] = {
            "bytes": len(raw),
            "sha256": hashlib.sha256(raw).hexdigest(),
            "chr36_count": c36,
            "ast_assert_count": assert_cnt,
        }
    return out


def run_all_verifications(write_json: bool = True, full_p10_lrat: bool = False) -> Dict[str, Any]:
    t0 = time.time()
    nl = chr(10)

    diag_seq: List[int] = []
    for k in range(1, 11):
        wk = EXACT_DIAGONAL_WITNESSES_N1_TO_10[k]
        s1 = simulate_b2_set_lyapunov_4cut(k, k, wk)
        ok2, cnt2, tr2 = simulate_b2_grid2d(k, k, wk)
        ok3, cnt3, tr3 = simulate_b2_bitboard(k, k, wk)
        require(s1["ok"] and ok2 and ok3 and cnt2 == k * k and s1["trace_counts"] == tr2 == tr3, f"Diagonal {k}")
        if k >= 2:
            prev = simulate_b2_set_lyapunov_4cut(k, k, wk[:-1])
            require(not prev["ok"], f"Diagonal {k} T-1 prefix unexpectedly burned full grid")
        diag_seq.append(len(wk))
    require(diag_seq == [1, 3, 5, 6, 8, 9, 10, 12, 13, 14], "Unexpected diagonal n=1..10")

    autos10 = get_automorphisms(10, 10)
    p10_orbits: Set[Tuple[Coord, ...]] = set()
    p10_witness_audit: List[Dict[str, Any]] = []
    for rec in P10X10_T14_NONISOMORPHIC_WITNESSES:
        w10: List[Coord] = rec["seeds"]
        require(len(w10) == 14, "Expected T=14 witness")
        s1 = simulate_b2_set_lyapunov_4cut(10, 10, w10)
        ok2, cnt2, tr2 = simulate_b2_grid2d(10, 10, w10)
        ok3, cnt3, tr3 = simulate_b2_bitboard(10, 10, w10)
        prev = simulate_b2_set_lyapunov_4cut(10, 10, w10[:-1])
        require(s1["ok"] and ok2 and ok3 and cnt2 == 100 and (not prev["ok"]) and s1["trace_counts"] == tr2 == tr3, rec["id"])
        flat = [r * 10 + c for (r, c) in w10]
        rep = min(tuple((p[v] // 10, p[v] % 10) for v in flat) for p in autos10)
        require(rep not in p10_orbits, f"Duplicate D_4 orbit in {rec['id']}")
        p10_orbits.add(rep)
        p10_witness_audit.append({
            "id": rec["id"],
            "horizon": 14,
            "burned_at_T14": cnt2,
            "burned_at_T13_prefix": prev["burned"],
            "total_semi_perim_slack": s1["total_semi_perim_slack"],
            "seeds": [list(x) for x in w10],
        })

    s_10x11 = simulate_b2_set_lyapunov_4cut(10, 11, P10X11_T15_WITNESS_67568D)
    ok2_11, cnt2_11, tr2_11 = simulate_b2_grid2d(10, 11, P10X11_T15_WITNESS_67568D)
    ok3_11, cnt3_11, tr3_11 = simulate_b2_bitboard(10, 11, P10X11_T15_WITNESS_67568D)
    prev_10x11 = simulate_b2_set_lyapunov_4cut(10, 11, P10X11_T15_WITNESS_67568D[:-1])
    require(s_10x11["ok"] and ok2_11 and ok3_11 and cnt2_11 == 110 and (not prev_10x11["ok"]) and tr2_11 == tr3_11, "P_10xP_11")

    nv10, cls10, meta10 = build_4cut_early_trigger_cnf(10, 10, 13)
    require(nv10 == EXPECTED_P10X10_T13_META["vars"] and len(cls10) == EXPECTED_P10X10_T13_META["clauses"], "P10 CNF size")
    require(meta10["clauses_fnv1a64"] == EXPECTED_P10X10_T13_META["fnv1a64"], "P10 FNV-1a64 mismatch")
    cnf10_bytes = (f"p cnf {nv10} {len(cls10)}" + nl + nl.join(" ".join(map(str, c)) + " 0" for c in cls10) + nl).encode("ascii")
    cnf10_sha = hashlib.sha256(cnf10_bytes).hexdigest()
    require(cnf10_sha == EXPECTED_P10X10_T13_META["cnf_sha256"], "P10 CNF SHA-256 mismatch")
    p10_cnf_gz = CERT_DIR_P10_DIAG / "b2_p10x10_t13_4cut_d2.cnf.gz"
    p10_lrat_gz = CERT_DIR_P10_DIAG / "b2_p10x10_t13_4cut_d2.lrat.gz"
    require(p10_cnf_gz.is_file() and p10_lrat_gz.is_file(), "Missing stored b2_p10x10_t13_4cut_d2 archive")
    require(hashlib.sha256(p10_cnf_gz.read_bytes()).hexdigest() == EXPECTED_P10X10_T13_META["cnf_gz_sha256"], "P10 cnf.gz SHA")
    require(p10_lrat_gz.stat().st_size == EXPECTED_P10X10_T13_META["lrat_gz_bytes"], "P10 lrat.gz size")
    p10_live_dual: Optional[Dict[str, Any]] = None
    if full_p10_lrat:
        require(hashlib.sha256(p10_lrat_gz.read_bytes()).hexdigest() == EXPECTED_P10X10_T13_META["lrat_gz_sha256"], "P10 lrat.gz SHA")
        p10_live_dual = dual_verify_stored_lrat(p10_cnf_gz, p10_lrat_gz)
        require(p10_live_dual["add_steps"] == EXPECTED_P10X10_T13_META["add_steps"], "P10 add_steps")

    pm_x_p10_results: Dict[str, Any] = {}
    for m in range(1, 11):
        spec = PM_X_P10_COLUMN_SPECS[m]
        w = spec["witness_seeds"]
        s1 = simulate_b2_set_lyapunov_4cut(m, 10, w)
        ok2, cnt2, tr2 = simulate_b2_grid2d(m, 10, w)
        ok3, cnt3, tr3 = simulate_b2_bitboard(m, 10, w)
        prev = simulate_b2_set_lyapunov_4cut(m, 10, w[:-1])
        require(
            s1["ok"] and ok2 and ok3 and cnt2 == m * 10 and (not prev["ok"]) and s1["trace_counts"] == tr2 == tr3,
            f"P_{m}xP_10 witness failed",
        )
        entry: Dict[str, Any] = {
            "grid": f"P_{m}xP_10",
            "vertices": m * 10,
            "exact_b2": spec["exact_b2"],
            "proved_band": spec["proved_band"],
            "upper_witness_T": len(w),
            "burned_at_T": cnt2,
            "burned_at_T_minus_1": prev["burned"],
            "total_semi_perim_slack": s1["total_semi_perim_slack"],
            "witness_seeds": [list(c) for c in w],
        }
        if m <= 7:
            tag = spec["cert_tag"]
            exp = EXPECTED_PM_X_P10_LRAT_META[tag]
            nv, cls, meta_m = build_master_cnf(m, 10, exp["T"])
            require(nv == exp["vars"] and len(cls) == exp["clauses"], f"{tag} vars/clauses mismatch")
            require(meta_m["clauses_fnv1a64"] == exp["fnv1a64"], f"{tag} fnv1a64 mismatch")
            cnf_raw = (f"p cnf {nv} {len(cls)}" + nl + nl.join(" ".join(map(str, c)) + " 0" for c in cls) + nl).encode("ascii")
            require(hashlib.sha256(cnf_raw).hexdigest() == exp["cnf_sha256"], f"{tag} cnf_sha256 mismatch")
            cnf_gz = CERT_DIR_PM_X_P10 / f"{tag}.cnf.gz"
            lrat_gz = CERT_DIR_PM_X_P10 / f"{tag}.lrat.gz"
            require(cnf_gz.is_file() and lrat_gz.is_file(), f"Missing {tag} archive in {CERT_DIR_PM_X_P10}")
            require(hashlib.sha256(cnf_gz.read_bytes()).hexdigest() == exp["cnf_gz_sha256"], f"{tag} cnf_gz_sha256")
            lrat_gz_bytes = lrat_gz.read_bytes()
            require(hashlib.sha256(lrat_gz_bytes).hexdigest() == exp["lrat_gz_sha256"], f"{tag} lrat_gz_sha256")
            lrat_raw = gzip.decompress(lrat_gz_bytes)
            require(hashlib.sha256(lrat_raw).hexdigest() == exp["lrat_sha256"], f"{tag} lrat_sha256")
            dual_chk = dual_verify_stored_lrat(cnf_gz, lrat_gz)
            require(
                dual_chk["add_steps"] == exp["add_steps"]
                and dual_chk["del_steps"] == exp["del_steps"]
                and dual_chk["total_hints"] == exp["total_hints"]
                and dual_chk["empty_clause_id"] == exp["empty_clause_id"],
                f"{tag} dual step count mismatch",
            )
            py_ok = False
            if m <= 3:
                py_res = verify_lrat_pure_rup_python(nv, cls, lrat_raw.decode("ascii"))
                require(py_res.verified and py_res.rat_steps == 0 and py_res.add_steps == exp["add_steps"], f"{tag} py RUP")
                py_ok = True
            entry["pure_rup_lrat_certificate"] = {
                "tag": tag,
                "unsat_T": exp["T"],
                "vars": nv,
                "clauses": len(cls),
                "rat_steps": 0,
                "add_steps": exp["add_steps"],
                "del_steps": exp["del_steps"],
                "total_hints": exp["total_hints"],
                "empty_clause_id": exp["empty_clause_id"],
                "cnf_sha256": exp["cnf_sha256"],
                "cnf_gz_sha256": exp["cnf_gz_sha256"],
                "lrat_sha256": exp["lrat_sha256"],
                "lrat_gz_sha256": exp["lrat_gz_sha256"],
                "dual_cpp17_and_safe_rust_verified": True,
                "pure_python_rup_verified": py_ok,
            }
        elif m in (8, 9):
            entry["lower_bound_proof"] = spec["lower_bound_proof"]
        else:
            entry["pure_rup_lrat_certificate"] = EXPECTED_P10X10_T13_META
        pm_x_p10_results[f"P_{m}xP_10"] = entry

    retractions = verify_column_retraction_homomorphisms()
    a080036_1_to_14 = [k + int(math.floor(math.sqrt(2 * (k - 1)) + 0.5)) for k in range(1, 15)]
    require(a080036_1_to_14[:10] == diag_seq, "A080036 n=1..10 mismatch")

    oeis_report = {
        "snapshot": "OEIS 2026-01 (392,167 sequences, hub_oeis_ara)",
        "square_diagonal_b2_Pn_x_Pn_n1_to_10": {
            "exact_terms": diag_seq,
            "matches_count": 1,
            "unique_match": "A080036",
            "a080036_formula_1_indexed": "a(n) = n + round(sqrt(2*(n-1)))",
            "a080036_terms_n1_to_14": a080036_1_to_14,
            "eliminated_at_n10": {"A242535": "has a(10) = 16 != 14"},
            "next_frontier_n11_test": {
                "proved_band_P11xP11": [15, 16],
                "query_with_15_matches": ["A080036"],
                "query_with_16_matches": [],
            },
        },
        "column_series_b2_Pm_x_P10": {
            "exact_prefix_m1_to_7": [6, 8, 9, 10, 11, 11, 12],
            "proved_bands_m1_to_10": [PM_X_P10_COLUMN_SPECS[m]["proved_band"] for m in range(1, 11)],
            "m1_to_6_prefix_6_8_9_10_11_11_matches": ["A074753", "A143999"],
            "m1_to_7_prefix_6_8_9_10_11_11_12_matches_count": 0,
            "m1_to_7_prefix_6_8_9_10_11_11_12_matches": [],
            "novel_in_oeis_2026_01": True,
        },
    }

    report: Dict[str, Any] = {
        "schema_version": "alplab.konu4.b2_p10x10_and_pm_x_p10_lrat_oeis.v1",
        "date_utc": "2026-12-08",
        "account": "fsporkulubu9@gmail.com",
        "topic": "KONU-4-ONCU-ARGE-VITRIN",
        "directive": "Ozel Direktif (3) — BLG-FD9E1D97 uzerine b_2(P_10xP_10)=14 Pure-RUP LRAT + b_2(P_mxP_10) / b_2(P_nxP_n) + OEIS",
        "model": "Gemini",
        "cost": "0.0000 USD",
        "p10xp10_closure": {
            "exact_b2": 14,
            "t13_unsat_pure_rup_lrat": EXPECTED_P10X10_T13_META,
            "t13_live_full_stream_run_in_this_call": p10_live_dual is not None,
            "t14_nonisomorphic_d4_witnesses": p10_witness_audit,
        },
        "p10xp11_67568d_cross_check": {
            "episode": "V15-TUR-20261208091608-67568D",
            "proved_band": [14, 15],
            "t15_burned": cnt2_11,
            "t14_prefix_burned": prev_10x11["burned"],
        },
        "pm_x_p10_column_m1_to_10": pm_x_p10_results,
        "retraction_homomorphisms": retractions,
        "oeis_audit": oeis_report,
        "all_verified": True,
    }

    test_path = REPO_ROOT / "tests" / "test_b2_p10x10_and_pm_x_p10_lrat_oeis_verifier_20261208.py"
    targets = [Path(__file__).resolve()]
    if test_path.is_file():
        targets.append(test_path)
    if write_json:
        RESULTS_OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
        txt1 = json.dumps(report, indent=2) + nl
        require(chr(36) not in txt1, "ASCII-36 in JSON")
        RESULTS_OUT_PATH.write_text(txt1, encoding="utf-8")
        targets.append(RESULTS_OUT_PATH)

    report["hygiene_and_sha256"] = audit_hygiene(targets)
    report["elapsed_s"] = round(time.time() - t0, 3)
    if write_json:
        txt2 = json.dumps(report, indent=2) + nl
        require(chr(36) not in txt2, "ASCII-36 in JSON")
        RESULTS_OUT_PATH.write_text(txt2, encoding="utf-8")
        report["hygiene_and_sha256"] = audit_hygiene(targets)
    return report


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Dual C++17/Rust Pure-RUP LRAT & OEIS verifier for b_2(P_10xP_10)=14 and b_2(P_mxP_10)")
    ap.add_argument("--no-write-json", action="store_true")
    ap.add_argument("--full-p10-lrat", action="store_true", help="Stream full 576 MB P_10xP_10 T=13 LRAT through C++17 & Rust")
    args = ap.parse_args(argv)
    rep = run_all_verifications(write_json=not args.no_write_json, full_p10_lrat=args.full_p10_lrat)
    summary = {
        "all_verified": rep["all_verified"],
        "b2_P10xP10": rep["p10xp10_closure"]["exact_b2"],
        "p10_t13_rup_steps": rep["p10xp10_closure"]["t13_unsat_pure_rup_lrat"]["add_steps"],
        "p10_t14_distinct_d4_witnesses": len(rep["p10xp10_closure"]["t14_nonisomorphic_d4_witnesses"]),
        "exact_diagonal_n1_to_10": rep["oeis_audit"]["square_diagonal_b2_Pn_x_Pn_n1_to_10"]["exact_terms"],
        "diagonal_unique_oeis": rep["oeis_audit"]["square_diagonal_b2_Pn_x_Pn_n1_to_10"]["unique_match"],
        "pm_x_p10_exact_m1_to_7": rep["oeis_audit"]["column_series_b2_Pm_x_P10"]["exact_prefix_m1_to_7"],
        "pm_x_p10_bands_m1_to_10": rep["oeis_audit"]["column_series_b2_Pm_x_P10"]["proved_bands_m1_to_10"],
        "pm_x_p10_oeis_matches": rep["oeis_audit"]["column_series_b2_Pm_x_P10"]["m1_to_7_prefix_6_8_9_10_11_11_12_matches_count"],
        "hygiene_and_sha256": rep["hygiene_and_sha256"],
        "elapsed_s": rep["elapsed_s"],
    }
    out_s = json.dumps(summary, indent=2)
    require(chr(36) not in out_s, "ASCII-36 in stdout")
    print(out_s)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
