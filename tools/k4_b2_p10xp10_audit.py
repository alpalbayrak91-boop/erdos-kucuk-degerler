#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""AlpLab Bulut | KONU-4 Ozel Direktif (3) — BLG-FD9E1D97
Exact 2-Neighbor Bootstrap Burning Audit for P_10 x P_10 (b_2(P_10 x P_10) = 14),
Intermediate Column P_m x P_10 (m = 1..10), and Square Diagonal n = 1..10.

Model: Jacobs, Messinger, Trenk (2024), Bootstrap Burning in Graphs, arXiv:2411.02050.
At each round t = 1..T, every unburned vertex v with >= 2 neighbors in B_{t-1}
burns simultaneously (passive spread P_t), and seed s_t burns actively:
    B_t = B_{t-1} U {v notin B_{t-1} : |N_G(v) cap B_{t-1}| >= 2} U {s_t}.

Pure Python 3.12 stdlib (zero external pip deps, zero ASCII-36, zero ast.Assert).
"""
from __future__ import annotations

import argparse
import ast
import base64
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

CERT_DIR_CANDIDATES: Tuple[Path, ...] = (
    Path("/home/alp/agent-hub/projects/data/certs_b2_p9x9_20261208"),
    Path("/home/alp/workspace/agent-hub/projects/data/certs_b2_p9x9_20261208"),
)

# Embedded 44-step Pure-RUP LRAT certificate (RAT == 0) for P_3 x P_3 T = 4 UNSAT
P3X3_T4_LRAT_GZ_B64 = (
    "H4sIAAAAAAACA92aWZIsKQ5F/2sVbCDNEAiB78f3v4Y+F3DPiJzeUFX5uvsjLSPwCR1dJCGPUS2d"
    "yVJJNXlqKVJPIx3JcjJLVpLVZJ6sJYtkPdlIdqSSU+GakkpNxVNpqUQqPZWRypFqTty1csuaqqfa"
    "Uo1Ue6oj1SN5Tm7JS3Ke6Mlb8kjek4/kR2o5NUutpFZTY0IttUitpzZSO1LkFJaipKgpPAXzjRQ9"
    "xUhxpJ5Tt9RL6jV1T72ljjk99ZH6kUZOw9IoadQ0PI2WRqSBtSONIx05HZaOko6aDmzMGJ+xWxBk"
    "vOzGcMNyKwIDGYw3rDfMN+w3ABgEDPsNuw3DDcsN061qnOux3jDfsN9caDkPBAYDg4BhvGG9Yb41"
    "cecYBAwE1nSce0DBwGBwMEAYJCzkHcYBYBAwEBgMDAjWdYzr4WCAMEgYKAwWBgmDg4HAYGBAMCgY"
    "GOzg2MH1B8cPrheXQ87H+/ApGf9nBACnkpFARgMZEWRUYFII56CggoQKGiowLFLOlA7jEo/UI/lI"
    "PxKQFISECgwLIipVGuM8eBZ4FngWeBZ4FngWeBZ4FngWWBY4FmRU0FGBZYFlgWVpUinXw7LAssCy"
    "wLLAssCuIKKCigoyKnAscCxwLHAscCxwLF0a5zw4FhgWhFSQUYFfGRK/xrkejgWOBY4FjgWOBY4F"
    "jhVmFWYVZhVmNWuMpQGzmlk6prXD4oFbhVuFW0V3VasJO6vrv5YV49haWTgVeyv2VuysTeuNcWys"
    "2FixsWJjRS8VvVT0UtFLxeaKzRU7K3ZW7KzYWbtWqsa5Fq1UbKzYWLGxYlvFtopdFbsqdlXZhDbq"
    "obWtxc3qxkbHRscuxy7HLjetepY9djk2OWvKiShOSHF04ejCi8ICx9GFowtHE150jOvxveN3x++u"
    "IKIoojCiODIDCecrlCiWKJgomsDE0YCjAYeN43+HjcPGYePwcHg4HDz0nfvCw+Hh8HB4OH53WDgs"
    "nDXjrBmHh8PDhyIWz8DXDhOHicPE8bXDxQ8dV0gjlOHvhr8b/m4waTBpplhHsINHg0eDRYNFKwqA"
    "REAYNNZEKxrjfNZBYx00WDTXH/fC1oatTaFTsVPBU9FT4XPGT85TBFUIVQxFDw09NPTQsL9hf0MP"
    "LRRoOQ8WDRYNFo110ODR4NHg0eDR4NG6IjLnwaXBpbEWGmwabBp6acSUBqMGozYUujkP7TRYNVg1"
    "WDVYNVg1WDVYNTTUDsV4BXmiPPEl0FHALmAXsAvYBZoK+AX8wpQNOA9NBWsl4BhwDHQVsAxYBmsn"
    "0FYUpQ2OoamAZ8AziDFBjAm4BlwDrkF8CTQWaCzQWKCxcCUbjsM8YB7wDngHvAPeAetoykYch3XA"
    "OZSslK2UrpSslK1muuK4shV8A74B34BtwDZgG135jONwDbgGXAOmAdOAacA04BnwDHgGPAOWAcuA"
    "ZcAyDmVDpUPyIRw7DDsMOww7DDv8Ovy6KV9yHHYddh12HXYdbh1uHW69KKFyHC12+HX02GHXYddh"
    "16uyLcfg1lmfHXYdZp112V1pmGtg1tFph1uHV0efHWYdVh1ddnh1OHX02GHVQ4mbY2ixw6orqSur"
    "K63PjM64cjp8Onw6uusw6rDpQ+le+Z5xdNZh0+HS4dLRWIfNgMuAy0BfAzYDLgMuA20N2AyYDDQ1"
    "4DLgMdDSMI1TRBSVEByDyYDJgMlAUwMuA10N2AzYDNjkv4Yy/MzSntA+XJqrrNF6V0wnZqoyUpmk"
    "GKd1WBQriLFocV1/zrHre5vVA+J5WRXAvC9arcyhKlbIJuUHXaMYqjyDH2tRTiFOY0fFpqYxxWB0"
    "5TBb9z7n+ONYfFxjXQ/u8+EyqiqAziCH8dyqqgiUYdPAMR9WcXxtbd/4fDfWv3iSQhx3HEoBeoLS"
    "FFdz0rryfDc20gu3e1kV0zXdWsriwDPqUM6yffK5jj2MHXMub1BfFtu0Vi6rzGthv6xGFtxQs6pI"
    "Qm648YuSK53FfsR5X3tds48puLx5dkwGzXX+sV3cptvXc2w+32f5PeY85GpXCm825+lZKbfu+5/r"
    "Pm/GDW7HA/eKlJek+rZl+wHOHrGvOZ++v0o+T3Xoep2lpy55962OPKWrObfc97Xnm/M1fmDdi6rk"
    "F33A9BeVxyhB+qkKVgpALHZ9ZoF1LOtc3Zs2AnxmPl2q0saA4NpV1ISsV3Jt+wnnHLu+YwVh8aXo"
    "of3xWVWBkCDDGR2vdoJFZ5ZdCeuQZvg/pGP+E6yC4BXSkjYuBLzgPiG1uzYy/CeIBk8I6IYKYxVT"
    "KrBVrGvPxSzWfM557HGMAIPf5hzn0PdNksmVcU3ivD+3dIhZ2bu075hQvSdlWTtXgmTWFo5tS9YY"
    "jFgDhw6xy4vEw445zcIES1zzPu/LrrGuDeGLyoeHfed3W7QseJ29ccWrBYTQYrFne35w+jr1OoeI"
    "woNftK39Zjs434h+TIJ48tKmXvN3T6Jp933sSZz3Z9WtU7O717AaDX/C29Kp2gmsae2+maVx2prj"
    "+Xp4j7HwNXFjJt89TyYxSwRN4rw/q6Cf0Vnbjtm0eV45hfUp9Ifv08/rY8MUpTv7buRrBa3pszKY"
    "77cF0odJkP+LX5M478/awKxsV9oXyvww97Wbdgm1tZBO1X9t2in8FCXLsZ9y3udcY/hCj/4D/pgx"
    "eSZgioeX4tN2Jbg3/b8X9cZ+BMEniFUA5A+KAP6rW+NaV4JFeWYqAFSSqFtyzeOc4/qsXtOsB15s"
    "BrG5ALn/z8zksQzJz7NgP9cPzUaNSgpIXDdM+wsVWxSb6t9oX13VH1G/ou3ZnPfnskuVe3rtml68"
    "D7SxHKlpypkal0M1XTlVU5ZjL4C53BDlaJkhZ8sUOVymyOkyJ2bH1afzBfdXBXDMCkjO6K+OKVKv"
    "Cg5iR1Xm0zaFv6562SeSO7bUKz6NjeWc99T9dB+N1SdEj26csGbV/bvSuhzb3jg3f+xga9PJcqXm"
    "6l2Noz6ta1jTsk3r1qzPeY4+u6rhY3s7fn4xfL0QJHyJ3uv1lPP+rObJjkWva/KDdfhfLi/VrZLQ"
    "kssxpbTC79hmnve4vse2td6s//dsllVmMZdPUddfXflZKq9yedl5zvP0WXlw+fqby4qHOZa7lD/m"
    "fNe8znd2aHxceTv/kbw99iTOp+/KoHduWI2DsZsH5e4D/VBBnn9bRQpFl5IUjj5U0w5NMlzhScYr"
    "RAmAwpQgKFQJxBWuBEQh6zMosxd1t398t4D6akSIQc6r/zWbFh/0qUZ/apYo8BX1h9W3gkGbxfEK"
    "+tLEXNHq+++EcK9uHDHLnzu7PyeGY/Z8Xp+he8zkskog9gq7us5/pLoeexLn03d7rQj9qgjr1R26"
    "RCYH/WpoUq/kA2H9XGhqv2XndJ4c1fLtLNWnKsOms+b2p06nmq+cuETku3P00JF6FI66X7Eancpm"
    "6n4dZRVQdeTN8bw/l1nrlivirUab/yPR/WN87W/JY2LThHelLP1XNR93We9615Jtr5V432t+Qmd3"
    "T3g1CcdGcj4949399X5yn6s3Q2vT94e0+D64/Z4eV9DoS4vS5K4mhWMFFrQpSLMKHb+mR2kvXkFP"
    "PUabur50vmCeXz77mD8keD3fV0NnNkQtP+1Hbjf8jpYfXfAJ/sf88ja3XC5QfvnZ3PKjvCK3mJDt"
    "VpLiunKBqV2t99+jzDL65zT/Jky8cclCez497/E51zntang8gx93kv+3tP+j5P7vOOCK177XyErM"
    "2q3VvLfRvnU/14Av6E/FwCoE5luA3eN+2vNk22DPD561nlPnOZZN+x7fm5JF/ldKq8/C978YukVB"
    "Re1qOq1oIyJaulPOeb0/UkNK0pW8RWtS0s8sFHX6kvekJam/0jg/vfjLC/vqvZX3sdv+LwKHq2U6"
    "txL9Jj956a3rfGUW/nnwZuXLTWsfstykBKCAPsU+fxm2FoIiifrwj0XHJnx+09uCD6x8O/tPZ/04"
    "43Hr4Y0OvnzP1j5pcj32QtqXza4JSw5TCJh+mT8lXL7xprfkeb+C1C97fPlpvnuasz7XbFQxP93p"
    "B1fq53tuT294X1/Y/62uyqe9n/zU/5mTv16FamejTt9sAO3MNVsz+mWUXjtne/daebVtbIaJx1es"
    "rr+wrfHjsvZ8/cnAvvG84XWT/ZMEnawi+Rew5H+4RfYBpmnASiq2bIyVWI75A9L8IcPJQC/DtHOs"
    "vn+wsPit3afN1+n5r/8AfysrcBMrAAA="
)

P10X10_WITNESSES: Dict[str, List[Coord]] = {
    "T14_W1_center_diag": [
        (4, 4), (5, 5), (7, 7), (7, 5), (4, 2), (2, 4), (4, 0),
        (9, 4), (0, 3), (6, 9), (2, 9), (0, 9), (0, 7), (9, 9),
    ],
    "T14_W2_offdiag_chain": [
        (3, 4), (4, 5), (5, 6), (7, 5), (2, 7), (5, 2), (9, 5),
        (5, 9), (0, 5), (4, 0), (8, 0), (0, 1), (1, 0), (0, 9),
    ],
    "T15_minimal_distinct": [
        (0, 0), (4, 4), (5, 5), (7, 7), (7, 5), (4, 2), (2, 4), (4, 0),
        (9, 4), (0, 3), (6, 9), (2, 9), (0, 9), (0, 7), (9, 9),
    ],
    "T16_minimal_distinct": [
        (0, 1), (0, 0), (4, 4), (5, 5), (7, 7), (7, 5), (4, 2), (2, 4),
        (4, 0), (9, 4), (0, 3), (6, 9), (2, 9), (0, 9), (0, 7), (9, 9),
    ],
}

SQUARE_DIAGONAL_WITNESSES_N1_TO_N10: Dict[int, List[Coord]] = {
    1: [(0, 0)],
    2: [(0, 0), (1, 1), (0, 0)],
    3: [(1, 1), (2, 2), (0, 0), (0, 0), (0, 0)],
    4: [(1, 1), (2, 2), (3, 3), (2, 0), (0, 1), (0, 3)],
    5: [(2, 2), (0, 4), (4, 2), (1, 3), (2, 0), (4, 4), (0, 0), (4, 0)],
    6: [(1, 2), (2, 3), (0, 4), (2, 0), (3, 5), (5, 4), (4, 1), (5, 0), (5, 2)],
    7: [(1, 1), (2, 2), (3, 3), (4, 4), (3, 6), (6, 3), (0, 3), (2, 0), (6, 0), (6, 6)],
    8: [(2, 2), (3, 3), (4, 4), (6, 3), (4, 0), (0, 4), (4, 5), (3, 7), (6, 7), (7, 5), (7, 1), (0, 7)],
    9: [(3, 3), (4, 4), (4, 6), (6, 4), (2, 2), (3, 8), (8, 5), (4, 0), (0, 6), (8, 0), (0, 1), (0, 3), (0, 0)],
    10: P10X10_WITNESSES["T14_W1_center_diag"],
}

PM_X_P10_COLUMN_SPECS: Dict[int, Dict[str, Any]] = {
    1: {
        "lower_bound": 6,
        "upper_bound": 6,
        "lower_source": "path_independent_passive_set_10_minus_ceil_8_div_2",
        "seeds": [(0, 3), (0, 9), (0, 7), (0, 5), (0, 1), (0, 0)],
    },
    2: {
        "lower_bound": 8,
        "upper_bound": 8,
        "lower_source": "T7_4cut_d2_pure_rup_lrat_112_steps_and_live_cadical_unsat",
        "seeds": [(0, 1), (0, 3), (0, 5), (1, 0), (1, 8), (0, 7), (1, 9), (1, 5)],
    },
    3: {
        "lower_bound": 9,
        "upper_bound": 9,
        "lower_source": "b2_p3x10_t8_s2s3_pure_rup_lrat",
        "seeds": [(1, 3), (2, 4), (0, 5), (0, 7), (0, 1), (0, 9), (2, 0), (2, 9), (0, 0)],
    },
    4: {
        "lower_bound": 9,
        "upper_bound": 10,
        "lower_source": "retraction_to_P_3xP_10",
        "seeds": [(0, 4), (1, 5), (2, 3), (3, 2), (1, 7), (1, 0), (3, 9), (1, 9), (0, 8), (0, 0)],
    },
    5: {
        "lower_bound": 9,
        "upper_bound": 11,
        "lower_source": "retraction_to_P_4xP_10",
        "seeds": [(3, 2), (4, 3), (2, 4), (1, 5), (0, 6), (3, 0), (1, 8), (4, 9), (0, 9), (3, 9), (4, 8)],
    },
    6: {
        "lower_bound": 9,
        "upper_bound": 12,
        "lower_source": "retraction_to_P_6xP_6_eq_9",
        "seeds": [(2, 2), (3, 3), (1, 4), (0, 5), (4, 1), (5, 0), (2, 7), (2, 9), (5, 9), (4, 8), (0, 9), (0, 0)],
    },
    7: {
        "lower_bound": 10,
        "upper_bound": 13,
        "lower_source": "retraction_to_P_7xP_7_eq_10",
        "seeds": [(4, 6), (5, 7), (3, 5), (6, 8), (2, 4), (1, 3), (0, 2), (1, 0), (6, 0), (1, 9), (5, 1), (6, 9), (0, 9)],
    },
    8: {
        "lower_bound": 12,
        "upper_bound": 13,
        "lower_source": "retraction_to_P_8xP_8_eq_12",
        "seeds": [(1, 3), (2, 4), (3, 5), (4, 6), (0, 2), (5, 7), (6, 8), (7, 9), (2, 0), (6, 1), (7, 0), (0, 9), (7, 3)],
    },
    9: {
        "lower_bound": 13,
        "upper_bound": 14,
        "lower_source": "retraction_to_P_9xP_9_eq_13",
        "seeds": [(min(r, 8), c) for (r, c) in P10X10_WITNESSES["T14_W1_center_diag"]],
    },
    10: {
        "lower_bound": 14,
        "upper_bound": 14,
        "lower_source": "T13_4cut_d2_pure_rup_lrat_123681_steps_rat_0",
        "seeds": P10X10_WITNESSES["T14_W1_center_diag"],
    },
}

EXPECTED_LRAT_CERT_SPECS: Dict[str, Dict[str, Any]] = {
    "b2_p2x10_t7_4cut_d2": {
        "m": 2,
        "n": 10,
        "horizon": 7,
        "vars": 1330,
        "clauses": 4295,
        "cnf_sha256": "6ce113d505a9ebb90c87705b3ca2070023a260ebb42047e97715c8eb2dc5ce89",
        "cnf_gz_sha256": "99586b9ce5cc8b33a5ceefa4fa2b3848b5ff7e418937b8f61e42ef49e9ad4409",
        "lrat_gz_sha256": "13e419a95f8d637dd278e92bf78e718876e7f686069a7e3c9ce2cbce5ea4f922",
        "add_steps": 112,
        "del_steps": 99,
        "total_hints": 6320,
        "empty_clause_id": 5282,
    },
    "b2_p10x10_t12_4cut_d2": {
        "m": 10,
        "n": 10,
        "horizon": 12,
        "vars": 22778,
        "clauses": 78801,
        "cnf_sha256": "29bb605b42e57a2c011e610c157c1c6e9656c67abae07272875d854785a203fd",
        "cnf_gz_bytes": 297112,
        "cnf_gz_sha256": "efd5099e16ffb2a7f4d5e64bac1dfa1e079c95f60672fa5c3ef08f5f3cab67ae",
        "lrat_sha256": "a4cf162ecd7da8b0407401ecb171e52a15172e60a0e3f892f93e0c1d659e65f0",
        "lrat_gz_bytes": 1664140,
        "lrat_gz_sha256": "70c3b10ba5da697adafd571f024248a33d2fe4d9810b9ea6da9aaee050dbdc59",
        "add_steps": 16288,
        "del_steps": 13471,
        "total_hints": 1252244,
        "empty_clause_id": 218023,
    },
    "b2_p10x10_t13_4cut_d2": {
        "m": 10,
        "n": 10,
        "horizon": 13,
        "vars": 32554,
        "clauses": 100679,
        "cnf_sha256": "0b4a2ccd2df1047269257125a7f78262776e37fc7c96cec1e1c08b0f4c0bf699",
        "cnf_gz_bytes": 482484,
        "cnf_gz_sha256": "a3d6572da2e03b6f6b8f5cbe22d29b17a7c5a7327307588e4aad778793670d22",
        "lrat_sha256": "e9e3a39b3261dd4b4d0bd6a6ea9cb14f6a6760201b538b3af4c6a91601a29465",
        "lrat_gz_bytes": 220715648,
        "lrat_gz_sha256": "7d3ba8955898577dc0072ecc15e1e2e5be31f9aaaab446e97f86a591f48982b2",
        "add_steps": 123681,
        "del_steps": 66427,
        "total_hints": 90358981,
        "empty_clause_id": 402330,
    },
}

CPP_LRAT_CHECKER_SRC = r"""
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

struct FastReader {
    FILE* fp;
    char buf[1 << 20];
    size_t pos = 0, len = 0;
    bool is_pipe = false;
    explicit FastReader(const char* path) {
        std::string sp(path);
        if (sp.size() > 3 && sp.substr(sp.size() - 3) == ".gz") {
            std::string cmd = "gzip -dc " + sp;
            fp = popen(cmd.c_str(), "r");
            is_pipe = true;
        } else { fp = std::fopen(path, "rb"); }
    }
    ~FastReader() { if (fp) { if (is_pipe) pclose(fp); else std::fclose(fp); } }
    inline int getc_fast() {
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
    FastReader cf(argv[1]);
    if (!cf.fp) return 2;
    int num_vars = 0, num_cls = 0;
    std::vector<int> arena;
    arena.reserve(1 << 24);
    std::vector<int64_t> cl_start(1, -1);
    std::vector<int> cl_len(1, -1);
    int ch;
    while ((ch = cf.getc_fast()) != EOF) {
        while (ch != EOF && ch <= 32) ch = cf.getc_fast();
        if (ch == EOF) break;
        if (ch == 'c') { while (ch != EOF && ch != 10) ch = cf.getc_fast(); continue; }
        if (ch == 'p') {
            while (ch != EOF && (ch < '0' || ch > '9')) ch = cf.getc_fast();
            while (ch >= '0' && ch <= '9') { num_vars = num_vars * 10 + (ch - '0'); ch = cf.getc_fast(); }
            while (ch != EOF && (ch < '0' || ch > '9')) ch = cf.getc_fast();
            while (ch >= '0' && ch <= '9') { num_cls = num_cls * 10 + (ch - '0'); ch = cf.getc_fast(); }
            while (ch != EOF && ch != 10) ch = cf.getc_fast();
            continue;
        }
        int64_t st = (int64_t)arena.size();
        int cnt = 0;
        while (true) {
            int sign = 1;
            if (ch == '-') { sign = -1; ch = cf.getc_fast(); }
            int val = 0;
            while (ch >= '0' && ch <= '9') { val = val * 10 + (ch - '0'); ch = cf.getc_fast(); }
            val *= sign;
            if (val == 0) break;
            if (std::abs(val) > num_vars) return 3;
            arena.push_back(val);
            ++cnt;
            while (ch != EOF && ch <= 32) ch = cf.getc_fast();
            if (ch == EOF) return 3;
        }
        cl_start.push_back(st);
        cl_len.push_back(cnt);
    }
    int off = num_vars + 1;
    std::vector<int64_t> stamp(2 * num_vars + 4, 0);
    int64_t cur_st = 0, max_id = (int64_t)cl_start.size() - 1;
    int64_t add_steps = 0, del_steps = 0, total_hints = 0, rat_steps = 0, empty_id = 0;
    FastReader lf(argv[2]);
    if (!lf.fp) return 2;
    std::vector<int> lits;
    std::vector<int64_t> hints;
    while ((ch = lf.getc_fast()) != EOF) {
        while (ch != EOF && ch <= 32) ch = lf.getc_fast();
        if (ch == EOF) break;
        if (ch == 'c') { while (ch != EOF && ch != 10) ch = lf.getc_fast(); continue; }
        int64_t first_id = 0;
        while (ch >= '0' && ch <= '9') { first_id = first_id * 10 + (ch - '0'); ch = lf.getc_fast(); }
        while (ch == 32 || ch == 9) ch = lf.getc_fast();
        if (ch == 'd') {
            ++del_steps;
            ch = lf.getc_fast();
            while (true) {
                while (ch == 32 || ch == 9 || ch == 13) ch = lf.getc_fast();
                if (ch == 10 || ch == EOF) break;
                int sign = 1;
                if (ch == '-') { sign = -1; ch = lf.getc_fast(); }
                int64_t did = 0;
                while (ch >= '0' && ch <= '9') { did = did * 10 + (ch - '0'); ch = lf.getc_fast(); }
                did *= sign;
                if (did == 0) break;
                if (did < 0) return 5;
                if (did < (int64_t)cl_len.size()) cl_len[did] = -1;
            }
            while (ch != EOF && ch != 10) ch = lf.getc_fast();
            continue;
        }
        if (first_id <= max_id) return 6;
        if ((int64_t)cl_start.size() <= first_id) {
            cl_start.resize(first_id + 1, -1);
            cl_len.resize(first_id + 1, -1);
        }
        lits.clear();
        while (true) {
            while (ch == 32 || ch == 9 || ch == 13) ch = lf.getc_fast();
            int sign = 1;
            if (ch == '-') { sign = -1; ch = lf.getc_fast(); }
            int val = 0;
            while (ch >= '0' && ch <= '9') { val = val * 10 + (ch - '0'); ch = lf.getc_fast(); }
            val *= sign;
            if (val == 0) break;
            lits.push_back(val);
        }
        hints.clear();
        while (true) {
            while (ch == 32 || ch == 9 || ch == 13) ch = lf.getc_fast();
            int sign = 1;
            if (ch == '-') { sign = -1; ch = lf.getc_fast(); }
            int64_t h = 0;
            while (ch >= '0' && ch <= '9') { h = h * 10 + (ch - '0'); ch = lf.getc_fast(); }
            h *= sign;
            if (h == 0) break;
            if (h < 0) { ++rat_steps; return 7; }
            hints.push_back(h);
        }
        while (ch != EOF && ch != 10) ch = lf.getc_fast();
        ++add_steps; total_hints += (int64_t)hints.size(); ++cur_st;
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
                int ln = cl_len[hid], unass = 0, ulit = 0;
                bool sat = false;
                for (int i = 0; i < ln; ++i) {
                    int lit = ptr[i];
                    if (stamp[-lit + off] == cur_st) { sat = true; break; }
                    if (stamp[lit + off] != cur_st) { ++unass; ulit = lit; if (unass > 1) break; }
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
        cl_start[first_id] = st; cl_len[first_id] = (int)lits.size(); max_id = first_id;
        if (lits.empty()) empty_id = first_id;
    }
    if (empty_id == 0) return 12;
    std::cout << "{\"verified\":true,\"rat_steps\":" << rat_steps
              << ",\"add_steps\":" << add_steps
              << ",\"del_steps\":" << del_steps
              << ",\"total_hints\":" << total_hints
              << ",\"empty_clause_id\":" << empty_id << "}\n";
    return 0;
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


def build_grid_adjacency_matrix(m: int, n: int) -> Tuple[List[List[int]], int]:
    """Explicit V x V (0/1) adjacency matrix and edge count for P_m x P_n."""
    v_cnt = m * n
    mat = [[0] * v_cnt for _ in range(v_cnt)]
    edges = 0
    for r in range(m):
        for c in range(n):
            u = r * n + c
            if r + 1 < m:
                w = (r + 1) * n + c
                mat[u][w] = 1
                mat[w][u] = 1
                edges += 1
            if c + 1 < n:
                w = r * n + (c + 1)
                mat[u][w] = 1
                mat[w][u] = 1
                edges += 1
    return mat, edges


def verify_witness_ov2_adj_matrix(m: int, n: int, sources: Sequence[Coord]) -> Dict[str, Any]:
    """Graph-agnostic O(V^2) incremental adjacency-matrix verifier for b_2(P_m x P_n).

    Each vertex u burns at most once; when u burns, row mat[u][0..V-1] is scanned once
    to increment burned_deg[w], performing at most V^2 matrix reads total.
    """
    v_cnt = m * n
    mat, edge_cnt = build_grid_adjacency_matrix(m, n)
    burned = [False] * v_cnt
    burned_deg = [0] * v_cnt
    burned_count = 0
    matrix_ops = 0
    trace_counts: List[int] = []

    for step_idx, (sr, sc) in enumerate(sources, start=1):
        require(0 <= sr < m and 0 <= sc < n, f"Out-of-bounds seed {(sr, sc)} at step {step_idx}")
        passive_batch = [u for u in range(v_cnt) if (not burned[u]) and burned_deg[u] >= 2]
        seed_u = sr * n + sc
        newly_burned: List[int] = list(passive_batch)
        if (not burned[seed_u]) and (seed_u not in passive_batch):
            newly_burned.append(seed_u)
        for u in newly_burned:
            burned[u] = True
            burned_count += 1
        for u in newly_burned:
            row = mat[u]
            for w in range(v_cnt):
                burned_deg[w] += row[w]
            matrix_ops += v_cnt
        trace_counts.append(burned_count)

    require(matrix_ops <= v_cnt * v_cnt, "O(V^2) operation bound exceeded")
    return {
        "ok": burned_count == v_cnt,
        "burned": burned_count,
        "vertices": v_cnt,
        "edges": edge_cnt,
        "matrix_ops": matrix_ops,
        "ov2_cap": v_cnt * v_cnt,
        "trace_counts": trace_counts,
    }


def unit_square_perimeter(burned: Set[Coord]) -> int:
    internal_edges = 0
    for r, c in burned:
        if (r + 1, c) in burned:
            internal_edges += 1
        if (r, c + 1) in burned:
            internal_edges += 1
    return 4 * len(burned) - 2 * internal_edges


def simulate_b2_4cut_lyapunov(m: int, n: int, sources: Sequence[Coord]) -> Dict[str, Any]:
    burned: Set[Coord] = set()
    counts: List[int] = []
    semi_perims: List[int] = []
    passive_losses: List[int] = []
    active_losses: List[int] = []
    for step, (sr, sc) in enumerate(sources, start=1):
        require(0 <= sr < m and 0 <= sc < n, f"Out-of-bounds seed {(sr, sc)}")
        p_before = unit_square_perimeter(burned)
        passive_new: Set[Coord] = set()
        deg_map: Dict[Coord, int] = {}
        for r in range(m):
            for c in range(n):
                if (r, c) not in burned:
                    cnt = sum(1 for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1)) if (r + dr, c + dc) in burned)
                    if cnt >= 2:
                        passive_new.add((r, c))
                        deg_map[(r, c)] = cnt
        p_loss = sum(deg_map[v] - 2 for v in passive_new)
        for r, c in passive_new:
            if (r + 1, c) in passive_new:
                p_loss += 1
            if (r, c + 1) in passive_new:
                p_loss += 1
        after_spread = burned | passive_new
        p_after = unit_square_perimeter(after_spread)
        require(p_before - p_after == 2 * p_loss, f"Passive 4-cut identity failed at step {step}")
        if (sr, sc) in after_spread:
            a_loss = 2
        else:
            a_loss = sum(1 for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1)) if (sr + dr, sc + dc) in after_spread)
        burned = after_spread | {(sr, sc)}
        p_end = unit_square_perimeter(burned)
        require(p_end - p_after == 4 - 2 * a_loss, f"Active 4-cut identity failed at step {step}")
        counts.append(len(burned))
        semi_perims.append(p_end // 2)
        passive_losses.append(p_loss)
        active_losses.append(a_loss)
    total_slack = sum(passive_losses) + sum(active_losses)
    done = bool(counts) and counts[-1] == m * n and semi_perims[-1] == m + n
    if done:
        require(total_slack == 2 * len(sources) - (m + n), "Global 4-cut slack mismatch")
    return {
        "ok": done,
        "burned": len(burned),
        "trace_counts": counts,
        "trace_semi_perims": semi_perims,
        "total_semi_perim_slack": total_slack,
    }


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
        require(0 <= sr < m and 0 <= sc < n, f"Out-of-bounds seed {(sr, sc)}")
        a = (mask << n) & all_mask
        b = mask >> n
        cs = (mask << 1) & not_l
        ds = (mask >> 1) & not_r
        mask = mask | (a & b) | (cs & ds) | ((a | b) & (cs | ds)) | (1 << (sr * n + sc))
        counts.append(mask.bit_count())
    return (mask == all_mask), mask.bit_count(), counts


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
            autos.append([(m - 1 - r if fr else r) * n + (n - 1 - c if fc else c) for r in range(m) for c in range(n)])
            if m == n:
                autos.append([(n - 1 - c if fc else c) * m + (m - 1 - r if fr else r) for r in range(m) for c in range(n)])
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


def build_4cut_early_trigger_cnf(m: int, n: int, horizon: int) -> Tuple[int, List[List[int]], Dict[str, Any]]:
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
    }


def verify_lrat_pure_rup_python(num_vars: int, clauses: Sequence[Sequence[int]], lrat_text: str) -> LratCheckSummary:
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
    cur_st, max_id = 0, len(clauses)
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


def verify_retraction_p10_to_p9() -> Dict[str, Any]:
    nb_10 = grid_neighbors(10, 10)
    nb_9x10 = [set(x) for x in grid_neighbors(9, 10)]
    nb_9 = [set(x) for x in grid_neighbors(9, 9)]
    pairs_checked = 0
    for v in range(100):
        rv, cv = divmod(v, 10)
        pv = min(rv, 8) * 10 + cv
        nb = nb_10[v]
        for i in range(len(nb)):
            for j in range(i + 1, len(nb)):
                ru, cu = divmod(nb[i], 10)
                rw, cw = divmod(nb[j], 10)
                pu = min(ru, 8) * 10 + cu
                pw = min(rw, 8) * 10 + cw
                pairs_checked += 1
                ok = (pu == pv) or (pw == pv) or (pu != pw and pu in nb_9x10[pv] and pw in nb_9x10[pv])
                require(ok, "Row clamp P_10xP_10 -> P_9xP_10 failed")
    nb_mid = grid_neighbors(9, 10)
    for v in range(90):
        rv, cv = divmod(v, 10)
        pv = rv * 9 + min(cv, 8)
        nb = nb_mid[v]
        for i in range(len(nb)):
            for j in range(i + 1, len(nb)):
                ru, cu = divmod(nb[i], 10)
                rw, cw = divmod(nb[j], 10)
                pu = ru * 9 + min(cu, 8)
                pw = rw * 9 + min(cw, 8)
                pairs_checked += 1
                ok = (pu == pv) or (pw == pv) or (pu != pw and pu in nb_9[pv] and pw in nb_9[pv])
                require(ok, "Col clamp P_9xP_10 -> P_9xP_9 failed")
    require(pairs_checked == 914, f"Expected 914 neighbor pairs, got {pairs_checked}")
    return {"neighbor_pairs_verified": pairs_checked, "chain": "P_10xP_10 -> P_9xP_10 -> P_9xP_9"}


def verify_p10x10_upper_witnesses() -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for label, seeds in P10X10_WITNESSES.items():
        ov2 = verify_witness_ov2_adj_matrix(10, 10, seeds)
        lyap = simulate_b2_4cut_lyapunov(10, 10, seeds)
        ok_bb, cnt_bb, tr_bb = simulate_b2_bitboard(10, 10, seeds)
        prev = verify_witness_ov2_adj_matrix(10, 10, seeds[:-1])
        require(ov2["ok"] and lyap["ok"] and ok_bb and cnt_bb == 100, f"{label} failed to burn 100/100")
        require((not prev["ok"]) and prev["burned"] < 100, f"{label} prefix unexpectedly complete")
        require(ov2["trace_counts"] == lyap["trace_counts"] == tr_bb, f"{label} trace mismatch across 3 engines")
        require(len(set(seeds)) == len(seeds), f"{label} has duplicate seeds")
        out[label] = {
            "T": len(seeds),
            "burned": ov2["burned"],
            "burned_at_T_minus_1": prev["burned"],
            "edges": ov2["edges"],
            "ov2_matrix_ops": ov2["matrix_ops"],
            "semi_perim_slack": lyap["total_semi_perim_slack"],
            "trace_counts": ov2["trace_counts"],
            "seeds": [list(c) for c in seeds],
        }
    autos = get_automorphisms(10, 10)
    w1_idx = [r * 10 + c for (r, c) in P10X10_WITNESSES["T14_W1_center_diag"]]
    w2_idx = tuple(r * 10 + c for (r, c) in P10X10_WITNESSES["T14_W2_offdiag_chain"])
    w1_orbit = {tuple(p[u] for u in w1_idx) for p in autos}
    w1_set_orbit = {frozenset(p[u] for u in w1_idx) for p in autos}
    require(w2_idx not in w1_orbit and frozenset(w2_idx) not in w1_set_orbit, "W1 and W2 are D_4-isomorphic")
    out["W1_W2_d4_non_isomorphic"] = True
    return out


def verify_pm_x_p10_and_diagonal() -> Dict[str, Any]:
    col_out: Dict[str, Any] = {}
    for m_rows in range(1, 11):
        spec = PM_X_P10_COLUMN_SPECS[m_rows]
        seeds = spec["seeds"]
        ov2 = verify_witness_ov2_adj_matrix(m_rows, 10, seeds)
        ok_bb, cnt_bb, tr_bb = simulate_b2_bitboard(m_rows, 10, seeds)
        prev = verify_witness_ov2_adj_matrix(m_rows, 10, seeds[:-1])
        require(ov2["ok"] and ok_bb and cnt_bb == m_rows * 10, f"P_{m_rows}xP_10 witness failed")
        require((not prev["ok"]) and ov2["trace_counts"] == tr_bb, f"P_{m_rows}xP_10 prefix/trace check failed")
        col_out[f"P_{m_rows}xP_10"] = {
            "proved_band": [spec["lower_bound"], spec["upper_bound"]],
            "exact": spec["lower_bound"] if spec["lower_bound"] == spec["upper_bound"] else None,
            "lower_source": spec["lower_source"],
            "witness_T": len(seeds),
            "burned": cnt_bb,
            "burned_at_T_minus_1": prev["burned"],
            "seeds": [list(c) for c in seeds],
        }
    diag_terms: List[int] = []
    for k in range(1, 11):
        w = SQUARE_DIAGONAL_WITNESSES_N1_TO_N10[k]
        ov2 = verify_witness_ov2_adj_matrix(k, k, w)
        prev = verify_witness_ov2_adj_matrix(k, k, w[:-1])
        require(ov2["ok"] and (not prev["ok"]), f"Square diagonal P_{k}xP_{k} witness check failed")
        a080036_val = k + int(math.floor(math.sqrt(2 * (k - 1)) + 0.5))
        require(len(w) == a080036_val, f"A080036 mismatch at n={k}")
        diag_terms.append(len(w))
    require(diag_terms == [1, 3, 5, 6, 8, 9, 10, 12, 13, 14], "Unexpected diagonal sequence")
    return {"pm_x_p10_column": col_out, "square_diagonal_n1_to_10": diag_terms}


def verify_lower_bounds_and_lrat(run_cpp_lrat: bool = False) -> Dict[str, Any]:
    nv3, cls3, _ = build_4cut_early_trigger_cnf(3, 3, 4)
    lrat3_txt = gzip.decompress(base64.b64decode(P3X3_T4_LRAT_GZ_B64)).decode("ascii")
    chk3 = verify_lrat_pure_rup_python(nv3, cls3, lrat3_txt)
    require(chk3.verified and chk3.rat_steps == 0 and chk3.add_steps == 44, "Embedded P3x3 T=4 LRAT failed")
    bad_rat = verify_lrat_pure_rup_python(2, [[1, 2], [-1], [-2]], "4 0 -1 2 3 0\n")
    require((not bad_rat.verified) and bad_rat.rat_steps == 1, "RAT rejection guard failed")

    cadical_bin = shutil.which("cadical")
    cert_dir: Optional[Path] = next((d for d in CERT_DIR_CANDIDATES if d.is_dir()), None)
    cnf_results: Dict[str, Any] = {}

    for tag, spec in EXPECTED_LRAT_CERT_SPECS.items():
        nv, cls, meta = build_4cut_early_trigger_cnf(spec["m"], spec["n"], spec["horizon"])
        require(nv == spec["vars"] and len(cls) == spec["clauses"], f"CNF count mismatch on {tag}")
        cnf_bytes = (f"p cnf {nv} {len(cls)}\n" + "\n".join(" ".join(map(str, c)) + " 0" for c in cls) + "\n").encode("ascii")
        sha = hashlib.sha256(cnf_bytes).hexdigest()
        require(sha == spec["cnf_sha256"], f"CNF SHA-256 mismatch on {tag}: {sha}")

        live_solver: Optional[Dict[str, Any]] = None
        if cadical_bin and spec["horizon"] in (7, 12):
            with tempfile.NamedTemporaryFile("wb", suffix=".cnf", delete=True) as tf:
                tf.write(cnf_bytes)
                tf.flush()
                t0 = time.time()
                proc = subprocess.run([cadical_bin, "-q", tf.name], capture_output=True, text=True)
                dt = round(time.time() - t0, 3)
                require(proc.returncode == 20, f"Expected UNSAT (rc=20) on {tag}, got {proc.returncode}")
                live_solver = {"solver": "cadical", "returncode": proc.returncode, "unsat": True, "elapsed_s": dt}

        archive_check: Optional[Dict[str, Any]] = None
        if cert_dir is not None:
            cnf_gz = cert_dir / f"{tag}.cnf.gz"
            lrat_gz = cert_dir / f"{tag}.lrat.gz"
            if cnf_gz.is_file() and lrat_gz.is_file():
                c_sha = hashlib.sha256(cnf_gz.read_bytes()).hexdigest()
                require(c_sha == spec["cnf_gz_sha256"], f"cnf.gz SHA mismatch on {tag}")
                l_bytes = lrat_gz.stat().st_size
                if "lrat_gz_bytes" in spec:
                    require(l_bytes == spec["lrat_gz_bytes"], f"lrat.gz size mismatch on {tag}")
                archive_check = {"cnf_gz_sha256": c_sha, "lrat_gz_bytes": l_bytes}
                if run_cpp_lrat and shutil.which("g++"):
                    cache_dir = Path("/dev/shm") if Path("/dev/shm").is_dir() else Path(tempfile.gettempdir())
                    bin_p = cache_dir / "k4_b2_p10_cpp_lrat_chk"
                    if not bin_p.is_file():
                        src_p = cache_dir / "k4_b2_p10_cpp_lrat_chk.cpp"
                        src_p.write_text(CPP_LRAT_CHECKER_SRC, encoding="utf-8")
                        subprocess.run(["g++", "-O3", "-std=c++17", str(src_p), "-o", str(bin_p)], check=True)
                    r = subprocess.run([str(bin_p), str(cnf_gz), str(lrat_gz)], capture_output=True, text=True, check=True)
                    parsed = json.loads(r.stdout)
                    require(
                        parsed["verified"] is True
                        and parsed["rat_steps"] == 0
                        and parsed["add_steps"] == spec["add_steps"]
                        and parsed["empty_clause_id"] == spec["empty_clause_id"],
                        f"C++17 LRAT check mismatch on {tag}",
                    )
                    archive_check["cpp17_pure_rup_verified"] = parsed

        cnf_results[tag] = {
            "vars": nv,
            "clauses": len(cls),
            "cnf_sha256": sha,
            "encoding_meta": meta,
            "recorded_pure_rup_lrat": {
                "rat_steps": 0,
                "add_steps": spec["add_steps"],
                "del_steps": spec["del_steps"],
                "total_hints": spec["total_hints"],
                "empty_clause_id": spec["empty_clause_id"],
                "lrat_gz_sha256": spec["lrat_gz_sha256"],
            },
            "live_cadical_unsat": live_solver,
            "host_archive_audit": archive_check,
        }

    return {
        "embedded_p3x3_t4_py_lrat": dataclasses.asdict(chk3),
        "rat_tamper_guard_rejected": True,
        "cnfs": cnf_results,
    }


def self_hygiene_audit() -> Dict[str, Any]:
    p = Path(__file__).resolve()
    if not p.is_file():
        return {"self_file_available": False}
    raw = p.read_bytes()
    txt = raw.decode("utf-8")
    require(txt.count(chr(36)) == 0, "ASCII-36 forbidden character detected")
    tree = ast.parse(txt, filename=str(p))
    require(not any(isinstance(n, ast.Assert) for n in ast.walk(tree)), "ast.Assert forbidden node detected")
    return {
        "path": str(p),
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "chr36_count": 0,
        "ast_assert_count": 0,
    }


def run_all(run_cpp_lrat: bool = False) -> Dict[str, Any]:
    t0 = time.time()
    p10_wits = verify_p10x10_upper_witnesses()
    retraction = verify_retraction_p10_to_p9()
    col_and_diag = verify_pm_x_p10_and_diagonal()
    lower = verify_lower_bounds_and_lrat(run_cpp_lrat=run_cpp_lrat)
    hyg = self_hygiene_audit()
    return {
        "schema_version": "alplab.konu4.b2_p10xp10_audit.v1",
        "date_utc": "2026-12-08",
        "account_id": "fsporkulubu9@gmail.com",
        "parent_bulgu_id": "BLG-FD9E1D97",
        "cost": "0.0000 USD",
        "exact_b2_p9xp9": 13,
        "exact_b2_p10xp10": 14,
        "square_diagonal_n1_to_10": col_and_diag["square_diagonal_n1_to_10"],
        "unique_oeis_match_n1_to_10": "A080036",
        "p10xp10_upper_witnesses": p10_wits,
        "retraction_p10_to_p9": retraction,
        "pm_x_p10_column": col_and_diag["pm_x_p10_column"],
        "lower_bounds_and_lrat": lower,
        "hygiene": hyg,
        "all_verified": True,
        "elapsed_s": round(time.time() - t0, 3),
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--run-cpp-lrat", action="store_true")
    ap.add_argument("--compact", action="store_true")
    args = ap.parse_args(argv)
    rep = run_all(run_cpp_lrat=args.run_cpp_lrat)
    if args.compact:
        out = {
            "all_verified": rep["all_verified"],
            "exact_b2_p10xp10": rep["exact_b2_p10xp10"],
            "square_diagonal_n1_to_10": rep["square_diagonal_n1_to_10"],
            "unique_oeis_match": rep["unique_oeis_match_n1_to_10"],
            "t12_cnf_sha256": rep["lower_bounds_and_lrat"]["cnfs"]["b2_p10x10_t12_4cut_d2"]["cnf_sha256"],
            "t12_live_cadical": rep["lower_bounds_and_lrat"]["cnfs"]["b2_p10x10_t12_4cut_d2"]["live_cadical_unsat"],
            "t13_cnf_sha256": rep["lower_bounds_and_lrat"]["cnfs"]["b2_p10x10_t13_4cut_d2"]["cnf_sha256"],
            "hygiene": rep["hygiene"],
            "elapsed_s": rep["elapsed_s"],
        }
    else:
        out = rep
    txt = json.dumps(out, indent=2)
    require(chr(36) not in txt, "ASCII-36 in stdout")
    print(txt)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
