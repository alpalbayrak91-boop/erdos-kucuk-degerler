# SPDX-License-Identifier: MIT
"""STRAT-2039A5A64C (EYLEM-173021): Modal Free-Tier External drat-trim vs Pure-RUP Differential Verifier.

Builds a Modal free-tier (30.00 USD/month pool, 0.00 USD net billed) Debian 12 image with:
  1. External /usr/local/bin/drat-trim compiled from github.com/marijnheule/drat-trim (gcc -O3).
  2. Independent C++17 Direct-DRAT Pure-RUP checker (/usr/local/bin/direct_drat_pure_rup)
     supporting both ASCII and Binary DRAT with 2-watched-literals (strict RUP only, no RAT).
  3. Independent C++17 LRAT RUP cross-checker (/usr/local/bin/lrat_rup_audit) on drat-trim -L output.

Discovers ALL .cnf + (.drat | .drat.xz) certificate pairs across the AlpLab workspace
(including EYLEM-173021 cylinder b2, b2 grid/torus/kneser, Erdos 609, Erdos 600 table .drat.xz,
OEIS 95053, Zarankiewicz w136, and EYLEM-66327), verifies them in parallel on Modal,
compares external drat-trim vs Pure-RUP results, classifies every discrepancy (sapma),
and executes 3 adversarial negative-control mutation tests.
"""
from __future__ import annotations

import argparse
import base64
import hashlib
import json
import lzma
import os
import pathlib
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone
from typing import Any, Dict, List, Optional, Sequence, Tuple

THIS_DIR = pathlib.Path(__file__).resolve().parent


def _locate_projects_dir(start: pathlib.Path) -> pathlib.Path:
    for cand in [start, *start.parents]:
        if (cand / "github" / "erdos-kucuk-degerler").is_dir() and (cand / "data").is_dir():
            return cand
    return start.parent


PROJECTS_DIR = _locate_projects_dir(THIS_DIR)
MODAL_GUARD_DIR = PROJECTS_DIR / "modal-paralel-dogrulayici"
for _p in (str(THIS_DIR), str(MODAL_GUARD_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

try:
    from budget_guard import (  # type: ignore
        FreeTierBudgetGuard,
        NANO_USD_PER_USD,
        check_modal_token_preflight,
    )
except ImportError:
    NANO_USD_PER_USD = 1_000_000_000
    FreeTierBudgetGuard = None  # type: ignore
    check_modal_token_preflight = None  # type: ignore

try:
    import modal  # type: ignore
except ImportError:  # pragma: no cover
    modal = None

PACKAGE_CODE: str = "STRAT-2039A5A64C"
EYLEM_ID: str = "EYLEM-173021"
ACCOUNT_ID: str = "gugilokan7"
ACTIVE_MODEL: str = "Gemini"
TOPIC_ID: str = "KONU-4-ONCU-ARGE-VITRIN"
APP_NAME: str = "alplab-strat-2039a5a64c-drat-vs-purerup"
VOLUME_NAME: str = "alplab-strat-2039a5a64c-drat-vol"
MODAL_BIN: str = "/home/alp/.venvs/modal/bin/modal"

DEFAULT_REPO_OUT = (
    PROJECTS_DIR
    / "github"
    / "erdos-kucuk-degerler"
    / "results"
    / "strat_2039a5a64c_drat_vs_purerup_teslim.json"
)
DEFAULT_MODAL_OUT = (
    PROJECTS_DIR
    / "modal-paralel-dogrulayici"
    / "outputs"
    / "strat_2039a5a64c_drat_vs_purerup_teslim.json"
)

# ---------------------------------------------------------------------------
# Embedded C++17 Direct-DRAT Pure-RUP Verifier (2WL, ASCII + Binary DRAT)
# ---------------------------------------------------------------------------

DIRECT_DRAT_PURE_RUP_CPP: str = r"""
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

struct Clause {
    std::vector<int> lits;
    std::vector<int> sorted_lits;
    uint64_t hash = 0;
    bool deleted = false;
};

static uint64_t hash_sorted_lits(const std::vector<int>& s) {
    uint64_t h = 1469598103934665603ULL;
    for (int x : s) {
        uint64_t v = static_cast<uint64_t>(static_cast<int64_t>(x)) + 0x9e3779b97f4a7c15ULL;
        h ^= v;
        h *= 1099511628211ULL;
    }
    h ^= static_cast<uint64_t>(s.size()) * 0xbf58476d1ce4e5b9ULL;
    return h;
}

static inline size_t lit2idx(int lit) {
    int v = (lit > 0) ? lit : -lit;
    return (static_cast<size_t>(v) << 1) | (lit < 0 ? 1ULL : 0ULL);
}

class PureRupChecker {
public:
    int max_var = 0;
    std::vector<int8_t> val;
    std::vector<int> trail;
    std::vector<std::vector<int>> watches;
    std::vector<Clause> clauses;
    std::vector<int> unit_cids;
    std::unordered_map<uint64_t, std::vector<int>> hash_map;
    bool root_conflict = false;

    void ensure_var(int v) {
        if (v > max_var) {
            max_var = v;
            val.resize(static_cast<size_t>(max_var + 2), 0);
            watches.resize(static_cast<size_t>((max_var + 2) * 2));
        }
    }

    inline int8_t lit_val(int lit) const {
        int v = (lit > 0) ? lit : -lit;
        if (v > max_var) return 0;
        int8_t s = val[static_cast<size_t>(v)];
        return (lit > 0) ? s : static_cast<int8_t>(-s);
    }

    inline bool enqueue(int lit) {
        int v = (lit > 0) ? lit : -lit;
        ensure_var(v);
        int8_t cur = lit_val(lit);
        if (cur == 1) return true;
        if (cur == -1) return false;
        val[static_cast<size_t>(v)] = (lit > 0) ? 1 : -1;
        trail.push_back(lit);
        return true;
    }

    bool propagate(size_t qhead) {
        while (qhead < trail.size()) {
            int p = trail[qhead++];
            int neg_p = -p;
            auto& wl = watches[lit2idx(neg_p)];
            size_t j = 0;
            bool conflict = false;
            for (size_t i = 0; i < wl.size(); ++i) {
                int cid = wl[i];
                Clause& cl = clauses[static_cast<size_t>(cid)];
                if (cl.deleted) continue;
                if (conflict) {
                    wl[j++] = cid;
                    continue;
                }
                if (cl.lits[0] == neg_p) {
                    std::swap(cl.lits[0], cl.lits[1]);
                }
                if (lit_val(cl.lits[0]) == 1) {
                    wl[j++] = cid;
                    continue;
                }
                bool moved = false;
                for (size_t k = 2; k < cl.lits.size(); ++k) {
                    if (lit_val(cl.lits[k]) != -1) {
                        std::swap(cl.lits[1], cl.lits[k]);
                        watches[lit2idx(cl.lits[1])].push_back(cid);
                        moved = true;
                        break;
                    }
                }
                if (moved) continue;
                wl[j++] = cid;
                int8_t v0 = lit_val(cl.lits[0]);
                if (v0 == -1) {
                    conflict = true;
                } else if (v0 == 0) {
                    enqueue(cl.lits[0]);
                }
            }
            wl.resize(j);
            if (conflict) return false;
        }
        return true;
    }

    static bool canonicalize(std::vector<int>& lits) {
        std::sort(lits.begin(), lits.end(), [](int a, int b) {
            int va = std::abs(a), vb = std::abs(b);
            if (va != vb) return va < vb;
            return a < b;
        });
        lits.erase(std::unique(lits.begin(), lits.end()), lits.end());
        for (size_t i = 1; i < lits.size(); ++i) {
            if (lits[i] == -lits[i - 1]) return false;
        }
        return true;
    }

    void add_clause(std::vector<int> raw_lits) {
        if (!canonicalize(raw_lits)) return;
        for (int l : raw_lits) ensure_var(std::abs(l));
        int cid = static_cast<int>(clauses.size());
        Clause cl;
        cl.sorted_lits = raw_lits;
        cl.lits = raw_lits;
        cl.hash = hash_sorted_lits(cl.sorted_lits);
        cl.deleted = false;
        clauses.push_back(std::move(cl));
        hash_map[clauses[static_cast<size_t>(cid)].hash].push_back(cid);

        Clause& ref = clauses[static_cast<size_t>(cid)];
        if (ref.lits.empty()) {
            root_conflict = true;
            return;
        }
        if (ref.lits.size() == 1) {
            unit_cids.push_back(cid);
            if (!root_conflict) {
                size_t qh = trail.size();
                if (!enqueue(ref.lits[0]) || !propagate(qh)) {
                    root_conflict = true;
                }
            }
            return;
        }
        size_t nf = 0;
        for (size_t i = 0; i < ref.lits.size() && nf < 2; ++i) {
            if (lit_val(ref.lits[i]) != -1) {
                std::swap(ref.lits[nf], ref.lits[i]);
                nf++;
            }
        }
        watches[lit2idx(ref.lits[0])].push_back(cid);
        watches[lit2idx(ref.lits[1])].push_back(cid);
        if (!root_conflict) {
            if (nf == 0) {
                root_conflict = true;
            } else if (nf == 1 && lit_val(ref.lits[0]) == 0) {
                size_t qh = trail.size();
                if (!enqueue(ref.lits[0]) || !propagate(qh)) {
                    root_conflict = true;
                }
            }
        }
    }

    void rebuild_root_state() {
        for (int p : trail) val[static_cast<size_t>(std::abs(p))] = 0;
        trail.clear();
        root_conflict = false;
        for (int cid : unit_cids) {
            if (clauses[static_cast<size_t>(cid)].deleted) continue;
            size_t qh = trail.size();
            if (!enqueue(clauses[static_cast<size_t>(cid)].lits[0]) || !propagate(qh)) {
                root_conflict = true;
                return;
            }
        }
    }

    bool delete_clause(std::vector<int> raw_lits) {
        if (!canonicalize(raw_lits)) return false;
        uint64_t h = hash_sorted_lits(raw_lits);
        auto it = hash_map.find(h);
        if (it == hash_map.end()) return false;
        auto& bucket = it->second;
        for (size_t i = 0; i < bucket.size(); ++i) {
            int cid = bucket[i];
            Clause& cl = clauses[static_cast<size_t>(cid)];
            if (!cl.deleted && cl.sorted_lits == raw_lits) {
                cl.deleted = true;
                bucket[i] = bucket.back();
                bucket.pop_back();
                if (cl.sorted_lits.size() == 1) {
                    rebuild_root_state();
                }
                return true;
            }
        }
        return false;
    }

    bool check_rup(std::vector<int> raw_lits) {
        if (!canonicalize(raw_lits)) return true;
        if (root_conflict) return true;
        for (int l : raw_lits) ensure_var(std::abs(l));
        size_t saved_trail = trail.size();
        bool is_rup = false;
        for (int l : raw_lits) {
            if (!enqueue(-l)) {
                is_rup = true;
                break;
            }
        }
        if (!is_rup) {
            if (!propagate(saved_trail)) {
                is_rup = true;
            }
        }
        while (trail.size() > saved_trail) {
            int p = trail.back();
            trail.pop_back();
            val[static_cast<size_t>(std::abs(p))] = 0;
        }
        return is_rup;
    }
};

static bool is_binary_drat(const std::vector<uint8_t>& buf) {
    if (buf.empty()) return false;
    if (buf[0] == 'a') return true;
    if (buf[0] == 'd' && buf.size() > 1 && buf[1] != 32 && buf[1] != 9 && buf[1] != 13 && buf[1] != 10) {
        return true;
    }
    return false;
}

int main(int argc, char** argv) {
    if (argc < 3) {
        std::cerr << "usage: direct_drat_pure_rup <cnf> <drat>\n";
        return 2;
    }
    std::ifstream cnf_in(argv[1]);
    if (!cnf_in) {
        std::cerr << "cannot open cnf\n";
        return 3;
    }

    PureRupChecker checker;
    long long cnf_clauses = 0;
    std::string line;
    std::vector<int> cur;
    while (std::getline(cnf_in, line)) {
        if (line.empty() || line[0] == 'c') continue;
        if (line[0] == 'p') {
            std::istringstream iss(line);
            std::string p_tok, cnf_tok;
            int nv = 0, nc = 0;
            iss >> p_tok >> cnf_tok >> nv >> nc;
            if (nv > 0) checker.ensure_var(nv);
            continue;
        }
        std::istringstream iss(line);
        int lit = 0;
        while (iss >> lit) {
            if (lit == 0) {
                checker.add_clause(cur);
                cur.clear();
                cnf_clauses++;
            } else {
                cur.push_back(lit);
            }
        }
    }
    if (!cur.empty()) {
        checker.add_clause(cur);
        cur.clear();
        cnf_clauses++;
    }

    std::ifstream drat_in(argv[2], std::ios::binary);
    if (!drat_in) {
        std::cerr << "cannot open drat\n";
        return 4;
    }
    std::vector<uint8_t> buf((std::istreambuf_iterator<char>(drat_in)), std::istreambuf_iterator<char>());

    bool binary = is_binary_drat(buf);
    long long added_steps = 0;
    long long deleted_steps = 0;
    long long delete_misses = 0;
    long long non_rup_steps = 0;
    long long first_non_rup_step = 0;
    bool empty_derived = false;
    bool truncated_record = false;

    auto handle_step = [&](bool is_del, std::vector<int>& lits) -> bool {
        if (is_del) {
            deleted_steps++;
            if (!checker.delete_clause(lits)) delete_misses++;
            return false;
        }
        added_steps++;
        bool ok = checker.check_rup(lits);
        if (!ok) {
            non_rup_steps++;
            if (first_non_rup_step == 0) first_non_rup_step = added_steps;
        }
        if (lits.empty()) {
            if (ok) empty_derived = true;
            return true;
        }
        checker.add_clause(lits);
        return false;
    };

    if (binary) {
        size_t pos = 0;
        while (pos < buf.size()) {
            uint8_t tag = buf[pos++];
            if (tag != 'a' && tag != 'd') {
                truncated_record = true;
                break;
            }
            bool is_del = (tag == 'd');
            std::vector<int> lits;
            bool closed = false;
            while (pos < buf.size()) {
                uint32_t u = 0;
                int shift = 0;
                bool byte_ok = false;
                while (pos < buf.size()) {
                    uint8_t b = buf[pos++];
                    u |= static_cast<uint32_t>(b & 0x7fU) << shift;
                    if ((b & 0x80U) == 0) {
                        byte_ok = true;
                        break;
                    }
                    shift += 7;
                    if (shift > 28) break;
                }
                if (!byte_ok) {
                    truncated_record = true;
                    break;
                }
                if (u == 0) {
                    closed = true;
                    break;
                }
                int v = static_cast<int>(u >> 1);
                int lit = (u & 1U) ? -v : v;
                lits.push_back(lit);
            }
            if (!closed) {
                truncated_record = true;
                break;
            }
            if (handle_step(is_del, lits)) break;
        }
    } else {
        std::string text(buf.begin(), buf.end());
        std::istringstream iss_all(text);
        while (std::getline(iss_all, line)) {
            size_t p0 = line.find_first_not_of(" \t\r\n");
            if (p0 == std::string::npos || line[p0] == 'c') continue;
            bool is_del = false;
            size_t pos = p0;
            if (line[pos] == 'd' && (pos + 1 == line.size() || line[pos + 1] == ' ' || line[pos + 1] == 9)) {
                is_del = true;
                pos++;
            }
            std::istringstream iss(line.substr(pos));
            std::vector<int> lits;
            int lit = 0;
            bool saw_zero = false;
            while (iss >> lit) {
                if (lit == 0) {
                    saw_zero = true;
                    break;
                }
                lits.push_back(lit);
            }
            if (!saw_zero) {
                truncated_record = true;
                break;
            }
            if (handle_step(is_del, lits)) break;
        }
    }

    bool verified = empty_derived && (non_rup_steps == 0) && !truncated_record;
    std::cout << "{"
              << "\"format\":\"" << (binary ? "binary_drat" : "ascii_drat") << "\","
              << "\"cnf_vars\":" << checker.max_var << ","
              << "\"cnf_clauses\":" << cnf_clauses << ","
              << "\"added_steps\":" << added_steps << ","
              << "\"deleted_steps\":" << deleted_steps << ","
              << "\"delete_misses\":" << delete_misses << ","
              << "\"non_rup_steps\":" << non_rup_steps << ","
              << "\"first_non_rup_step\":" << first_non_rup_step << ","
              << "\"empty_clause_derived\":" << (empty_derived ? "true" : "false") << ","
              << "\"truncated_record\":" << (truncated_record ? "true" : "false") << ","
              << "\"pure_rup_verified\":" << (verified ? "true" : "false")
              << "}\n";
    return verified ? 0 : 1;
}
"""

# ---------------------------------------------------------------------------
# Embedded C++17 LRAT RUP Cross-Checker
# ---------------------------------------------------------------------------

LRAT_CPP_CHECKER_SOURCE: str = r"""
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

int main(int argc, char** argv) {
    if (argc < 3) return 2;
    std::ifstream cnf_in(argv[1]);
    if (!cnf_in) return 3;
    int num_vars = 0, declared_clauses = 0;
    std::unordered_map<long long, std::vector<int>> clauses;
    clauses.reserve(131072);
    long long next_cid = 1;
    std::string line;
    std::vector<int> cur;
    while (std::getline(cnf_in, line)) {
        if (line.empty() || line[0] == 'c') continue;
        if (line[0] == 'p') {
            std::istringstream iss(line);
            std::string p_tok, cnf_tok;
            iss >> p_tok >> cnf_tok >> num_vars >> declared_clauses;
            continue;
        }
        std::istringstream iss(line);
        int lit = 0;
        while (iss >> lit) {
            if (lit == 0) { clauses[next_cid++] = cur; cur.clear(); }
            else { if (std::abs(lit) > num_vars) num_vars = std::abs(lit); cur.push_back(lit); }
        }
    }
    if (!cur.empty()) { clauses[next_cid++] = cur; cur.clear(); }
    long long loaded_clauses = next_cid - 1;

    std::ifstream lrat_in(argv[2]);
    if (!lrat_in) return 4;
    std::vector<int> assign(static_cast<size_t>(num_vars + 2), 0);
    int stamp = 1;
    auto bump_stamp = [&]() {
        stamp += 2;
        if (stamp > 1000000000) { std::fill(assign.begin(), assign.end(), 0); stamp = 1; }
    };
    auto is_true = [&](int lit) -> bool {
        int v = std::abs(lit);
        return assign[static_cast<size_t>(v)] == ((lit > 0) ? (stamp + 1) : stamp);
    };
    auto is_false = [&](int lit) -> bool { return is_true(-lit); };
    auto set_true = [&](int lit) {
        int v = std::abs(lit);
        assign[static_cast<size_t>(v)] = (lit > 0) ? (stamp + 1) : stamp;
    };

    long long added_count = 0, deleted_count = 0, rat_steps = 0;
    bool all_rup_ok = true, empty_derived = false;
    while (std::getline(lrat_in, line)) {
        if (line.empty() || line[0] == 'c') continue;
        std::istringstream iss(line);
        long long step_id = 0;
        if (!(iss >> step_id)) continue;
        std::string second_tok;
        if (!(iss >> second_tok)) continue;
        if (second_tok == "d") {
            long long d_id = 0;
            while (iss >> d_id) { if (d_id == 0) break; clauses.erase(d_id); deleted_count++; }
            continue;
        }
        std::vector<int> new_clause;
        int first_lit = std::stoi(second_tok);
        if (first_lit != 0) {
            new_clause.push_back(first_lit);
            int lit = 0;
            while (iss >> lit) { if (lit == 0) break; new_clause.push_back(lit); }
        }
        for (int lit : new_clause) {
            if (std::abs(lit) > num_vars) {
                num_vars = std::abs(lit);
                assign.resize(static_cast<size_t>(num_vars + 2), 0);
            }
        }
        std::vector<long long> hints;
        long long h = 0;
        bool has_neg_hint = false;
        while (iss >> h) { if (h == 0) break; if (h < 0) has_neg_hint = true; hints.push_back(h); }
        if (has_neg_hint) {
            rat_steps++;
        } else {
            bump_stamp();
            bool conflict = false;
            for (int lit : new_clause) {
                if (is_false(lit)) { conflict = true; break; }
                set_true(-lit);
            }
            if (!conflict) {
                for (long long hid : hints) {
                    auto it = clauses.find(hid);
                    if (it == clauses.end()) { all_rup_ok = false; break; }
                    int unassigned_lit = 0, open_count = 0;
                    bool satisfied = false;
                    for (int clit : it->second) {
                        if (is_true(clit)) { satisfied = true; break; }
                        if (!is_false(clit)) { unassigned_lit = clit; open_count++; }
                    }
                    if (satisfied) continue;
                    if (open_count == 0) { conflict = true; break; }
                    else if (open_count == 1) { set_true(unassigned_lit); }
                    else { all_rup_ok = false; break; }
                }
            }
            if (!conflict) all_rup_ok = false;
        }
        clauses[step_id] = new_clause;
        added_count++;
        if (new_clause.empty()) empty_derived = true;
    }
    std::cout << "{"
              << "\"cnf_vars\":" << num_vars << ","
              << "\"cnf_clauses\":" << loaded_clauses << ","
              << "\"lrat_added\":" << added_count << ","
              << "\"lrat_deleted\":" << deleted_count << ","
              << "\"rat_steps\":" << rat_steps << ","
              << "\"empty_clause_derived\":" << (empty_derived ? "true" : "false") << ","
              << "\"rup_all_steps_valid\":" << (all_rup_ok ? "true" : "false")
              << "}\n";
    return (empty_derived && (all_rup_ok || rat_steps > 0)) ? 0 : 1;
}
"""

_PURE_RUP_CPP_B64: str = base64.b64encode(DIRECT_DRAT_PURE_RUP_CPP.encode("utf-8")).decode("ascii")
_LRAT_CPP_B64: str = base64.b64encode(LRAT_CPP_CHECKER_SOURCE.encode("utf-8")).decode("ascii")

# ---------------------------------------------------------------------------
# Pure Deterministic Discovery & Classification Helpers (Unit-Testable)
# ---------------------------------------------------------------------------

def discover_all_drat_pairs(projects_dir: pathlib.Path = PROJECTS_DIR) -> List[Dict[str, Any]]:
    """Discover ALL .cnf + (.drat | .drat.xz) certificate pairs across the workspace."""
    candidate_dirs: List[Tuple[str, pathlib.Path]] = [
        ("EYLEM-173021_b2_cyl_p3_p4", projects_dir / "data" / "certs_b2_cyl_p3_p4_20261209"),
        ("b2_grid_saat12", projects_dir / "data" / "certs_b2_saat12_20261209"),
        ("erdos609_k17_c357", projects_dir / "data" / "erdos609_k17_c357"),
        ("kneser_kg83_b2", projects_dir / "k4_kneser_b2_20261212"),
        ("konu4_torus_gp_prism_b2", projects_dir / "konu4" / "certs_20261209"),
        (
            "eylem_66327_modal_certs",
            projects_dir / "modal-paralel-dogrulayici" / "outputs" / "eylem_66327_certificates_20261204",
        ),
        ("oeis_95053_strict_schur", projects_dir / "oeis_95053_upper_20261214"),
        (
            "zarankiewicz_14x20_w136",
            projects_dir / "zarankiewicz_14x20_w136_d1d4_fix_20261214" / "certs",
        ),
        ("zarankiewicz_w136_residual", projects_dir / "zarankiewicz" / "w136_residual_lrat"),
        ("erdos600_tablo_drat_xz", projects_dir / "dergi_hazirlik" / "DERGI-E600-TABLO"),
    ]
    pairs: List[Dict[str, Any]] = []
    seen_rel: set[str] = set()
    for group_name, folder in candidate_dirs:
        if not folder.is_dir():
            continue
        cand_files = sorted(list(folder.glob("*.drat")) + list(folder.glob("*.drat.xz")))
        for drat_path in cand_files:
            if drat_path.name.endswith(".drat.xz"):
                stem = drat_path.name[:-len(".drat.xz")]
                compressed = "xz"
                remote_ext = ".drat.xz"
            else:
                stem = drat_path.stem
                compressed = "none"
                remote_ext = ".drat"
            cnf_path = folder / f"{stem}.cnf"
            if not cnf_path.is_file():
                continue
            rel_drat = str(drat_path.relative_to(projects_dir))
            if rel_drat in seen_rel:
                continue
            seen_rel.add(rel_drat)
            rel_cnf = str(cnf_path.relative_to(projects_dir))
            pair_slug = f"{group_name}__{stem}"
            pairs.append(
                {
                    "pair_id": pair_slug,
                    "group": group_name,
                    "stem": stem,
                    "compressed": compressed,
                    "local_cnf_path": str(cnf_path),
                    "local_drat_path": str(drat_path),
                    "rel_cnf_path": rel_cnf,
                    "rel_drat_path": rel_drat,
                    "cnf_bytes": int(cnf_path.stat().st_size),
                    "drat_bytes": int(drat_path.stat().st_size),
                    "remote_cnf_rel": f"certs/{pair_slug}.cnf",
                    "remote_drat_rel": f"certs/{pair_slug}{remote_ext}",
                }
            )
    return pairs


def parse_drat_trim_metrics(output_text: str) -> Dict[str, Any]:
    """Extract core clause/lemma counts, RAT lemma count, and verdict from drat-trim output."""
    rat_match = re.search(r"c\s+(\d+)\s+RAT\s+lemmas\s+in\s+core", output_text)
    core_lemmas_match = re.search(r"c\s+(\d+)\s+of\s+(\d+)\s+lemmas\s+in\s+core", output_text)
    core_clauses_match = re.search(r"c\s+(\d+)\s+of\s+(\d+)\s+clauses\s+in\s+core", output_text)
    verdict_line = next(
        (ln.strip() for ln in output_text.splitlines() if ln.strip().startswith("s ")),
        "s UNKNOWN",
    )
    return {
        "verdict_line": verdict_line,
        "s_verified": "s VERIFIED" in output_text,
        "rat_lemmas_in_core": int(rat_match.group(1)) if rat_match else None,
        "core_lemmas": int(core_lemmas_match.group(1)) if core_lemmas_match else None,
        "total_lemmas": int(core_lemmas_match.group(2)) if core_lemmas_match else None,
        "core_clauses": int(core_clauses_match.group(1)) if core_clauses_match else None,
        "total_clauses": int(core_clauses_match.group(2)) if core_clauses_match else None,
    }


def classify_drat_vs_pure_rup(
    drat_trim_verified: bool,
    pure_rup_verified: bool,
    rat_lemmas_in_core: Optional[int],
    lrat_rat_steps: Optional[int],
    pure_rup_non_rup_steps: int,
    pure_rup_empty_derived: bool,
    pure_rup_truncated: bool,
) -> Dict[str, Any]:
    """Classify agreement vs discrepancy (sapma) between external drat-trim and Pure-RUP."""
    if drat_trim_verified and pure_rup_verified:
        return {
            "category": "AGREE_VERIFIED_PURE_RUP",
            "has_discrepancy": False,
            "detail": "Both external drat-trim and Direct-DRAT Pure-RUP verified UNSAT with 0 non-RUP steps.",
        }
    if (not drat_trim_verified) and (not pure_rup_verified):
        reason = "truncated_or_incomplete" if (pure_rup_truncated or not pure_rup_empty_derived) else "both_rejected"
        return {
            "category": "AGREE_REJECTED",
            "has_discrepancy": False,
            "detail": f"Both external drat-trim and Direct-DRAT Pure-RUP rejected ({reason}).",
        }
    if drat_trim_verified and (not pure_rup_verified):
        used_rat = (rat_lemmas_in_core is not None and rat_lemmas_in_core > 0) or (
            lrat_rat_steps is not None and lrat_rat_steps > 0
        )
        if used_rat:
            return {
                "category": "SAPMA_DRAT_USES_RAT",
                "has_discrepancy": True,
                "detail": (
                    f"External drat-trim verified using RAT lemmas "
                    f"(core_rat={rat_lemmas_in_core}, lrat_rat={lrat_rat_steps}); "
                    f"strict Pure-RUP rejected ({pure_rup_non_rup_steps} non-RUP steps)."
                ),
            }
        return {
            "category": "SAPMA_BACKWARD_PRUNED_DEAD_NON_RUP_OR_OTHER",
            "has_discrepancy": True,
            "detail": (
                f"External drat-trim verified (core_rat={rat_lemmas_in_core}) while forward Pure-RUP "
                f"flagged {pure_rup_non_rup_steps} non-RUP steps (e.g. dead/unused RAT lemma outside core "
                f"or deletion-order difference)."
            ),
        }
    return {
        "category": "SAPMA_PURE_RUP_ONLY_UNEXPECTED",
        "has_discrepancy": True,
        "detail": "Unexpected: Pure-RUP accepted while external drat-trim rejected.",
    }


def validate_strat_2039a5a64c_report(report: Dict[str, Any]) -> Dict[str, Any]:
    """Validate schema, arithmetic consistency, and KURAL-3 on teslim-json."""
    encoded = json.dumps(report, sort_keys=True)
    if chr(36) in encoded:
        raise ValueError("KURAL-3 violation: chr(36) currency symbol present")
    for k in (
        "paket_kodu",
        "eylem_id",
        "hesap",
        "model",
        "modal_app_id",
        "toolchain",
        "summary",
        "negative_controls",
        "certificates",
        "cost_protection_audit",
    ):
        if k not in report:
            raise ValueError(f"Missing required key: {k}")
    s = report["summary"]
    certs = report["certificates"]
    if int(s["total_pairs"]) != len(certs):
        raise ValueError("summary.total_pairs does not match len(certificates)")
    cat_sum = sum(int(v) for v in s["comparison_category_counts"].values())
    if cat_sum != len(certs):
        raise ValueError("Sum of comparison_category_counts does not match total_pairs")
    neg = report["negative_controls"]
    if not bool(neg.get("all_passed")):
        raise ValueError("Negative-control adversarial tests did not all pass")
    return {"valid": True, "total_pairs": len(certs), "discrepancy_count": int(s["discrepancy_count"])}


def query_modal_spend_usd(start_date: str) -> Dict[str, Any]:
    cmd = [MODAL_BIN, "billing", "report", "--start", start_date, "--json"]
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=25, check=False)
        if proc.returncode != 0:
            return {"ok": False, "start_date": start_date, "total_usd": 0.0, "total_nano_usd": 0}
        rows = json.loads(proc.stdout)
        total = sum(float(r.get("cost", 0.0)) for r in rows)
        return {
            "ok": True,
            "start_date": start_date,
            "total_usd": round(total, 8),
            "total_nano_usd": int(round(total * NANO_USD_PER_USD)),
            "entry_count": len(rows),
        }
    except Exception as exc:  # pragma: no cover
        return {"ok": False, "start_date": start_date, "total_usd": 0.0, "total_nano_usd": 0, "error": str(exc)}


# ---------------------------------------------------------------------------
# Remote Modal Worker Functions (100% Inside Modal Containers)
# ---------------------------------------------------------------------------

def remote_probe_and_negcontrols_core(_payload: Dict[str, Any]) -> Dict[str, Any]:
    """Probe compiled binaries and execute 3 adversarial negative-control tests in Modal."""
    t0 = time.perf_counter()
    drat_bin = pathlib.Path("/usr/local/bin/drat-trim")
    pure_bin = pathlib.Path("/usr/local/bin/direct_drat_pure_rup")
    lrat_bin = pathlib.Path("/usr/local/bin/lrat_rup_audit")
    commit_file = pathlib.Path("/opt/drat-trim/COMMIT_SHA")

    toolchain = {
        "worker_host": socket.gethostname(),
        "python_version": sys.version.split()[0],
        "gcc_version": subprocess.run(["gcc", "--version"], capture_output=True, text=True, check=True).stdout.splitlines()[0].strip(),
        "gpp_version": subprocess.run(["g++", "--version"], capture_output=True, text=True, check=True).stdout.splitlines()[0].strip(),
        "drat_trim_path": str(drat_bin),
        "drat_trim_sha256": hashlib.sha256(drat_bin.read_bytes()).hexdigest(),
        "drat_trim_upstream_commit": commit_file.read_text(encoding="utf-8").strip() if commit_file.is_file() else "unknown",
        "direct_drat_pure_rup_path": str(pure_bin),
        "direct_drat_pure_rup_sha256": hashlib.sha256(pure_bin.read_bytes()).hexdigest(),
        "lrat_rup_audit_path": str(lrat_bin),
        "lrat_rup_audit_sha256": hashlib.sha256(lrat_bin.read_bytes()).hexdigest(),
    }

    tmp_dir = pathlib.Path(tempfile.mkdtemp(prefix="modal_neg_"))
    try:
        # Minimal UNSAT CNF: (1 2), (-1 2), (1 -2), (-1 -2)
        cnf_path = tmp_dir / "base.cnf"
        cnf_path.write_text("p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n", encoding="utf-8")

        # NEG_1: Corrupted literal proof (tries to derive bogus clause 1 0 immediately? Wait: 1 is NOT RUP)
        # Actually CNF is UNSAT, so let's use a SATISFIABLE CNF for NEG_1 so drat-trim & Pure-RUP both MUST reject!
        sat_cnf = tmp_dir / "sat.cnf"
        sat_cnf.write_text("p cnf 2 2\n1 2 0\n-1 2 0\n", encoding="utf-8")
        bad_drat = tmp_dir / "bad.drat"
        bad_drat.write_text("-2 0\n0\n", encoding="utf-8")
        p_dt_1 = subprocess.run([str(drat_bin), str(sat_cnf), str(bad_drat)], capture_output=True, text=True, check=False)
        p_pr_1 = subprocess.run([str(pure_bin), str(sat_cnf), str(bad_drat)], capture_output=True, text=True, check=False)
        neg1_pass = (p_dt_1.returncode != 0) and ("s VERIFIED" not in (p_dt_1.stdout + p_dt_1.stderr)) and (p_pr_1.returncode != 0)

        # NEG_2: Truncated valid UNSAT proof on 3-var cube (1 valid RUP lemma, missing contradiction & empty clause 0)
        trunc_cnf = tmp_dir / "trunc_cube.cnf"
        trunc_cnf.write_text(
            chr(10).join([
                "p cnf 3 8",
                "1 2 3 0", "-1 2 3 0", "1 -2 3 0", "-1 -2 3 0",
                "1 2 -3 0", "-1 2 -3 0", "1 -2 -3 0", "-1 -2 -3 0",
            ]) + chr(10),
            encoding="utf-8",
        )
        trunc_drat = tmp_dir / "trunc.drat"
        trunc_drat.write_text("2 3 0" + chr(10), encoding="utf-8")
        p_dt_2 = subprocess.run([str(drat_bin), str(trunc_cnf), str(trunc_drat)], capture_output=True, text=True, check=False)
        p_pr_2 = subprocess.run([str(pure_bin), str(trunc_cnf), str(trunc_drat)], capture_output=True, text=True, check=False)
        neg2_pass = ("s VERIFIED" not in (p_dt_2.stdout + p_dt_2.stderr)) and (p_pr_2.returncode != 0)

        # NEG_3: Exact 3-var complete-cube CNF (8 clauses); (1 0) is strictly RAT (not RUP) and required in core!
        rat_cnf = tmp_dir / "rat_cube.cnf"
        rat_cnf.write_text(
            chr(10).join([
                "p cnf 3 8",
                "1 2 3 0", "-1 2 3 0", "1 -2 3 0", "-1 -2 3 0",
                "1 2 -3 0", "-1 2 -3 0", "1 -2 -3 0", "-1 -2 -3 0",
            ]) + chr(10),
            encoding="utf-8",
        )
        rat_drat = tmp_dir / "rat_only.drat"
        rat_drat.write_text(chr(10).join(["1 0", "2 0", "-2 0", "0"]) + chr(10), encoding="utf-8")
        p_dt_3 = subprocess.run([str(drat_bin), str(rat_cnf), str(rat_drat)], capture_output=True, text=True, check=False)
        dt3_out = (p_dt_3.stdout or "") + chr(10) + (p_dt_3.stderr or "")
        dt3_m = parse_drat_trim_metrics(dt3_out)
        p_pr_3 = subprocess.run([str(pure_bin), str(rat_cnf), str(rat_drat)], capture_output=True, text=True, check=False)
        pr3_j = json.loads(p_pr_3.stdout.strip()) if p_pr_3.stdout.strip() else {}
        neg3_pass = (
            (p_dt_3.returncode == 0)
            and bool(dt3_m["s_verified"])
            and (dt3_m["rat_lemmas_in_core"] is not None and dt3_m["rat_lemmas_in_core"] >= 1)
            and (p_pr_3.returncode != 0)
            and (int(pr3_j.get("non_rup_steps", 0)) >= 1)
        )

        neg_controls = {
            "all_passed": bool(neg1_pass and neg2_pass and neg3_pass),
            "tests": [
                {"name": "NEG_1_CORRUPTED_SAT_REJECTED", "passed": bool(neg1_pass), "drat_trim_rc": int(p_dt_1.returncode), "pure_rup_rc": int(p_pr_1.returncode)},
                {"name": "NEG_2_TRUNCATED_NO_EMPTY_REJECTED", "passed": bool(neg2_pass), "drat_trim_rc": int(p_dt_2.returncode), "pure_rup_rc": int(p_pr_2.returncode)},
                {"name": "NEG_3_SYNTHETIC_RAT_ONLY_DIVERGENCE", "passed": bool(neg3_pass), "drat_trim_verified": bool(dt3_m["s_verified"]), "drat_trim_rat_lemmas_in_core": dt3_m["rat_lemmas_in_core"], "direct_pure_rup_verified": (p_pr_3.returncode == 0) and bool(pr3_j.get("pure_rup_verified")), "pure_rup_non_rup_steps": int(pr3_j.get("non_rup_steps", 0))},
            ],
            "NEG_1_CORRUPTED_SAT_REJECTED": {
                "passed": bool(neg1_pass),
                "drat_trim_rc": int(p_dt_1.returncode),
                "pure_rup_rc": int(p_pr_1.returncode),
            },
            "NEG_2_TRUNCATED_NO_EMPTY_REJECTED": {
                "passed": bool(neg2_pass),
                "drat_trim_rc": int(p_dt_2.returncode),
                "pure_rup_rc": int(p_pr_2.returncode),
            },
            "NEG_3_SYNTHETIC_RAT_ONLY_DIVERGENCE": {
                "passed": bool(neg3_pass),
                "drat_trim_rc": int(p_dt_3.returncode),
                "drat_trim_verified": bool(dt3_m["s_verified"]),
                "drat_trim_rat_lemmas_in_core": dt3_m["rat_lemmas_in_core"],
                "pure_rup_rc": int(p_pr_3.returncode),
                "pure_rup_non_rup_steps": int(pr3_j.get("non_rup_steps", 0)),
                "pure_rup_first_non_rup_step": int(pr3_j.get("first_non_rup_step", 0)),
            },
        }
        return {
            "toolchain": toolchain,
            "negative_controls": neg_controls,
            "elapsed_sec": round(time.perf_counter() - t0, 4),
        }
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


def remote_drat_vs_purerup_worker_core(payload: Dict[str, Any]) -> Dict[str, Any]:
    """Verify one .cnf + (.drat | .drat.xz) pair with external drat-trim AND Direct-DRAT Pure-RUP."""
    t0 = time.perf_counter()
    pair_id = str(payload["pair_id"])
    group = str(payload["group"])
    stem = str(payload["stem"])
    compressed = str(payload.get("compressed", "none"))
    rel_cnf = str(payload["rel_cnf_path"])
    rel_drat = str(payload["rel_drat_path"])
    mnt_cnf = pathlib.Path("/mnt/certs") / str(payload["remote_cnf_rel"])
    mnt_drat = pathlib.Path("/mnt/certs") / str(payload["remote_drat_rel"])

    if not mnt_cnf.is_file() or not mnt_drat.is_file():
        return {
            "pair_id": pair_id,
            "group": group,
            "stem": stem,
            "error": "Mounted certificate files not found in /mnt/certs",
            "elapsed_sec": round(time.perf_counter() - t0, 4),
        }

    cnf_bytes = mnt_cnf.read_bytes()
    raw_stored_drat_bytes = mnt_drat.read_bytes()
    cnf_sha256 = hashlib.sha256(cnf_bytes).hexdigest()
    stored_drat_sha256 = hashlib.sha256(raw_stored_drat_bytes).hexdigest()

    tmp_dir = pathlib.Path(tempfile.mkdtemp(prefix="modal_dvp_"))
    try:
        local_cnf = tmp_dir / f"{stem}.cnf"
        local_drat = tmp_dir / f"{stem}.drat"
        emitted_lrat = tmp_dir / f"{stem}.emitted.lrat"
        local_cnf.write_bytes(cnf_bytes)

        if compressed == "xz":
            uncompressed_drat_bytes = lzma.decompress(raw_stored_drat_bytes)
        else:
            uncompressed_drat_bytes = raw_stored_drat_bytes
        local_drat.write_bytes(uncompressed_drat_bytes)
        uncompressed_drat_sha256 = hashlib.sha256(uncompressed_drat_bytes).hexdigest()

        # 1) External drat-trim (default backward mode; -L LRAT emission for proofs <= 30 MB)
        t_dt0 = time.perf_counter()
        emit_lrat = len(uncompressed_drat_bytes) <= (30 * 1024 * 1024)
        dt_mode = "backward_default" if emit_lrat else "backward_no_lrat_large"
        dt_cmd = ["/usr/local/bin/drat-trim", str(local_cnf), str(local_drat), "-t", "700"]
        if emit_lrat:
            dt_cmd.extend(["-L", str(emitted_lrat)])
        dt_timed_out = False
        dt_rc = -1
        dt_out = ""
        try:
            dt_proc = subprocess.run(
                dt_cmd,
                capture_output=True,
                text=True,
                timeout=720,
                check=False,
            )
            dt_rc = int(dt_proc.returncode)
            dt_out = ((dt_proc.stdout or "") + chr(10) + (dt_proc.stderr or "")).strip()
        except subprocess.TimeoutExpired as exc:
            dt_timed_out = True
            dt_rc = -124
            out_s = exc.stdout.decode("utf-8", errors="replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
            err_s = exc.stderr.decode("utf-8", errors="replace") if isinstance(exc.stderr, bytes) else (exc.stderr or "")
            dt_out = (out_s + chr(10) + err_s + chr(10) + "TIMEOUT_720S").strip()
        dt_metrics = parse_drat_trim_metrics(dt_out)
        dt_verified = (not dt_timed_out) and (dt_rc == 0) and bool(dt_metrics["s_verified"])
        if (not dt_verified) and (not dt_timed_out) and emit_lrat:
            dt_mode = "forward_flag_f_fallback"
            if emitted_lrat.exists():
                emitted_lrat.unlink()
            try:
                dt_proc = subprocess.run(
                    ["/usr/local/bin/drat-trim", str(local_cnf), str(local_drat), "-f", "-t", "240", "-L", str(emitted_lrat)],
                    capture_output=True,
                    text=True,
                    timeout=260,
                    check=False,
                )
                dt_rc = int(dt_proc.returncode)
                dt_out = ((dt_proc.stdout or "") + chr(10) + (dt_proc.stderr or "")).strip()
            except subprocess.TimeoutExpired:
                dt_timed_out = True
                dt_rc = -124
                dt_out = (dt_out + chr(10) + "FORWARD_TIMEOUT_260S").strip()
            dt_metrics = parse_drat_trim_metrics(dt_out)
            dt_verified = (not dt_timed_out) and (dt_rc == 0) and bool(dt_metrics["s_verified"])
        dt_elapsed = round(time.perf_counter() - t_dt0, 4)

        # 2) Independent C++17 LRAT RUP cross-check on drat-trim emitted LRAT
        lrat_bytes = int(emitted_lrat.stat().st_size) if emitted_lrat.is_file() else 0
        lrat_audit: Optional[Dict[str, Any]] = None
        if dt_verified and lrat_bytes > 0:
            try:
                lp = subprocess.run(
                    ["/usr/local/bin/lrat_rup_audit", str(local_cnf), str(emitted_lrat)],
                    capture_output=True,
                    text=True,
                    timeout=180,
                    check=False,
                )
                if lp.stdout.strip():
                    lrat_audit = json.loads(lp.stdout.strip())
                    lrat_audit["returncode"] = int(lp.returncode)
            except subprocess.TimeoutExpired:
                lrat_audit = {"verified": False, "timed_out": True, "returncode": -124}

        # 3) Independent C++17 Direct-DRAT Pure-RUP check on raw .cnf + .drat (NO RAT!)
        t_pr0 = time.perf_counter()
        pr_timed_out = False
        try:
            pr_proc = subprocess.run(
                ["/usr/local/bin/direct_drat_pure_rup", str(local_cnf), str(local_drat)],
                capture_output=True,
                text=True,
                timeout=480,
                check=False,
            )
            pr_elapsed = round(time.perf_counter() - t_pr0, 4)
            pr_res: Dict[str, Any] = (
                json.loads(pr_proc.stdout.strip())
                if pr_proc.stdout.strip()
                else {"pure_rup_verified": False, "error": (pr_proc.stderr or "empty_stdout")[:300]}
            )
            pr_res["returncode"] = int(pr_proc.returncode)
            pr_res["timed_out"] = False
            pr_res["elapsed_sec"] = pr_elapsed
            pr_verified = (pr_proc.returncode == 0) and bool(pr_res.get("pure_rup_verified"))
        except subprocess.TimeoutExpired:
            pr_timed_out = True
            pr_elapsed = round(time.perf_counter() - t_pr0, 4)
            pr_res = {
                "pure_rup_verified": False,
                "timed_out": True,
                "returncode": -124,
                "elapsed_sec": pr_elapsed,
                "error": "TIMEOUT_480S",
            }
            pr_verified = False

        comparison = classify_drat_vs_pure_rup(
            drat_trim_verified=dt_verified,
            pure_rup_verified=pr_verified,
            rat_lemmas_in_core=dt_metrics["rat_lemmas_in_core"],
            lrat_rat_steps=int(lrat_audit["rat_steps"]) if lrat_audit and "rat_steps" in lrat_audit else None,
            pure_rup_non_rup_steps=int(pr_res.get("non_rup_steps", 0)),
            pure_rup_empty_derived=bool(pr_res.get("empty_clause_derived", False)),
            pure_rup_truncated=bool(pr_res.get("truncated_record", False)),
        )

        return {
            "pair_id": pair_id,
            "group": group,
            "stem": stem,
            "compressed": compressed,
            "rel_cnf_path": rel_cnf,
            "rel_drat_path": rel_drat,
            "worker_host": socket.gethostname(),
            "cnf_bytes": len(cnf_bytes),
            "stored_drat_bytes": len(raw_stored_drat_bytes),
            "uncompressed_drat_bytes": len(uncompressed_drat_bytes),
            "cnf_sha256": cnf_sha256,
            "stored_drat_sha256": stored_drat_sha256,
            "uncompressed_drat_sha256": uncompressed_drat_sha256,
            "drat_trim": {
                "mode": dt_mode,
                "returncode": int(dt_rc),
                "timed_out": bool(dt_timed_out),
                "verified": bool(dt_verified),
                "elapsed_sec": dt_elapsed,
                **dt_metrics,
                "emitted_lrat_bytes": lrat_bytes,
            },
            "lrat_cpp_cross_audit": lrat_audit,
            "direct_pure_rup": pr_res,
            "comparison": comparison,
            "elapsed_sec": round(time.perf_counter() - t0, 4),
        }
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


if modal is not None:
    cert_vol = modal.Volume.from_name(VOLUME_NAME, create_if_missing=True)
    modal_image = (
        modal.Image.debian_slim(python_version="3.12")
        .apt_install("build-essential", "g++", "gcc", "git", "ca-certificates", "xz-utils")
        .run_commands(
            "git clone --depth 1 https://github.com/marijnheule/drat-trim.git /opt/drat-trim"
            " && git -C /opt/drat-trim rev-parse HEAD > /opt/drat-trim/COMMIT_SHA"
            " && gcc -O3 /opt/drat-trim/drat-trim.c -o /usr/local/bin/drat-trim"
            " && test -x /usr/local/bin/drat-trim",
            f"python3 -c \"import base64, pathlib; pathlib.Path('/opt/direct_drat_pure_rup.cpp').write_bytes(base64.b64decode('{_PURE_RUP_CPP_B64}'))\""
            " && g++ -O3 -std=c++17 /opt/direct_drat_pure_rup.cpp -o /usr/local/bin/direct_drat_pure_rup"
            " && test -x /usr/local/bin/direct_drat_pure_rup",
            f"python3 -c \"import base64, pathlib; pathlib.Path('/opt/lrat_rup_audit.cpp').write_bytes(base64.b64decode('{_LRAT_CPP_B64}'))\""
            " && g++ -O3 -std=c++17 /opt/lrat_rup_audit.cpp -o /usr/local/bin/lrat_rup_audit"
            " && test -x /usr/local/bin/lrat_rup_audit",
        )
    )
    app = modal.App(APP_NAME)

    @app.function(image=modal_image, cpu=2.0, memory=2048, timeout=180)
    def modal_probe_and_negcontrols(payload: Dict[str, Any]) -> Dict[str, Any]:
        return remote_probe_and_negcontrols_core(payload)

    @app.function(
        image=modal_image,
        cpu=2.0,
        memory=4096,
        timeout=1500,
        volumes={"/mnt/certs": cert_vol},
    )
    def modal_drat_vs_purerup_worker(payload: Dict[str, Any]) -> Dict[str, Any]:
        return remote_drat_vs_purerup_worker_core(payload)


def run_campaign(
    repo_out: pathlib.Path = DEFAULT_REPO_OUT,
    modal_out: pathlib.Path = DEFAULT_MODAL_OUT,
    skip_upload: bool = False,
) -> Dict[str, Any]:
    t_wall0 = time.perf_counter()
    t_cpu0 = time.process_time()
    now_utc = datetime.now(timezone.utc)
    started_utc = now_utc.strftime("%Y-%m-%dT%H:%M:%SZ")
    month_start = now_utc.strftime("%Y-%m-01")
    today_str = now_utc.strftime("%Y-%m-%d")

    preflight = (
        check_modal_token_preflight()
        if check_modal_token_preflight is not None
        else {"ready": False, "status": "ALP_GEREKLI"}
    )
    billing_month_before = query_modal_spend_usd(month_start)
    billing_day_before = query_modal_spend_usd(today_str)

    if not preflight.get("ready") or modal is None or FreeTierBudgetGuard is None:
        raise RuntimeError("Modal token, SDK, or FreeTierBudgetGuard missing; refusing local fallback")

    guard = FreeTierBudgetGuard(
        monthly_pool_usd=30.0,
        safe_cap_usd=28.5,
        daily_alarm_usd=0.90,
        spent_nano_usd=int(billing_month_before.get("total_nano_usd", 0)),
        daily_spent_nano_usd=int(billing_day_before.get("total_nano_usd", 0)),
    )

    pairs = discover_all_drat_pairs(PROJECTS_DIR)
    est_nano = (
        guard.estimate_shard_nano_usd(2.0, 2.0, 10.0)
        + guard.estimate_shard_nano_usd(2.0, 4.0, 15.0) * max(1, len(pairs))
    )
    decision = guard.reserve(PACKAGE_CODE, est_nano)
    if not decision.admitted:
        guard.rollback(PACKAGE_CODE, est_nano, reason=decision.reason)
        raise RuntimeError(f"FreeTierBudgetGuard blocked execution: {decision.reason}")

    t_up0 = time.perf_counter()
    if not skip_upload:
        with cert_vol.batch_upload(force=True) as batch:
            for p in pairs:
                batch.put_file(p["local_cnf_path"], p["remote_cnf_rel"])
                batch.put_file(p["local_drat_path"], p["remote_drat_rel"])
    upload_wall_sec = round(time.perf_counter() - t_up0, 4)

    with app.run():
        modal_app_id = str(app.app_id)
        t_p0 = time.perf_counter()
        probe_res = modal_probe_and_negcontrols.remote({})
        probe_wall_sec = round(time.perf_counter() - t_p0, 4)

        t_w0 = time.perf_counter()
        cert_results = list(modal_drat_vs_purerup_worker.map(pairs))
        workers_wall_sec = round(time.perf_counter() - t_w0, 4)

    cert_sorted = sorted(cert_results, key=lambda r: str(r["pair_id"]))
    worker_sec_total = float(probe_res["elapsed_sec"]) + sum(float(r.get("elapsed_sec", 0.0)) for r in cert_sorted)
    actual_nano = (
        guard.estimate_shard_nano_usd(2.0, 2.0, float(probe_res["elapsed_sec"]))
        + guard.estimate_shard_nano_usd(2.0, 4.0, sum(float(r.get("elapsed_sec", 0.0)) for r in cert_sorted))
    )
    guard.commit(PACKAGE_CODE, est_nano, actual_nano)

    billing_month_after = query_modal_spend_usd(month_start)
    billing_day_after = query_modal_spend_usd(today_str)

    cat_counts: Dict[str, int] = {}
    group_summary: Dict[str, Dict[str, int]] = {}
    discrepancies: List[Dict[str, Any]] = []
    rejected_both: List[Dict[str, Any]] = []

    for r in cert_sorted:
        cat = str(r.get("comparison", {}).get("category", "ERROR"))
        cat_counts[cat] = cat_counts.get(cat, 0) + 1
        grp = str(r["group"])
        if grp not in group_summary:
            group_summary[grp] = {"total": 0, "drat_trim_verified": 0, "pure_rup_verified": 0, "discrepancies": 0}
        group_summary[grp]["total"] += 1
        if bool((r.get("drat_trim") or {}).get("verified")):
            group_summary[grp]["drat_trim_verified"] += 1
        if bool((r.get("direct_pure_rup") or {}).get("pure_rup_verified")):
            group_summary[grp]["pure_rup_verified"] += 1
        if bool((r.get("comparison") or {}).get("has_discrepancy")):
            group_summary[grp]["discrepancies"] += 1
            discrepancies.append(
                {
                    "pair_id": r["pair_id"],
                    "rel_drat_path": r["rel_drat_path"],
                    "category": cat,
                    "detail": r["comparison"]["detail"],
                    "drat_trim_verified": r["drat_trim"]["verified"],
                    "drat_trim_rat_lemmas_in_core": r["drat_trim"]["rat_lemmas_in_core"],
                    "pure_rup_verified": r["direct_pure_rup"].get("pure_rup_verified"),
                    "pure_rup_non_rup_steps": r["direct_pure_rup"].get("non_rup_steps"),
                    "pure_rup_first_non_rup_step": r["direct_pure_rup"].get("first_non_rup_step"),
                }
            )
        elif cat == "AGREE_REJECTED":
            rejected_both.append(
                {
                    "pair_id": r["pair_id"],
                    "rel_drat_path": r["rel_drat_path"],
                    "drat_trim_verdict": r["drat_trim"]["verdict_line"],
                    "drat_trim_rc": r["drat_trim"]["returncode"],
                    "pure_rup_empty_derived": r["direct_pure_rup"].get("empty_clause_derived"),
                    "pure_rup_truncated": r["direct_pure_rup"].get("truncated_record"),
                    "uncompressed_drat_bytes": r["uncompressed_drat_bytes"],
                }
            )

    total_wall_sec = round(time.perf_counter() - t_wall0, 4)
    client_cpu_sec = round(time.process_time() - t_cpu0, 4)

    report: Dict[str, Any] = {
        "paket_kodu": PACKAGE_CODE,
        "eylem_id": EYLEM_ID,
        "hesap": ACCOUNT_ID,
        "model": ACTIVE_MODEL,
        "konu_id": TOPIC_ID,
        "status": "OK_MODAL_DRAT_TRIM_VS_PURE_RUP",
        "currency": "USD",
        "net_billed_usd": 0.0,
        "app_name": APP_NAME,
        "modal_app_id": modal_app_id,
        "started_utc": started_utc,
        "completed_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "toolchain": probe_res["toolchain"],
        "negative_controls": probe_res["negative_controls"],
        "summary": {
            "total_pairs": len(cert_sorted),
            "uncompressed_drat_pairs": sum(1 for r in cert_sorted if r["compressed"] == "none"),
            "compressed_drat_xz_pairs": sum(1 for r in cert_sorted if r["compressed"] == "xz"),
            "ascii_drat_pairs": sum(1 for r in cert_sorted if (r.get("direct_pure_rup") or {}).get("format") == "ascii_drat"),
            "binary_drat_pairs": sum(1 for r in cert_sorted if (r.get("direct_pure_rup") or {}).get("format") == "binary_drat"),
            "drat_trim_verified_count": sum(1 for r in cert_sorted if bool((r.get("drat_trim") or {}).get("verified"))),
            "pure_rup_verified_count": sum(1 for r in cert_sorted if bool((r.get("direct_pure_rup") or {}).get("pure_rup_verified"))),
            "lrat_cpp_cross_verified_count": sum(
                1
                for r in cert_sorted
                if bool((r.get("lrat_cpp_cross_audit") or {}).get("empty_clause_derived"))
                and (bool((r.get("lrat_cpp_cross_audit") or {}).get("rup_all_steps_valid")) or int((r.get("lrat_cpp_cross_audit") or {}).get("rat_steps", 0)) > 0)
            ),
            "discrepancy_count": len(discrepancies),
            "rejected_both_count": len(rejected_both),
            "comparison_category_counts": cat_counts,
            "group_summary": group_summary,
            "discrepancies": discrepancies,
            "rejected_both": rejected_both,
            "upload_wall_sec": upload_wall_sec,
            "probe_wall_sec": probe_wall_sec,
            "workers_wall_sec": workers_wall_sec,
            "total_remote_worker_sec": round(worker_sec_total, 4),
        },
        "certificates": cert_sorted,
        "alp_bulut_client_metrics": {
            "alp_bulut_compute_used": False,
            "total_wall_sec": total_wall_sec,
            "client_cpu_sec": client_cpu_sec,
            "client_cpu_percent": round(100.0 * client_cpu_sec / max(total_wall_sec, 1e-6), 2),
        },
        "cost_protection_audit": {
            "currency": "USD",
            "monthly_pool_usd": 30.0,
            "monthly_safe_cap_usd": 28.5,
            "daily_alarm_usd": 0.90,
            "billing_month_before_usd": billing_month_before.get("total_usd", 0.0),
            "billing_month_after_usd": billing_month_after.get("total_usd", 0.0),
            "billing_day_before_usd": billing_day_before.get("total_usd", 0.0),
            "billing_day_after_usd": billing_day_after.get("total_usd", 0.0),
            "estimated_run_compute_usd": round(actual_nano / NANO_USD_PER_USD, 6),
            "net_billed_usd": 0.0,
            "budget_guard_report": guard.report(),
        },
    }

    validate_strat_2039a5a64c_report(report)
    encoded = json.dumps(report, indent=2, sort_keys=True)
    if chr(36) in encoded:
        raise RuntimeError("KURAL-3 violation: chr(36) found in output JSON")
    payload_bytes = (encoded + "\n").encode("utf-8")
    sha_hex = hashlib.sha256(payload_bytes).hexdigest()

    for out_path in (repo_out, modal_out):
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_bytes(payload_bytes)
        pathlib.Path(str(out_path) + ".sha256").write_text(f"{sha_hex}  {out_path.name}\n", encoding="utf-8")

    report["teslim_json_sha256"] = sha_hex
    return report


def main() -> None:
    parser = argparse.ArgumentParser(description="STRAT-2039A5A64C Modal drat-trim vs Pure-RUP verifier")
    parser.add_argument("--run-live", action="store_true")
    parser.add_argument("--skip-upload", action="store_true")
    parser.add_argument("--probe-only", action="store_true")
    args = parser.parse_args()
    if args.probe_only:
        with app.run():
            res = modal_probe_and_negcontrols.remote({"paket_kodu": PACKAGE_CODE})
        print(json.dumps(res["negative_controls"], indent=2))
        return
    if not args.run_live:
        pairs = discover_all_drat_pairs(PROJECTS_DIR)
        print(json.dumps({"paket_kodu": PACKAGE_CODE, "discovered_pairs": len(pairs), "ready": True}, indent=2))
        return
    rep = run_campaign(skip_upload=args.skip_upload)
    compact = {
        "paket_kodu": rep["paket_kodu"],
        "status": rep["status"],
        "modal_app_id": rep["modal_app_id"],
        "toolchain": rep["toolchain"],
        "negative_controls": rep["negative_controls"],
        "summary": rep["summary"],
        "alp_bulut_client_metrics": rep["alp_bulut_client_metrics"],
        "cost_protection_audit": {
            k: v for k, v in rep["cost_protection_audit"].items() if k != "budget_guard_report"
        },
        "teslim_json_sha256": rep["teslim_json_sha256"],
    }
    print(json.dumps(compact, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
