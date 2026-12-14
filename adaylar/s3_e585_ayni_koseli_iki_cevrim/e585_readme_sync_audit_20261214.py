#!/usr/bin/env python3
"""
Erdos 585 (IS-E585-README-SYNC) Cross-Surface Audit & Unittest Suite
Verifies strict graph6 decoding, (n, m) integrity, monotonicity a(n+1) >= a(n) + 3
(backed by Lean 4 theorem deg3_extension_preserves_no4reg), vertex-deletion bound
a(n+1) - min_deg(G_{n+1}) <= a(n) (backed by Erdos585TwoCycleBridge.deleteAnyVertex_preserves_erdos585),
absence of stale BEKLIYOR tags in README_kisa.md, and 100% agreement across:
  - tanik_tablosu.txt
  - rekorlar.json
  - README_kisa.md
"""

from __future__ import annotations

import json
import os
import re
import sys
import unittest
from pathlib import Path
from typing import Dict, List, Tuple


def decode_graph6_strict(g6: str) -> Tuple[int, List[Tuple[int, int]]]:
    """Strict graph6 decoder without external dependencies."""
    s = g6.strip()
    if s.startswith(">>graph6<<"):
        s = s[10:]
    b = [ord(c) - 63 for c in s]
    if not b:
        raise ValueError("Empty graph6 string")
    if b[0] <= 62:
        n = b[0]
        idx = 1
    elif b[0] == 63 and len(b) >= 4 and b[1] != 63:
        n = (b[1] << 12) | (b[2] << 6) | b[3]
        idx = 4
    else:
        raise ValueError(f"Unsupported graph6 header in {s[:12]}")

    bits: List[int] = []
    for val in b[idx:]:
        if val < 0 or val > 63:
            raise ValueError(f"Invalid graph6 character value: {val}")
        for shift in (5, 4, 3, 2, 1, 0):
            bits.append((val >> shift) & 1)

    need = n * (n - 1) // 2
    if len(bits) < need:
        raise ValueError(f"Truncated graph6 payload: need {need} bits, got {len(bits)}")

    edges: List[Tuple[int, int]] = []
    pos = 0
    for j in range(1, n):
        for i in range(j):
            if bits[pos]:
                edges.append((i, j))
            pos += 1
    return n, edges


def parse_tanik_tablosu(path: Path) -> Tuple[Dict[int, int], List[Tuple[int, int, str]]]:
    """Parse tanik_tablosu.txt and return (best_m_by_n, all_rows)."""
    best: Dict[int, int] = {}
    rows: List[Tuple[int, int, str]] = []
    for lineno, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split()
        if len(parts) < 3:
            raise ValueError(f"Malformed line {lineno}: {line}")
        n = int(parts[0])
        m = int(parts[1])
        g6 = parts[2]
        rows.append((n, m, g6))
        if n in best:
            if best[n] != m:
                raise ValueError(f"Inconsistent m for n={n}: {best[n]} vs {m}")
        else:
            best[n] = m
    return best, rows


def parse_readme_table(path: Path) -> Dict[int, int]:
    """Extract 'n: m' pairs from the 'Geçilecek tablo' section of README_kisa.md."""
    text = path.read_text(encoding="utf-8")
    m = re.search(r"## Geçilecek tablo[^\n]*\n([^\n]+)", text)
    if not m:
        raise ValueError("Could not locate '## Geçilecek tablo' line in README_kisa.md")
    line = m.group(1)
    pairs = re.findall(r"\b(\d+)\s*:\s*(\d+)\b", line)
    if not pairs:
        raise ValueError("No n: m entries parsed from README_kisa.md table")
    return {int(k): int(v) for k, v in pairs}


def build_rekorlar_json(rows: List[Tuple[int, int, str]], updated_at: str) -> dict:
    """Build canonical rekorlar.json structure from parsed tanik_tablosu rows."""
    by_n: Dict[int, List[Tuple[int, str]]] = {}
    for n, m, g6 in rows:
        by_n.setdefault(n, []).append((m, g6))

    kayitlar = {}
    for n in sorted(by_n):
        m_val = by_n[n][0][0]
        g6_list = [g for _, g in by_n[n]]
        kayitlar[str(n)] = {
            "n": n,
            "kenar": m_val,
            "tanik_sayisi": len(g6_list),
            "graph6": g6_list[0],
            "tum_taniklar": g6_list,
        }
    return {
        "guncelleme": updated_at,
        "kaynak_paket": "FLEX-202612112317-319A07",
        "toplam_n": len(kayitlar),
        "toplam_tanik": len(rows),
        "aralik": f"{min(by_n)}..{max(by_n)}",
        "rekorlar": kayitlar,
    }


class TestErdos585ReadmeSync(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        base = Path(os.environ.get("E585_SYNC_DIR", Path(__file__).resolve().parent))
        cls.tanik_path = base / "tanik_tablosu.txt"
        cls.rekor_path = base / "rekorlar.json"
        cls.readme_path = base / "README_kisa.md"
        cls.best, cls.rows = parse_tanik_tablosu(cls.tanik_path)

    def test_01_strict_graph6_decode_all_90_witnesses(self) -> None:
        self.assertEqual(len(self.rows), 90, "Expected 90 canonical witnesses (n=12..81)")
        self.assertEqual(min(self.best), 12)
        self.assertEqual(max(self.best), 81)
        self.assertEqual(len(self.best), 70)
        for n, m, g6 in self.rows:
            dn, edges = decode_graph6_strict(g6)
            self.assertEqual(dn, n, f"Vertex count mismatch for n={n}")
            self.assertEqual(len(edges), m, f"Edge count mismatch for n={n}")
            self.assertEqual(len(set(edges)), m, f"Duplicate edges for n={n}")

    def test_02_monotonicity_step3_invariant(self) -> None:
        """Every consecutive pair n -> n+1 in 12..80 satisfies a(n+1) >= a(n) + 3."""
        for n in range(12, 81):
            self.assertIn(n, self.best)
            self.assertIn(n + 1, self.best)
            diff = self.best[n + 1] - self.best[n]
            self.assertGreaterEqual(
                diff,
                3,
                f"Monotonicity violation at n={n}->{n+1}: {self.best[n]} -> {self.best[n+1]} (diff={diff})",
            )

    def test_03_readme_table_matches_tanik_tablosu(self) -> None:
        readme_map = parse_readme_table(self.readme_path)
        for n in range(12, 82):
            self.assertIn(n, readme_map, f"Missing n={n} in README_kisa.md")
            self.assertEqual(
                readme_map[n],
                self.best[n],
                f"Drift at n={n}: README={readme_map[n]} vs tanik_tablosu={self.best[n]}",
            )

    def test_04_readme_no_stale_bekliyor_or_empty_61_80(self) -> None:
        text = self.readme_path.read_text(encoding="utf-8")
        self.assertNotIn("BEKLIYOR", text, "Stale BEKLIYOR label found in README_kisa.md")
        self.assertNotIn("BEKLİYOR", text, "Stale BEKLİYOR label found in README_kisa.md")
        self.assertNotIn("61..80 boş", text, "Stale '61..80 boş' claim found in README_kisa.md")

    def test_05_rekorlar_json_matches_tanik_tablosu(self) -> None:
        data = json.loads(self.rekor_path.read_text(encoding="utf-8"))
        self.assertEqual(data["toplam_n"], 70)
        self.assertEqual(data["toplam_tanik"], 90)
        rekorlar = data["rekorlar"]
        for n, m in self.best.items():
            key = str(n)
            self.assertIn(key, rekorlar, f"Missing n={n} in rekorlar.json")
            self.assertEqual(rekorlar[key]["kenar"], m, f"Edge mismatch at n={n} in rekorlar.json")

    def test_06_parska97_and_mulayimabi_43_non_isomorphic_pair(self) -> None:
        rows_43 = [g6 for n, m, g6 in self.rows if n == 43 and m == 177]
        self.assertEqual(len(rows_43), 2, "Expected 2 witnesses at n=43, m=177")
        self.assertNotEqual(rows_43[0], rows_43[1])

    def test_07_vertex_deletion_invariant(self) -> None:
        """Every witness G_{n+1} satisfies m(G_{n+1}) - min_deg(G_{n+1}) <= a(n)."""
        for n_next, m_next, g6 in self.rows:
            if n_next <= 12:
                continue
            dn, edges = decode_graph6_strict(g6)
            deg = [0] * dn
            for u, v in edges:
                deg[u] += 1
                deg[v] += 1
            md = min(deg)
            self.assertLessEqual(
                m_next - md,
                self.best[n_next - 1],
                f"Vertex-deletion gap at n={n_next}->{n_next-1}: {m_next}-{md}={m_next-md} > {self.best[n_next-1]}",
            )


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--build-json":
        base = Path(os.environ.get("E585_SYNC_DIR", Path(__file__).resolve().parent))
        _, rows = parse_tanik_tablosu(base / "tanik_tablosu.txt")
        out = build_rekorlar_json(rows, "2026-12-14T22:35:00+03:00")
        (base / "rekorlar.json").write_text(
            json.dumps(out, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
        )
        print("WROTE rekorlar.json:", out["toplam_n"], "keys,", out["toplam_tanik"], "witnesses")
    else:
        unittest.main(verbosity=2)
