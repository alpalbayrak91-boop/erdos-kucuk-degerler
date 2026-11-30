"""Core reduction for Erdos #642 (e642/CORE_REDUCTION.md): machine checks for n <= 10.

Skipped when gcc or nauty geng is not installed.
"""
import pathlib
import shutil
import subprocess
import tempfile
import unittest

try:
    import pytest  # type: ignore
except ImportError:
    pytest = None  # type: ignore

ROOT = pathlib.Path(__file__).resolve().parents[1]
GENG = shutil.which("nauty-geng") or shutil.which("geng")


def good_graphs(checker: str, geng_args: list[str]) -> list[str]:
    assert GENG is not None
    graphs = subprocess.run([GENG, "-q", *geng_args], capture_output=True, check=True).stdout
    out = subprocess.run([checker], input=graphs, capture_output=True, check=True)
    return out.stdout.decode().split()


class TestE642CoreReduction(unittest.TestCase):
    _tmpdir: tempfile.TemporaryDirectory | None = None
    checker_bin: str = ""

    @classmethod
    def setUpClass(cls) -> None:
        if not (GENG and shutil.which("gcc")):
            raise unittest.SkipTest("needs gcc and nauty geng")
        cls._tmpdir = tempfile.TemporaryDirectory(prefix="e642_core_")
        exe = pathlib.Path(cls._tmpdir.name) / "good_check"
        subprocess.run(["gcc", "-O2", "-o", str(exe), str(ROOT / "e642/core/good_check.c")], check=True)
        cls.checker_bin = str(exe)

    @classmethod
    def tearDownClass(cls) -> None:
        if cls._tmpdir is not None:
            cls._tmpdir.cleanup()

    def test_base_case_n7(self) -> None:
        self.assertEqual(good_graphs(self.checker_bin, ["7", "14:14"]), ["F?~vw"])
        self.assertEqual(good_graphs(self.checker_bin, ["7", "15:15"]), [])

    def test_core_is_empty_n8(self) -> None:
        self.assertEqual(good_graphs(self.checker_bin, ["-d4", "8", "17:17"]), [])

    def test_core_is_empty_n9(self) -> None:
        self.assertEqual(good_graphs(self.checker_bin, ["-d4", "9", "20:20"]), [])

    def test_core_is_empty_n10(self) -> None:
        self.assertEqual(good_graphs(self.checker_bin, ["-d4", "10", "23:23"]), [])

    def test_lemma2_extensions_of_extremal_graph(self) -> None:
        ext = ROOT / "e642/core/extend.py"
        for degree, expected_good in ((3, 1), (4, 0)):
            g6 = subprocess.run(["python3", str(ext), str(degree)], input=b"G?B~v{" + bytes([10]), capture_output=True, check=True).stdout
            good = subprocess.run([self.checker_bin], input=g6, capture_output=True, check=True).stdout.decode().split()
            if degree == 3:
                self.assertEqual(len(good), 1)
            self.assertEqual(len(good) > 0, bool(expected_good))

    def test_unique_good_core_on_11_vertices_is_bad_at_higher_density(self) -> None:
        out = subprocess.run([self.checker_bin], input=b"J?ouPjI{@i?" + bytes([10]), capture_output=True, check=True).stdout
        self.assertEqual(out.decode().split(), ["J?ouPjI{@i?"])


if __name__ == "__main__":
    unittest.main()
