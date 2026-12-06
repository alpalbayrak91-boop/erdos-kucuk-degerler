import math
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "tools"))
from erdos_1148_weaker_verifier import (
    construct_erdos_1148_weaker_witness,
    is_strict_erdos_1148,
    verify_range_weaker,
)


def test_g1_zero_dollar_and_exact_witnesses():
    src = (pathlib.Path(__file__).resolve().parents[1] / "tools" / "erdos_1148_weaker_verifier.py").read_text(encoding="utf-8")
    assert chr(36) not in src
    for n in [0, 1, 2, 3, 4, 5, 6563, 10000, 99999]:
        x, y, z = construct_erdos_1148_weaker_witness(n)
        assert x * x + y * y - z * z == n
        bound = n + 2.0 * math.sqrt(n)
        assert x * x <= bound + 1e-12
        assert y * y <= bound + 1e-12
        assert z * z <= bound + 1e-12


def test_weaker_100k_all_pass():
    res = verify_range_weaker(0, 100000)
    assert res["checked"] == 100001
    assert res["failures"] == 0


def test_strict_6563_counterexample():
    assert is_strict_erdos_1148(6563) is False
    assert is_strict_erdos_1148(6564) is True
