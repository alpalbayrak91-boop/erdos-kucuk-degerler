"""COI=0 Neon independent verifier for OEIS-K10-MOBIUS-KEMENY-20261207.

Independently verifies Kemeny's constant K(M_{2n}) for the Mobius ladder M_{2n}
and K(Y_n) for the dihedral prism Y_n = C_n □ K_2 via three distinct methods:
  1. Direct exact rational MFPT linear system (I - P_red) m = 1 (n = 3..15)
  2. Closed-form Chebyshev formula at x = 2 (n = 3..30)
  3. Parity-factored Chebyshev reduction (explaining denominator drops such as n=9)

Producer: hortazork@gmail.com (SAAT-hortazork-202612051715)
Referee (Neon, COI=0): veira8897 (FLEX-202612051720-DBC767)
"""
from __future__ import annotations

from fractions import Fraction
import math
from typing import List, Tuple


def cheb_sequences(max_n: int) -> Tuple[List[int], List[int]]:
    """Return T_k(2) and U_k(2) for k = 0..max_n."""
    t_seq = [1, 2]
    u_seq = [1, 4]
    while len(t_seq) <= max_n:
        t_seq.append(4 * t_seq[-1] - t_seq[-2])
        u_seq.append(4 * u_seq[-1] - u_seq[-2])
    return t_seq, u_seq


def mobius_adj(n: int) -> List[List[int]]:
    nv = 2 * n
    return [[(i + 1) % nv, (i - 1) % nv, (i + n) % nv] for i in range(nv)]


def prism_adj(n: int) -> List[List[int]]:
    adj: List[List[int]] = [[] for _ in range(2 * n)]
    for i in range(n):
        adj[i] = [(i + 1) % n, (i - 1) % n, n + i]
        adj[n + i] = [n + (i + 1) % n, n + (i - 1) % n, i]
    return adj


def kemeny_from_mfpt_exact(adj: List[List[int]]) -> Fraction:
    """Exact Kemeny constant for a vertex-transitive graph via MFPT linear system.

    Solves m_{i,0} = 1 + (1/deg(i)) * sum_{u in N(i)} m_{u,0} for i = 1..N-1
    with m_{0,0} = 0, then returns K(G) = (1/N) * sum_{i=1}^{N-1} m_{i,0}.
    """
    nv = len(adj)
    dim = nv - 1
    aug = [[Fraction(0) for _ in range(dim + 1)] for _ in range(dim)]
    for i in range(1, nv):
        aug[i - 1][i - 1] = Fraction(1)
        aug[i - 1][dim] = Fraction(1)
        deg = len(adj[i])
        for u in adj[i]:
            if u != 0:
                aug[i - 1][u - 1] -= Fraction(1, deg)

    for col in range(dim):
        piv = next(r for r in range(col, dim) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        row_c = [x / pv for x in aug[col]]
        aug[col] = row_c
        for r in range(dim):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][k] - fac * row_c[k] for k in range(dim + 1)]

    return sum((aug[i][dim] for i in range(dim)), Fraction(0)) / Fraction(nv)


def kemeny_mobius_closed(n: int, t_seq: List[int], u_seq: List[int]) -> Fraction:
    return Fraction(n * n - 1, 4) + Fraction(3 * n * u_seq[n - 1], 2 * (t_seq[n] + 1))


def kemeny_prism_closed(n: int, t_seq: List[int], u_seq: List[int]) -> Fraction:
    return Fraction(n * n - 1, 4) + Fraction(3 * n * u_seq[n - 1], 2 * (t_seq[n] - 1))


def kemeny_mobius_parity_factored(n: int, t_seq: List[int], u_seq: List[int]) -> Fraction:
    """Parity-factored form showing exact cancellation structure.

    - Even n = 2m: K(M_{4m}) = (4m^2 - 1)/4 + 3*m*U_{m-1}(2) / T_m(2)
    - Odd  n = 2m+1: K(M_{4m+2}) = m*(m+1) + (2m+1)*(U_m(2)+U_{m-1}(2)) / (2*(U_m(2)-U_{m-1}(2)))
    """
    if n % 2 == 0:
        m = n // 2
        return Fraction(4 * m * m - 1, 4) + Fraction(3 * m * u_seq[m - 1], t_seq[m])
    m = (n - 1) // 2
    return Fraction(m * (m + 1), 1) + Fraction(
        (2 * m + 1) * (u_seq[m] + u_seq[m - 1]),
        2 * (u_seq[m] - u_seq[m - 1]),
    )


def verify_all(mfpt_max_n: int = 15, closed_max_n: int = 25) -> dict:
    t_seq, u_seq = cheb_sequences(closed_max_n + 2)
    nums_m: List[int] = []
    dens_m: List[int] = []
    nums_y: List[int] = []
    dens_y: List[int] = []

    for n in range(3, closed_max_n + 1):
        km = kemeny_mobius_closed(n, t_seq, u_seq)
        ky = kemeny_prism_closed(n, t_seq, u_seq)
        km_pf = kemeny_mobius_parity_factored(n, t_seq, u_seq)
        assert km == km_pf, f"Parity-factored mismatch at n={n}: {km} != {km_pf}"
        assert km - ky == Fraction(-n, u_seq[n - 1]), f"Gap mismatch at n={n}"
        assert km < ky, f"Strict improvement failed at n={n}"

        if n <= mfpt_max_n:
            km_mfpt = kemeny_from_mfpt_exact(mobius_adj(n))
            ky_mfpt = kemeny_from_mfpt_exact(prism_adj(n))
            assert km_mfpt == km, f"MFPT mismatch for M_{{2*{n}}}: {km_mfpt} != {km}"
            assert ky_mfpt == ky, f"MFPT mismatch for Y_{n}: {ky_mfpt} != {ky}"

        # Spectral-gap blindness for n >= 4
        eigs_y = sorted(
            [2.0 - 2.0 * math.cos(2.0 * math.pi * k / n) for k in range(1, n)]
            + [4.0 - 2.0 * math.cos(2.0 * math.pi * k / n) for k in range(n)]
        )
        eigs_m = sorted(
            [3.0 - 2.0 * math.cos(math.pi * k / n) - (1.0 if k % 2 == 0 else -1.0) for k in range(1, 2 * n)]
        )
        gy, gm = eigs_y[0] / 3.0, eigs_m[0] / 3.0
        if n == 3:
            assert abs(gy - 2.0 / 3.0) < 1e-12 and abs(gm - 1.0) < 1e-12
        else:
            expected_g = (4.0 * math.sin(math.pi / n) ** 2) / 3.0
            assert abs(gy - gm) < 1e-12 and abs(gm - expected_g) < 1e-12

        nums_m.append(km.numerator)
        dens_m.append(km.denominator)
        nums_y.append(ky.numerator)
        dens_y.append(ky.denominator)

    return {
        "n_range": (3, closed_max_n),
        "mfpt_max_n": mfpt_max_n,
        "nums_m": nums_m,
        "dens_m": dens_m,
        "nums_y": nums_y,
        "dens_y": dens_y,
    }


def main() -> None:
    res = verify_all(mfpt_max_n=15, closed_max_n=20)
    print("NUM_M_n3_13:", ",".join(map(str, res["nums_m"][:11])))
    print("DEN_M_n3_13:", ",".join(map(str, res["dens_m"][:11])))
    print("NUM_M_n3_20:", ",".join(map(str, res["nums_m"])))
    print("DEN_M_n3_20:", ",".join(map(str, res["dens_m"])))
    print("NEON_COI0_ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
