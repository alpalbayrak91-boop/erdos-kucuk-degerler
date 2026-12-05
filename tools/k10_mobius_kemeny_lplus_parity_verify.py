"""KONU-10 (FLEX-202612051917-336BE6): 3rd-Paradigm Reduced-Minor L^+ Trace
and Parity-Factored Reduction Verifier for Mobius Ladder M_{2n} vs Prism Y_n.

Independent of both (L + J)^(-1) and MFPT linear systems:
For a 3-regular connected graph on N vertices, K(G) = 3 * tr(L^+), where
tr(L^+) = tr(M^{-1}) - (1/N) * 1^T M^{-1} 1 for the (N-1)x(N-1) reduced minor M = L[1:, 1:].
"""
from fractions import Fraction


def kemeny_via_laplacian_pseudoinverse(L):
    N = len(L)
    m = N - 1
    aug = [
        [Fraction(L[i + 1][j + 1]) for j in range(m)]
        + [Fraction(1 if i == j else 0) for j in range(m)]
        for i in range(m)
    ]
    for col in range(m):
        piv = next(r for r in range(col, m) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(m):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [aug[r][c] - f * aug[col][c] for c in range(2 * m)]
    Minv = [row[m:] for row in aug]
    tr_M = sum(Minv[i][i] for i in range(m))
    sum_M = sum(Minv[i][j] for i in range(m) for j in range(m))
    return Fraction(3, 1) * (tr_M - sum_M / Fraction(N))


def laplacian_mobius(n):
    N = 2 * n
    L = [[0] * N for _ in range(N)]
    for i in range(N):
        L[i][i] = 3
        for nb in ((i - 1) % N, (i + 1) % N, (i + n) % N):
            L[i][nb] = -1
    return L


def laplacian_prism(n):
    N = 2 * n
    L = [[0] * N for _ in range(N)]
    for i in range(n):
        for layer in (0, n):
            u = layer + i
            L[u][u] = 3
            L[u][layer + (i - 1) % n] = -1
            L[u][layer + (i + 1) % n] = -1
            L[u][(n - layer) + i] = -1
    return L


def cheb_TU(k):
    t, u = 1, 0
    for _ in range(k):
        t, u = 2 * t + 3 * u, t + 2 * u
    return t, u


def K_mobius_closed(n):
    t, u = cheb_TU(n)
    return Fraction(n * n - 1, 4) + Fraction(3 * n * u, 2 * (t + 1))


def K_prism_closed(n):
    t, u = cheb_TU(n)
    return Fraction(n * n - 1, 4) + Fraction(3 * n * u, 2 * (t - 1))


def K_mobius_parity(n):
    if n % 2 == 0:
        m = n // 2
        tm, um = cheb_TU(m)
        return Fraction(4 * m * m - 1, 4) + Fraction(3 * m * um, tm)
    m = (n - 1) // 2
    _, um1 = cheb_TU(m + 1)
    _, um0 = cheb_TU(m)
    return Fraction(m * (m + 1), 1) + Fraction((2 * m + 1) * (um1 + um0), 2 * (um1 - um0))


def main():
    for n in range(3, 13):
        km_lplus = kemeny_via_laplacian_pseudoinverse(laplacian_mobius(n))
        kp_lplus = kemeny_via_laplacian_pseudoinverse(laplacian_prism(n))
        km_c = K_mobius_closed(n)
        kp_c = K_prism_closed(n)
        km_p = K_mobius_parity(n)
        _, un = cheb_TU(n)
        assert km_lplus == km_c == km_p, f"Mobius mismatch at n={n}"
        assert kp_lplus == kp_c, f"Prism mismatch at n={n}"
        assert km_lplus - kp_lplus == Fraction(-n, un), f"Gap mismatch at n={n}"

    nums, dens = [], []
    for n in range(3, 31):
        km_c = K_mobius_closed(n)
        km_p = K_mobius_parity(n)
        assert km_c == km_p
        nums.append(km_c.numerator)
        dens.append(km_c.denominator)

    expected_nums = [
        9, 201, 227, 725, 1481, 8799, 945, 24189, 45139,
        249353, 226987, 613857, 365787, 5841279, 5148017,
        13530929, 23584139, 122730633,
    ]
    expected_dens = [
        2, 28, 22, 52, 82, 388, 34, 724, 1142,
        5404, 4262, 10084, 5302, 75268, 59362,
        140452, 221542, 1048348,
    ]
    assert nums[:18] == expected_nums
    assert dens[:18] == expected_dens
    print("ALL_CHECKS_PASSED")
    print("nums_21_25:", nums[18:23])
    print("dens_21_25:", dens[18:23])


if __name__ == "__main__":
    main()
