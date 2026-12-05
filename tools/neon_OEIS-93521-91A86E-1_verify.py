"""Independent blind Neon referee verifier for OEIS-93521-91A86E-1.

Sequence: Reduced numerators of Kemeny's constant K(Y_n) for the dihedral prism
Cayley graph Y_n = Cay(D_{2n}, {r, r^-1, s}) ~= C_n [] K_2, for n >= 3.

Three independent exact rational methods (zero external dependencies):
  Method A: Exact hitting-time linear system (I - P_{-0}) h = 1 over Q.
  Method B: Exact fundamental matrix trace K = Tr((I - P + J/N)^{-1}) - 1 over Q.
  Method C: Exact spectral closed-form K(Y_n) = (n^2 - 1)/4 + n*(v_n + 1)/(2*u_n),
            where u_0=0, u_1=1, u_k=4*u_{k-1}-u_{k-2} (A001353) and
            v_0=1, v_1=2, v_k=4*v_{k-1}-v_{k-2} (A001075).

Author: taylanyaylan78 (Neon COI=0 blind referee, package OEIS-KOR-HAKEM-NEON-93521-91A86E)
"""

from fractions import Fraction
import hashlib
import json


def cayley_dihedral_prism(n: int) -> list[list[int]]:
    """Build adjacency list of Cay(D_{2n}, {r, r^-1, s}) for n >= 3."""
    if n < 3:
        raise ValueError("n must be >= 3 for a simple 3-regular dihedral prism")
    adj: list[list[int]] = [[] for _ in range(2 * n)]
    for k in range(n):
        adj[k] = [(k + 1) % n, (k - 1) % n, n + k]
        adj[n + k] = [n + (k - 1) % n, n + (k + 1) % n, k]
    return adj


def solve_linear_exact(A: list[list[Fraction]], b: list[Fraction]) -> list[Fraction]:
    """Exact Gauss-Jordan elimination over Q."""
    m = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(m):
        piv = next((r for r in range(col, m) if M[r][col] != 0), None)
        if piv is None:
            raise ValueError("Singular matrix")
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for j in range(col, m + 1):
            M[col][j] /= pv
        for r in range(m):
            if r != col and M[r][col] != 0:
                factor = M[r][col]
                for j in range(col, m + 1):
                    M[r][j] -= factor * M[col][j]
    return [M[i][m] for i in range(m)]


def kemeny_hitting_times(n: int) -> Fraction:
    """Method A: Expected hitting times to vertex 0 via exact rational linear solve."""
    adj = cayley_dihedral_prism(n)
    N = 2 * n
    m = N - 1
    A = [[Fraction(0) for _ in range(m)] for _ in range(m)]
    b = [Fraction(1) for _ in range(m)]
    for i in range(1, N):
        A[i - 1][i - 1] = Fraction(1)
        for j in adj[i]:
            if j != 0:
                A[i - 1][j - 1] -= Fraction(1, 3)
    h = solve_linear_exact(A, b)
    return sum(h, Fraction(0)) / N


def kemeny_fundamental_trace(n: int) -> Fraction:
    """Method B: Trace of fundamental matrix Z = (I - P + J/N)^{-1} minus 1."""
    adj = cayley_dihedral_prism(n)
    N = 2 * n
    A = [[Fraction(1, N) for _ in range(N)] for _ in range(N)]
    for i in range(N):
        A[i][i] += Fraction(1)
        for j in adj[i]:
            A[i][j] -= Fraction(1, 3)
    e0 = [Fraction(1) if i == 0 else Fraction(0) for i in range(N)]
    x = solve_linear_exact(A, e0)
    return N * x[0] - 1


def kemeny_spectral_closed_form(n: int) -> Fraction:
    """Method C: Exact spectral closed form K(Y_n) = (n^2 - 1)/4 + n*(v_n + 1)/(2*u_n)."""
    u0, u1 = 0, 1
    v0, v1 = 1, 2
    for _ in range(n - 1):
        u0, u1 = u1, 4 * u1 - u0
        v0, v1 = v1, 4 * v1 - v0
    return Fraction(n * n - 1, 4) + Fraction(n * (v1 + 1), 2 * u1)


def main() -> None:
    claimed = [47, 29, 393, 279, 2565, 635, 14731, 27931, 78183, 11997]
    verified_nums: list[int] = []
    verified_dens: list[int] = []
    for idx, n in enumerate(range(3, 13)):
        ka = kemeny_hitting_times(n)
        kb = kemeny_fundamental_trace(n)
        kc = kemeny_spectral_closed_form(n)
        assert ka == kb == kc, f"Method mismatch at n={n}: {ka}, {kb}, {kc}"
        assert ka.numerator == claimed[idx], f"Mismatch at n={n}: {ka.numerator} != {claimed[idx]}"
        verified_nums.append(ka.numerator)
        verified_dens.append(ka.denominator)

    ext_nums = [kemeny_spectral_closed_form(n).numerator for n in range(3, 26)]
    ext_dens = [kemeny_spectral_closed_form(n).denominator for n in range(3, 26)]
    payload = {
        "aday_id": "OEIS-93521-91A86E-1",
        "offset_recommended": 3,
        "verified_n3_to_n12_num": verified_nums,
        "verified_n3_to_n12_den": verified_dens,
        "extended_n3_to_n25_num": ext_nums,
        "extended_n3_to_n25_den": ext_dens,
        "terms_sha256": hashlib.sha256(json.dumps(verified_nums).encode()).hexdigest(),
    }
    print(json.dumps(payload, indent=2))


if __name__ == "__main__":
    main()
