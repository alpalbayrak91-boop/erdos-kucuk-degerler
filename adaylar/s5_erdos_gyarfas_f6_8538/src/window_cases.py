#!/usr/bin/python3
"""Finite case check behind the window lemma (Lemma 4 of the paper).

A base cycle of length l carries t copies of H7 and l - t copies of H15; a7 (a15) of the H7 (H15) vertices have
their u-edge on the cycle.  The lifted cycle lengths are exactly the integers from
    W = 3*a7 + 4*(t - a7) + 4*a15 + 6*(l - t - a15)      to      M = 7*t + 15*(l - t).
The cycle is admissible for the target 2^k if no power of two 4, 8, ..., 2^k lies in [W, M].
The script lists all admissible configurations with W <= 2^k, i.e. the exceptions to "admissible iff W >= 2^k + 1".
Expected output: none for k = 5; for k = 6 only l = 9, t = 9 (all H7), W in {33, 34, 35, 36}, M = 63.
Cycles of length l >= 22 have W >= 3*l >= 66, so the range of l below is more than enough.
"""
def exceptions(k, lmax=40):
    powers = [2 ** m for m in range(2, k + 1)]
    out = set()
    for l in range(3, lmax + 1):
        for t in range(l + 1):
            M = 7 * t + 15 * (l - t)
            for a7 in range(t + 1):
                for a15 in range(l - t + 1):
                    W = 3 * a7 + 4 * (t - a7) + 4 * a15 + 6 * (l - t - a15)
                    if W <= 2 ** k and not any(W <= q <= M for q in powers):
                        out.add((l, t, W, M))
    return sorted(out)

if __name__ == '__main__':
    for k in (5, 6):
        ex = exceptions(k)
        print(f'k={k}: admissible configurations (length, #H7, W, M) with W <= {2 ** k}: {ex}')
    assert exceptions(5) == []
    assert exceptions(6) == [(9, 9, w, 63) for w in (33, 34, 35, 36)]
    print('OK')
