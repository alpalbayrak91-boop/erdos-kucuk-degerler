#!/usr/bin/env python3
"""COI=0 Independent Verifier for IS-BLG-9EEBCE31 (BLG-9EEBCE31 / arXiv:2612.01587v1).

Independently implements the Tuccio, Seoane & Sole (2026) host-parasite complexity
ODE model under both exponential and hyperbolic defense curves and tests:
1. Linear metabolic cost (alpha=1): weak-defense monotonicity & cost-independence.
2. Convex metabolic cost (alpha=2): refutation of weak-defense monotonicity & cost-independence.
3. Specialist vs generalist parasite diversity scaling across M = 10, 20, 50, 80.
"""
import math

def rk4_step(f, y, dt):
    k1 = f(y)
    k2 = f([yi + 0.5*dt*k1i for yi, k1i in zip(y, k1)])
    k3 = f([yi + 0.5*dt*k2i for yi, k2i in zip(y, k2)])
    k4 = f([yi + dt*k3i for yi, k3i in zip(y, k3)])
    return [max(0.0, yi + (dt/6.0)*(k1i + 2*k2i + 2*k3i + k4i))
            for yi, k1i, k2i, k3i, k4i in zip(y, k1, k2, k3, k4)]

def run_model(M=10, beta0=3.0, s=0.25, c_rate=0.04, alpha=1.0, defense='exp',
              specialist=False, mu=1e-3, gamma=0.5, K=1.0, r0=1.0, dt=0.05, steps=15000):
    r = [max(0.0, r0 - c_rate * (i ** alpha)) for i in range(M)]
    if defense == 'exp':
        beta = [beta0 * math.exp(-s * i) for i in range(M)]
    else:
        beta = [beta0 / (1.0 + s * i) for i in range(M)]

    if not specialist:
        def f(y):
            H, P = y[:M], y[M]
            totH = sum(H)
            dH = [0.0]*M
            for i in range(M):
                mut = 0.0
                if i > 0: mut += mu * (H[i-1] - H[i])
                if i < M - 1: mut += mu * (H[i+1] - H[i])
                dH[i] = r[i] * H[i] * (1.0 - totH / K) - beta[i] * H[i] * P + mut
            dP = P * (sum(beta[i] * H[i] for i in range(M)) - gamma)
            return dH + [dP]
        y = [0.0]*(M+1); y[0] = 0.5; y[M] = 0.1
    else:
        def f(y):
            H, P = y[:M], y[M:]
            totH = sum(H)
            dH = [0.0]*M; dP = [0.0]*M
            for i in range(M):
                mut = 0.0
                if i > 0: mut += mu * (H[i-1] - H[i])
                if i < M - 1: mut += mu * (H[i+1] - H[i])
                dH[i] = r[i] * H[i] * (1.0 - totH / K) - beta[i] * H[i] * P[i] + mut
                dP[i] = P[i] * (beta[i] * H[i] - gamma)
            return dH + dP
        y = [0.5/M]*M + [0.1/M]*M

    for _ in range(steps):
        y = rk4_step(f, y, dt)
    H = y[:M]
    totH = sum(H)
    p = [h / totH if totH > 1e-12 else 0.0 for h in H]
    mc = sum(i * p[i] for i in range(M))
    sh = -sum(pi * math.log(pi) for pi in p if pi > 1e-12)
    return mc, math.exp(sh), totH

def main():
    # 1. Linear vs Convex cost-independence
    lin_c = [run_model(M=10, beta0=3.0, s=0.25, c_rate=c, alpha=1.0, steps=15000)[0]
             for c in [0.01, 0.02, 0.04, 0.06]]
    cvx_c = [run_model(M=10, beta0=3.0, s=0.25, c_rate=c, alpha=2.0, steps=15000)[0]
             for c in [0.01, 0.02, 0.04, 0.06]]
    lin_drift = (max(lin_c) - min(lin_c)) / max(lin_c)
    cvx_drift = (max(cvx_c) - min(cvx_c)) / max(cvx_c)
    assert lin_drift < 0.05 and cvx_drift > 0.50
    print(f'Cost-independence: linear drift={lin_drift:.4f} (CONFIRMED), convex drift={cvx_drift:.4f} (REFUTED)')

    # 2. Linear vs Convex weak-defense monotonicity (above threshold s >= 0.10)
    lin_s = [run_model(M=10, beta0=3.0, s=s, c_rate=0.04, alpha=1.0, steps=15000)[0]
             for s in [0.10, 0.20, 0.30, 0.50, 0.80]]
    cvx_s = [run_model(M=10, beta0=3.0, s=s, c_rate=0.04, alpha=2.0, steps=15000)[0]
             for s in [0.10, 0.20, 0.30, 0.50, 0.80]]
    lin_mono = all(lin_s[i] >= lin_s[i+1] for i in range(len(lin_s)-1))
    cvx_mono = all(cvx_s[i] >= cvx_s[i+1] for i in range(len(cvx_s)-1))
    assert lin_mono and not cvx_mono
    print(f'Weak-defense monotonicity: linear={lin_mono} ({[round(x,3) for x in lin_s]}), '
          f'convex={cvx_mono} ({[round(x,3) for x in cvx_s]})')

    # 3. Specialist vs Generalist diversity ratio scaling with M
    for M in [20, 50, 80]:
        b0, cr, sv = 0.8 * M, 0.5 / M, 2.0 / M
        _, ed_g, _ = run_model(M=M, beta0=b0, s=sv, c_rate=cr, alpha=1.0, specialist=False, mu=1e-4, gamma=0.2, dt=0.02, steps=6000)
        _, ed_s, _ = run_model(M=M, beta0=b0, s=sv, c_rate=cr, alpha=1.0, specialist=True, mu=1e-4, gamma=0.2, dt=0.02, steps=6000)
        print(f'Specialist/Generalist M={M}: Gen={ed_g:.3f}, Spec={ed_s:.3f}, ratio={ed_s/max(ed_g,1e-9):.2f}x')

if __name__ == '__main__':
    main()
