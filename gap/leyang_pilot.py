#!/usr/bin/env python3
"""Lee-Yang/Fisher 零点法 pilot（仅用于校准搜索盒/容差，结果不入账）。
Z_3 clock: H = -K Σ cos(2πΔs/3), 等价 q=3 Potts，β_P = (3/2)K，E = 等值键数。
"""
import numpy as np, time

def simulate_hist(L, K, sweeps, burn, seed):
    rng = np.random.default_rng(seed)
    s = rng.integers(0, 3, size=(L, L))
    mask0 = (np.add.outer(np.arange(L), np.arange(L)) % 2 == 0)
    mask1 = ~mask0
    hist = np.zeros(2 * L * L + 1, dtype=np.int64)
    t0 = time.time()
    for t in range(sweeps + burn):
        for mask in (mask0, mask1):
            prop = (s + 1 + rng.integers(0, 2, size=s.shape)) % 3
            def bond_sum(center):
                return (np.cos(2*np.pi*(np.roll(s,1,0)-center)/3) +
                        np.cos(2*np.pi*(np.roll(s,-1,0)-center)/3) +
                        np.cos(2*np.pi*(np.roll(s,1,1)-center)/3) +
                        np.cos(2*np.pi*(np.roll(s,-1,1)-center)/3))
            dE = bond_sum(s) - bond_sum(prop)
            acc = (dE <= 0) | (rng.random(s.shape) < np.exp(-K * dE))
            s = np.where(mask & acc, prop, s)
        if t >= burn:
            E = int((np.roll(s,1,0) == s).sum() + (np.roll(s,1,1) == s).sum())
            hist[E] += 1
    return hist, time.time() - t0

def zeros_from_hist(hist, beta0, box=((-0.4, 0.4), (0.01, 0.8)), ngrid=(21, 21), maxit=80):
    n = hist.sum()
    E = np.arange(len(hist), dtype=float)
    p = hist / n
    mu = (p * E).sum(); sd = np.sqrt((p * (E - mu)**2).sum())
    keep = (E >= mu - 4.5 * sd) & (E <= mu + 4.5 * sd)
    Ek = E[keep]; pk = p[keep]; pk = pk / pk.sum()
    def M(d):
        w = pk * np.exp(d * Ek)
        return w.sum(), (w * Ek).sum()
    found = []
    for a in np.linspace(box[0][0], box[0][1], ngrid[0]):
        for b in np.linspace(box[1][0], box[1][1], ngrid[1]):
            d = complex(a, b)
            ok = False
            for it in range(maxit):
                f, fp = M(d)
                if abs(f) < 1e-12 or abs(fp) < 1e-300:
                    ok = abs(f) < 1e-8
                    break
                step = f / fp
                d -= step
                if abs(step) < 1e-13:
                    ok = True
                    break
                if abs(d.imag) > 2.0 or abs(d.real) > 1.0:
                    break
            if ok and 1e-4 < d.imag < 1.5 and abs(d.real) < 0.8:
                if all(abs(d - z) > 2e-3 for z in found):
                    found.append(d)
    found.sort(key=lambda z: z.imag)
    return found, (mu, sd)

if __name__ == "__main__":
    L = 8; K0 = 0.6700; beta0 = 1.5 * K0
    hist, dt = simulate_hist(L, K0, 20000, 2000, 20261225 + L)
    print(f"L={L} K0={K0} time={dt:.1f}s n={hist.sum()}  meanE={(hist*np.arange(len(hist))).sum()/hist.sum():.2f}")
    zs, (mu, sd) = zeros_from_hist(hist, beta0)
    print(f"mu={mu:.2f} sd={sd:.2f}")
    for z in zs:
        print(f"  delta_beta = {z.real:+.5f} {z.imag:+.5f}i   K = {K0+2*z.real/3:.5f} {2*z.imag/3:+.5f}i  |z|={abs(z):.4f}  L^1.2*z = {L**1.2*z:.3f}")
