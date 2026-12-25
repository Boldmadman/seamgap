#!/usr/bin/env python3
"""Lee-Yang/Fisher 零点法 pilot v2：多项式求根 + 牛顿精化 + 窗口稳定性检查（不入账）。"""
import numpy as np, time, sys

def simulate_hist(L, K, sweeps, burn, seed, nblocks=10):
    rng = np.random.default_rng(seed)
    s = rng.integers(0, 3, size=(L, L))
    mask0 = (np.add.outer(np.arange(L), np.arange(L)) % 2 == 0)
    mask1 = ~mask0
    nb = 2 * L * L + 1
    hist = np.zeros(nb, dtype=np.int64)
    blocks = np.zeros((nblocks, nb), dtype=np.int64)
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
            b = min((t - burn) * nblocks // sweeps, nblocks - 1)
            blocks[b, E] += 1
    return hist, blocks, time.time() - t0


def poly_zeros(hist, beta0, w_sigma=5.0):
    """在 w = exp(delta_beta) 平面求多项式根；返回 delta_beta 列表（窗口内）。"""
    E = np.arange(len(hist), dtype=float)
    n = hist.sum()
    p = hist / n
    mu = (p * E).sum(); sd = np.sqrt((p * (E - mu)**2).sum())
    keep = (E >= mu - w_sigma * sd) & (E <= mu + w_sigma * sd)
    Ek = E[keep]; pk = p[keep]
    pk = pk / pk.sum()
    # polynomial P(w) = sum_k pk_k w^{E_k - E_min}
    coef = np.zeros(int(Ek[-1] - Ek[0]) + 1)
    idx = (Ek - Ek[0]).astype(int)
    coef[idx] = pk
    coef = coef / np.abs(coef).max()
    roots = np.roots(coef[::-1])  # np.roots 取最高次到常数
    # w 平面根 -> delta = log(w)（只取 |w|>0）
    roots = roots[np.abs(roots) > 0]
    deltas = np.log(roots.astype(complex))
    # 归一化到主值附近：取 Re delta 小的分支
    out = []
    for d in deltas:
        # 每个根有无穷多个 log 分支；只保留 |Re d| 小的
        for k in (-2, -1, 0, 1, 2):
            dd = d + 2j * np.pi * k
            if abs(dd.real) < 0.5 and dd.imag > 1e-9:
                out.append(dd)
    return np.array(out), (mu, sd)


def newton_refine(z, hist, w_sigma=5.0, tol=1e-13, maxit=60):
    E = np.arange(len(hist), dtype=float)
    p = hist / hist.sum()
    mu = (p * E).sum(); sd = np.sqrt((p * (E - mu)**2).sum())
    keep = (E >= mu - w_sigma * sd) & (E <= mu + w_sigma * sd)
    Ek = E[keep]; pk = p[keep]; pk = pk / pk.sum()
    z = complex(z)
    for it in range(maxit):
        w = pk * np.exp(z * Ek)
        f = w.sum(); fp = (w * Ek).sum()
        if abs(fp) < 1e-300:
            return None, it
        step = f / fp
        z = z - step
        if abs(step) < tol:
            return z, it
        if abs(z.imag) > 3 or abs(z.real) > 1.0:
            return None, it
    return None, maxit


def run_L(L, K0=0.6700349, sweeps=None, burn=3000, seed=None):
    if sweeps is None:
        sweeps = {8: 30000, 12: 30000, 16: 20000, 24: 12000, 32: 8000}[L]
    seed = (20261225 + 300 + L) if seed is None else seed
    hist, blocks, dt = simulate_hist(L, K0, sweeps, burn, seed)
    E = np.arange(len(hist))
    mu = (hist * E).sum() / hist.sum()
    sd = np.sqrt((hist * (E - mu)**2).sum() / hist.sum())
    print(f"[L={L}] sim {dt:.1f}s sweeps={sweeps} meanE={mu:.2f} sd={sd:.2f}", flush=True)
    beta0 = 1.5 * K0
    scale = L ** (-1.2)
    for w in (4.0, 5.0, 6.0):
        zs, _ = poly_zeros(hist, beta0, w_sigma=w)
        # 过滤物理区：|delta|*L^{1.2} < 12
        cand = [z for z in zs if abs(z) < 12 * scale]
        cand.sort(key=lambda z: z.imag)
        # 牛顿精化（用同一窗口）
        refined = []
        for z in cand:
            zz, it = newton_refine(z, hist, w_sigma=w)
            if zz is not None and zz.imag > 1e-6 and abs(zz) < 12 * scale:
                if all(abs(zz - r) > 1e-5 for r in refined):
                    refined.append(zz)
        refined.sort(key=lambda z: z.imag)
        print(f"  w={w}: poly roots in box={len(cand)} refined={len(refined)}", flush=True)
        for z in refined[:6]:
            print(f"    db={z.real:+.6f}{z.imag:+.6f}i  K={K0+2*z.real/3:.5f}{2*z.imag/3:+.5f}i  z*L^1.2={z*L**1.2:.3f}", flush=True)
    return hist, blocks


if __name__ == "__main__":
    Ls = [int(x) for x in sys.argv[1].split(",")] if len(sys.argv) > 1 else [8, 12]
    for L in Ls:
        run_L(L)
