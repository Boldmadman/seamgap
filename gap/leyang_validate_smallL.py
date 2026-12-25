#!/usr/bin/env python3
"""L=4,5 精确配分函数（转移矩阵 + FFT 系数）零点 vs 直方图 WHAM 管线零点。"""
import itertools, time
import numpy as np
from leyang_lib import sw_hist, wham_density, window_bounds, find_zeros

def exact_energy_dist(L):
    states = np.array(list(itertools.product(range(3), repeat=L)), dtype=np.int8)
    H = (states == np.roll(states, -1, axis=1)).sum(axis=1).astype(np.float64)
    V = (states[:, None, :] == states[None, :, :]).sum(axis=2).astype(np.float64)
    A = V + 0.5 * (H[:, None] + H[None, :])
    M = 2 * L * L + 1
    Zs = np.empty(M, dtype=complex)
    for k in range(M):
        beta = 2j * np.pi * k / M
        T = np.exp(beta * A)
        w = np.linalg.eigvals(T)
        Zs[k] = np.sum(w ** L)
    nE = np.real(np.fft.fft(Zs) / M)
    return nE

def exact_zeros(nE, beta_c, box=(1.0, 3.0)):
    coef = nE.copy()
    # 只用系数 > 0 的完整多项式（L≤5 时 FFT 系数足够精确）
    nz = np.nonzero(np.abs(coef) > 1e-6 * np.abs(coef).max())[0]
    c = coef[nz[0]:nz[-1] + 1]
    roots = np.roots(c[::-1])
    roots = roots[np.abs(roots) > 0]
    betas = np.log(roots.astype(complex))
    out = []
    for b in betas:
        for k in (-2, -1, 0, 1, 2):
            bb = b + 2j * np.pi * k
            if 1e-8 < bb.imag < box[1] and abs(bb.real - beta_c) < box[0]:
                out.append(bb)
    out.sort(key=lambda z: z.imag)
    return out

if __name__ == "__main__":
    beta_c = np.log(1 + np.sqrt(3)); K_c = beta_c * 2 / 3
    for L in (4, 5):
        nE = exact_energy_dist(L)
        print(f"=== L={L} nE: min={nE.min():.4f} max={nE.max():.3e} sum={nE.sum():.3e} (3^L²={3**(L*L):.3e})", flush=True)
        ez = exact_zeros(nE, beta_c)
        print(f"精确零点（前 6）：", flush=True)
        for z in ez[:6]:
            d = z - beta_c
            print(f"  δβ={d.real:+.6f}{d.imag:+.6f}i  δ*L^1.2={d*L**1.2:.4f}", flush=True)
        # 直方图管线
        sigma = 12.5 * (L / 8) ** 1.2
        dK = (2 / 3) / sigma
        Ks = [float(np.round(K_c + j * dK, 6)) for j in range(-2, 3)]
        sweeps = 40000; burn = 1000
        hists = []; Ns = []; betas = []
        t0 = time.time()
        for j, K in enumerate(Ks):
            h, bl = sw_hist(L, K, sweeps, burn, seed=20261225 + 500 + 10 * L + j, nblocks=10)
            hists.append(h); Ns.append(h.sum()); betas.append(1.5 * K)
        lo, hi, mu, sd = window_bounds(hists, 4.5)
        p, E, info = wham_density(betas, hists, Ns, lo, hi)
        scale_hint = 12 * L ** (-1.2)
        zs, nc = find_zeros(p, E, scale_hint=scale_hint, box=scale_hint)
        print(f"管线零点（K={[round(k,4) for k in Ks]}，{time.time()-t0:.0f}s，候选 {nc}）：", flush=True)
        for z in zs[:6]:
            d = z - beta_c
            print(f"  δβ={d.real:+.6f}{d.imag:+.6f}i  δ*L^1.2={d*L**1.2:.4f}", flush=True)
