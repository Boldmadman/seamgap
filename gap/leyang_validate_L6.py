#!/usr/bin/env python3
"""L=6 校验：精确 Z(β)=Tr(T^L)（矩阵幂）零点 vs 直方图 WHAM 管线零点。"""
import itertools, time, sys
import numpy as np
from leyang_lib import sw_hist, wham_density, window_bounds, find_zeros

L = 6
states = np.array(list(itertools.product(range(3), repeat=L)), dtype=np.int8)
H = (states == np.roll(states, -1, axis=1)).sum(axis=1).astype(np.float64)
V = (states[:, None, :] == states[None, :, :]).sum(axis=2).astype(np.float64)
A = V + 0.5 * (H[:, None] + H[None, :])
n_state = len(states)

def exact_Z(beta):
    T = np.exp(beta * A)
    Tp = np.linalg.matrix_power(T, L - 1)
    Z = np.trace(Tp @ T)
    Tp2 = np.linalg.matrix_power(T, L - 1)
    dT = A * T
    dZ = L * np.trace(Tp2 @ dT)
    return Z, dZ

def exact_newton(z0, tol=1e-12, maxit=40):
    z = complex(z0)
    for it in range(maxit):
        Z, dZ = exact_Z(z)
        step = Z / dZ
        z = z - step
        if abs(step) < tol:
            return z, it
        if abs(z.imag) > 3:
            return None, it
    return None, maxit

if __name__ == "__main__":
    beta_c = np.log(1 + np.sqrt(3)); K_c = beta_c * 2 / 3
    print(f"K_c={K_c:.6f}")
    # 1) 精确零点：从粗网格/先验出发
    t0 = time.time()
    # 用转移矩阵 Z 的 winding 粗定位不行，直接对若干起点牛顿
    seeds = []
    for im in (0.2, 0.35, 0.5, 0.65, 0.8, 1.0, 1.2):
        for re in (-0.4, -0.25, -0.1, 0.0):
            seeds.append(complex(beta_c + re, im))
    exact_zeros = []
    for z0 in seeds:
        z, it = exact_newton(z0)
        if z is not None and z.imag > 1e-6 and abs(z.real - beta_c) < 1.5:
            if all(abs(z - o) > 1e-5 for o in exact_zeros):
                exact_zeros.append(z)
    exact_zeros.sort(key=lambda z: z.imag)
    print(f"精确零点（{time.time()-t0:.1f}s）：")
    for z in exact_zeros[:8]:
        d = z - beta_c
        print(f"  β={z.real:.6f}{z.imag:+.6f}i  δβ={d.real:+.6f}{d.imag:+.6f}i  δ*L^1.2={d*L**1.2:.4f}")

    # 2) 直方图 WHAM 管线
    dK = (2/3) / 9.0  # σ_E≈9 at L=6
    Ks = [K_c + j * dK for j in (-2, -1, 0, 1, 2)]
    sweeps = 60000; burn = 1000
    hists = []; Ns = []; betas = []
    t0 = time.time()
    for j, K in enumerate(Ks):
        h, bl = sw_hist(L, K, sweeps, burn, seed=20261225 + 500 + L * 10 + j, nblocks=10)
        hists.append(h); Ns.append(h.sum()); betas.append(1.5 * K)
        print(f"  K={K:.4f} meanE={(h*np.arange(len(h))).sum()/h.sum():.2f}", flush=True)
    print(f"sim {time.time()-t0:.1f}s")
    lo, hi, mu, sd = window_bounds(hists, w_sigma=4.5)
    print(f"window [{lo},{hi}] mu={mu:.2f} sd={sd:.2f}")
    p, E, info = wham_density(betas, hists, Ns, lo, hi)
    print("WHAM:", info)
    scale_hint = 12 * L ** (-1.2)
    zeros, ncand = find_zeros(p, E, scale_hint=scale_hint, box=scale_hint)
    print(f"管线零点（候选 {ncand}）：")
    for z in zeros[:8]:
        d = z - beta_c
        print(f"  δβ={z.real:+.6f}{z.imag:+.6f}i  δ*L^1.2={d*L**1.2:.4f}")
