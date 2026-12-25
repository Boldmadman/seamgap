#!/usr/bin/env python3
"""L=4 诊断：nE 正确性（对均匀采样）、精确零点处 Z 值、管线零点处 Z 值。"""
import itertools
import numpy as np
from leyang_validate_smallL import exact_energy_dist
from leyang_lib import sw_hist, wham_density, window_bounds, find_zeros

L = 4
beta_c = np.log(1 + np.sqrt(3)); K_c = beta_c * 2 / 3
nE = exact_energy_dist(L)
p_exact = nE / nE.sum()
print("exact p(E):", np.round(p_exact, 5))

# 1) β=0 均匀采样对照
rng = np.random.default_rng(12345)
s = rng.integers(0, 3, size=(200000, L, L))
E = (np.roll(s, 1, 2) == s).sum(axis=(1, 2)) + (np.roll(s, 1, 1) == s).sum(axis=(1, 2))
h = np.bincount(E, minlength=2*L*L+1) / len(E)
print("MC p(E)  :", np.round(h, 5))
print("max |diff|:", np.abs(h - p_exact).max())

# 2) 精确 Z 评估（转移矩阵矩阵幂）
states = np.array(list(itertools.product(range(3), repeat=L)), dtype=np.int8)
H = (states == np.roll(states, -1, axis=1)).sum(axis=1).astype(np.float64)
V = (states[:, None, :] == states[None, :, :]).sum(axis=2).astype(np.float64)
A = V + 0.5 * (H[:, None] + H[None, :])

def exact_Z(beta):
    T = np.exp(beta * A)
    return np.trace(np.linalg.matrix_power(T, L))

# 3) 直方图 WHAM 管线零点
sigma = 12.5 * (L / 8) ** 1.2
dK = (2 / 3) / sigma
Ks = [float(np.round(K_c + j * dK, 6)) for j in range(-2, 3)]
hists = []; Ns = []; betas = []
for j, K in enumerate(Ks):
    hh, bl = sw_hist(L, K, 40000, 1000, seed=20261225 + 500 + 10 * L + j, nblocks=10)
    hists.append(hh); Ns.append(hh.sum()); betas.append(1.5 * K)
lo, hi, mu, sd = window_bounds(hists, 4.5)
p, Ev, info = wham_density(betas, hists, Ns, lo, hi)
print(f"WHAM p(E) (E={int(Ev[0])}..{int(Ev[-1])}):", np.round(p, 5))
# 与 exact 对照（在窗口内）
idx = Ev.astype(int)
pe = p_exact[idx]; pe = pe / pe.sum()
print("WHAM vs exact (窗口内) max |diff|:", np.abs(p - pe).max(), " rel:", np.abs(p/pe - 1).max())

scale_hint = 12 * L ** (-1.2)
zs, nc = find_zeros(p, Ev, scale_hint=scale_hint, box=scale_hint)
print("管线零点（前 4）：")
for z in zs[:4]:
    beta = beta_c + z
    print(f"  δβ={z.real:+.6f}{z.imag:+.6f}i  |Z_exact(β)|={abs(exact_Z(beta)):.4e}  |Z_exact(β_c)|={abs(exact_Z(beta_c)):.4e}")
# 4) 精确多项式的零点及 Z 值
nz = np.nonzero(np.abs(nE) > 1e-6 * np.abs(nE).max())[0]
c = nE[nz[0]:nz[-1] + 1]
roots = np.roots(c[::-1])
betas = np.log(roots.astype(complex))
exact_zeros = []
for b in betas:
    for k in (-2, -1, 0, 1, 2):
        bb = b + 2j * np.pi * k
        if 1e-8 < bb.imag < 3 and abs(bb.real - beta_c) < 1:
            exact_zeros.append(bb)
exact_zeros.sort(key=lambda z: z.imag)
print("精确多项式零点（前 4）:")
for z in exact_zeros[:4]:
    print(f"  δβ={z.real-beta_c:+.6f}{z.imag:+.6f}i  |Z_exact(β)|={abs(exact_Z(z)):.4e}")
