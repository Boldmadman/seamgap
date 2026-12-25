#!/usr/bin/env python3
"""对照检验：2D Ising (q=2) Fisher 零点（转移矩阵 + FFT 系数），检验 Im β_1 ~ L^{-1} 标度。"""
import itertools
import numpy as np

def ising_nE(L):
    states = np.array(list(itertools.product(range(2), repeat=L)), dtype=np.int8)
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
    return np.real(np.fft.fft(Zs) / M)

def first_zeros(nE, beta_c, nshow=4):
    nz = np.nonzero(np.abs(nE) > 1e-8 * np.abs(nE).max())[0]
    c = nE[nz[0]:nz[-1] + 1]
    roots = np.roots(c[::-1])
    roots = roots[np.abs(roots) > 0]
    betas = np.log(roots.astype(complex))
    out = []
    for b in betas:
        for k in (-2, -1, 0, 1, 2):
            bb = b + 2j * np.pi * k
            if 1e-8 < bb.imag < 2.5 and abs(bb.real - beta_c) < 0.8:
                out.append(bb)
    out.sort(key=lambda z: z.imag)
    return out[:nshow]

if __name__ == "__main__":
    beta_c = 0.5 * np.log(1 + np.sqrt(2))
    print(f"Ising β_c={beta_c:.6f}")
    for L in (4, 5, 6, 7, 8):
        nE = ising_nE(L)
        zs = first_zeros(nE, beta_c)
        print(f"L={L}: " + ", ".join(f"({z.real-beta_c:+.4f}{z.imag:+.4f}i)" for z in zs), flush=True)
