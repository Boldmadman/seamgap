#!/usr/bin/env python3
"""精确 Z 网格扫描 + 牛顿精化，核对多项式根零点位置（Ising L=4 与 Potts L=4）。"""
import itertools
import numpy as np

def build_A(q, L):
    states = np.array(list(itertools.product(range(q), repeat=L)), dtype=np.int8)
    H = (states == np.roll(states, -1, axis=1)).sum(axis=1).astype(np.float64)
    V = (states[:, None, :] == states[None, :, :]).sum(axis=2).astype(np.float64)
    return V + 0.5 * (H[:, None] + H[None, :])

def exact_Z_fn(q, L):
    A = build_A(q, L)
    n = A.shape[0]
    def Z(beta):
        T = np.exp(beta * A)
        return np.trace(np.linalg.matrix_power(T, L))
    def dZ(beta, h=1e-6):
        return (Z(beta + h) - Z(beta - h)) / (2 * h)
    def newton(z0, maxit=30, tol=1e-11):
        z = complex(z0)
        for it in range(maxit):
            f = Z(z); fp = dZ(z)
            if abs(fp) < 1e-300: return None
            step = f / fp
            z -= step
            if abs(step) < tol:
                return z
            if abs(z.imag) > 3 or abs(z.real) > 2: return None
        return None
    return Z, newton

def scan(q, L, beta_c, re_range, im_range, ng=60):
    Z, newton = exact_Z_fn(q, L)
    res = []
    for re in np.linspace(*re_range, ng):
        for im in np.linspace(*im_range, ng):
            z = complex(re, im)
            val = abs(Z(z))
            res.append((val, z))
    res.sort(key=lambda t: t[0])
    found = []
    for val, z in res[:40]:
        zz = newton(z)
        if zz is not None and zz.imag > 1e-5 and abs(zz.imag) < 2:
            if all(abs(zz - o) > 1e-4 for o in found):
                found.append(zz)
        if len(found) >= 8: break
    found.sort(key=lambda z: z.imag)
    return found

if __name__ == "__main__":
    print("Ising L=4 (β_c=0.440687):")
    for z in scan(2, 4, 0.440687, (0.3, 0.9), (0.05, 1.2)):
        print(f"  β={z.real:.5f}{z.imag:+.5f}i  δβ={z.real-0.440687:+.5f}{z.imag:+.5f}i")
    print("Potts q=3 L=4 (β_c=1.005053):")
    for z in scan(3, 4, 1.005053, (0.6, 1.3), (0.05, 1.3), ng=50):
        print(f"  β={z.real:.5f}{z.imag:+.5f}i  δβ={z.real-1.005053:+.5f}{z.imag:+.5f}i")
