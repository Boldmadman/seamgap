#!/usr/bin/env python3
"""Swendsen-Wang 簇更新测试：速度、自相关、能量分布与 Metropolis 对照（L=8）。"""
import numpy as np, time
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components

def sw_series(L, K, sweeps, burn, seed):
    beta = 1.5 * K
    p = 1.0 - np.exp(-beta)
    rng = np.random.default_rng(seed)
    s = rng.integers(0, 3, size=(L, L))
    N = L * L
    idx = np.arange(N).reshape(L, L)
    Es = np.empty(sweeps, dtype=np.int32)
    t0 = time.time()
    for t in range(sweeps + burn):
        # 横向键 (i,j)-(i,j+1) 与 纵向键 (i,j)-(i+1,j)
        same_h = (s == np.roll(s, -1, axis=1))
        same_v = (s == np.roll(s, -1, axis=0))
        act_h = same_h & (rng.random((L, L)) < p)
        act_v = same_v & (rng.random((L, L)) < p)
        a = idx[act_h]; b = np.roll(idx, -1, axis=1)[act_h]
        c = idx[act_v]; d = np.roll(idx, -1, axis=0)[act_v]
        rows = np.concatenate([a, b, c, d])
        cols = np.concatenate([b, a, d, c])
        if len(rows):
            g = coo_matrix((np.ones(len(rows), dtype=np.int8), (rows, cols)), shape=(N, N))
            ncomp, labels = connected_components(g, directed=False)
        else:
            ncomp, labels = N, np.arange(N)
        s = rng.integers(0, 3, size=ncomp)[labels].reshape(L, L)
        if t >= burn:
            Es[t - burn] = int((np.roll(s,1,0) == s).sum() + (np.roll(s,1,1) == s).sum())
    dt = time.time() - t0
    return Es, dt

def tau_int(x):
    x = x - x.mean()
    n = len(x)
    f = np.fft.rfft(x, 2*n)
    acf = np.fft.irfft(f * np.conj(f))[:n] / (np.arange(n, 0, -1) * x.var())
    t = 1.0
    for k in range(1, n//2):
        t += 2 * acf[k]
        if k >= 6 * (t + 1):
            break
    return max(t, 0.5), acf[:8]

if __name__ == "__main__":
    for L, sw in [(8, 40000), (16, 40000), (24, 30000), (32, 20000)]:
        Es, dt = sw_series(L, 0.6700349, sw, 2000, 20261225 + 400 + L)
        t, acf = tau_int(Es)
        mu = Es.mean(); sd = Es.std()
        print(f"SW L={L} sweeps={sw} time={dt:.1f}s ms/sweep={1000*dt/(sw+2000):.3f} meanE={mu:.2f} sd={sd:.2f} tau_int_E={t:.1f} acf[:6]={np.round(acf[:6],3)}", flush=True)
