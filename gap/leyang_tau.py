#!/usr/bin/env python3
"""测量 E 的自相关时间与单 sweep 耗时（决定统计量预算）。"""
import numpy as np, time, sys

def run_series(L, K, sweeps, burn, seed):
    rng = np.random.default_rng(seed)
    s = rng.integers(0, 3, size=(L, L))
    mask0 = (np.add.outer(np.arange(L), np.arange(L)) % 2 == 0)
    mask1 = ~mask0
    Es = np.empty(sweeps, dtype=np.int32)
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
            Es[t - burn] = int((np.roll(s,1,0) == s).sum() + (np.roll(s,1,1) == s).sum())
    dt = time.time() - t0
    return Es, dt

def tau_int(x):
    x = x - x.mean()
    n = len(x)
    f = np.fft.rfft(x, 2*n)
    acf = np.fft.irfft(f * np.conj(f))[:n] / (np.arange(n, 0, -1) * x.var())
    # Sokal automatic window
    t = 1.0
    for k in range(1, n//2):
        t += 2 * acf[k]
        if k >= 6 * (t + 1):
            break
    return max(t, 0.5), acf[:10]

if __name__ == "__main__":
    for L, sw in [(8, 40000), (16, 30000), (24, 20000), (32, 12000)]:
        Es, dt = run_series(L, 0.6700349, sw, 3000, 20261225 + 300 + L)
        t, acf = tau_int(Es)
        print(f"L={L} sweeps={sw} time={dt:.1f}s ms/sweep={1000*dt/(sw+3000):.3f} tau_int_E={t:.1f} acf[:6]={np.round(acf[:6],3)}", flush=True)
