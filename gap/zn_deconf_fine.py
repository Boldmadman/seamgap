#!/usr/bin/env python3
"""质量间隙线 · 二级 Z_N 退禁闭标度精扫（2026-12-24）

预注册：zn_deconf_fine_prereg_20261224.md（窗口、sweep、种子、分析口径写死）。
与 v5 同构：H = -K Σ cos(2π(s_i-s_j)/N)，checkerboard Metropolis，
提案均匀随机异态，dE 邻居项取当前构型 s（v5 修正，不回调）。
新增：每 K 点 10 个 block 的求和（供 block-bootstrap），不改 RNG 消耗序列。

用法：python3 zn_deconf_fine.py --ns 3,4 --tag A
"""
import argparse, json, os, time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))

Ls = [8, 12, 16, 24, 32]
WINDOWS = {3: (0.66, 0.68, 11), 4: (0.84, 0.92, 11), 5: (0.95, 1.10, 11), 6: (1.00, 1.20, 11)}
SWEEPS = {8: 60000, 12: 60000, 16: 40000, 24: 24000, 32: 16000}
BURN = 5000
NBLOCKS = 10
SEED_BASE = 20261224


def run_NL_fine(N, L, betas, seed, sweeps=None, burn=None, nblocks=NBLOCKS):
    sweeps = SWEEPS[L] if sweeps is None else sweeps
    burn = BURN if burn is None else burn
    rng = np.random.default_rng(seed)
    res = {}
    mask0 = (np.add.outer(np.arange(L), np.arange(L)) % 2 == 0)
    mask1 = ~mask0
    for K in betas:
        s = rng.integers(0, N, size=(L, L))
        bm2 = np.zeros(nblocks); bm4 = np.zeros(nblocks)
        be = np.zeros(nblocks); be2 = np.zeros(nblocks); bn = np.zeros(nblocks, dtype=np.int64)
        for t in range(sweeps + burn):
            for mask in (mask0, mask1):
                prop = (s + 1 + rng.integers(0, N - 1, size=s.shape)) % N
                def bond_sum(center):
                    return (np.cos(2*np.pi*(np.roll(s,1,0)-center)/N) +
                            np.cos(2*np.pi*(np.roll(s,-1,0)-center)/N) +
                            np.cos(2*np.pi*(np.roll(s,1,1)-center)/N) +
                            np.cos(2*np.pi*(np.roll(s,-1,1)-center)/N))
                dE = bond_sum(s) - bond_sum(prop)
                acc = (dE <= 0) | (rng.random(s.shape) < np.exp(-K * dE))
                s = np.where(mask & acc, prop, s)
            if t >= burn:
                e = np.exp(2j * np.pi * s / N)
                m = np.abs(e.mean())
                ev = (np.cos(2*np.pi*(np.roll(s,1,0)-s)/N).sum() +
                      np.cos(2*np.pi*(np.roll(s,1,1)-s)/N).sum()) / (2 * L * L)
                b = min((t - burn) * nblocks // sweeps, nblocks - 1)
                bm2[b] += m*m; bm4[b] += m**4; be[b] += ev; be2[b] += ev*ev; bn[b] += 1
        n = bn.sum()
        m2 = bm2.sum()/n; m4 = bm4.sum()/n
        U4 = 1 - m4/(3*m2*m2) if m2 > 0 else 0.0
        emean = be.sum()/n; evar = max(be2.sum()/n - emean*emean, 0.0)
        c = K*K*L*L*evar
        res[str(float(K))] = {
            "m2": float(m2), "U4": float(U4), "c": float(c),
            "blocks": {"m2": bm2.tolist(), "m4": bm4.tolist(),
                       "e": be.tolist(), "e2": be2.tolist(), "n": bn.tolist()},
        }
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--ns", required=True)
    ap.add_argument("--tag", required=True)
    a = ap.parse_args()
    ns = [int(x) for x in a.ns.split(",")]
    outp = os.path.join(HERE, f"zn_deconf_fine_partial_{a.tag}.json")
    out = {"Ls": Ls, "sweeps": SWEEPS, "burn": BURN, "nblocks": NBLOCKS,
           "seed_base": SEED_BASE, "windows": {str(n): WINDOWS[n] for n in ns},
           "data": {}, "done": []}
    if os.path.exists(outp):
        out = json.load(open(outp))
        print(f"[fine-{a.tag}] resume, done: {out['done']}", flush=True)
    t0 = time.time()
    for N in ns:
        lo, hi, npts = WINDOWS[N]
        betas = [float(b) for b in np.round(np.linspace(lo, hi, npts), 4)]
        out["data"].setdefault(str(N), {})
        for L in Ls:
            key = f"{N}:{L}"
            if key in out["done"]:
                print(f"[fine-{a.tag}] skip {key}", flush=True)
                continue
            out["data"][str(N)][str(L)] = run_NL_fine(N, L, betas, seed=SEED_BASE + N*100 + L)
            out["done"].append(key)
            with open(outp, "w") as f:
                json.dump(out, f, indent=1)
            print(f"[fine-{a.tag}] N={N} L={L} done, elapsed {time.time()-t0:.0f}s", flush=True)
    print(f"[fine-{a.tag}] ALL DONE {time.time()-t0:.0f}s", flush=True)


if __name__ == "__main__":
    main()
