#!/usr/bin/env python3
"""质量间隙线 · 零点比值法 z2 补测重跑（2026-12-25 下午，与 Polyakov 回路并行）。

预注册：leyang_z2_prereg_20261225.md。
与首跑唯一差异：L ∈ {8,12,16,24}、sweeps=400000（×2）；种子沿用 → 前 200000 sweeps 与首跑逐位一致。

用法：python3 leyang_z2_run.py --Ls 8,12 --tag A
"""
import argparse, json, os, time
import numpy as np
from leyang_lib import sw_hist

HERE = os.path.dirname(os.path.abspath(__file__))

K_C = (2.0 / 3.0) * np.log(1.0 + np.sqrt(3.0))
DK = {8: 0.0533, 12: 0.0327, 16: 0.0232, 24: 0.0143}
SWEEPS = {8: 400000, 12: 400000, 16: 400000, 24: 400000}
BURN = 2000
NBLOCKS = 10
SEED_BASE = 20261225 + 300


def seed_of(L, j):
    return SEED_BASE + 10 * L + (j + 2)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--Ls", required=True)
    ap.add_argument("--tag", required=True)
    a = ap.parse_args()
    Ls = [int(x) for x in a.Ls.split(",")]
    outp = os.path.join(HERE, f"leyang_z2_partial_{a.tag}.json")
    out = {"K_c": float(K_C), "DK": {str(k): v for k, v in DK.items()},
           "sweeps": {str(k): v for k, v in SWEEPS.items()}, "burn": BURN,
           "nblocks": NBLOCKS, "seed_base": SEED_BASE, "data": {}, "done": []}
    if os.path.exists(outp):
        out = json.load(open(outp))
        print(f"[z2-{a.tag}] resume, done: {out['done']}", flush=True)
    t0 = time.time()
    for L in Ls:
        key = str(L)
        if key in out["done"]:
            print(f"[z2-{a.tag}] skip L={L}", flush=True)
            continue
        dK = DK[L]
        Ks = [float(np.round(K_C + j * dK, 6)) for j in range(-2, 3)]
        rec = {"Ks": Ks, "betas": [float(1.5 * k) for k in Ks],
               "hists": [], "blocks": [], "seeds": [seed_of(L, j) for j in range(-2, 3)]}
        for j, K in enumerate(Ks):
            h, bl = sw_hist(L, K, SWEEPS[L], BURN, seed_of(L, j), nblocks=NBLOCKS)
            rec["hists"].append(h.tolist())
            rec["blocks"].append(bl.tolist())
            print(f"[z2-{a.tag}] L={L} K={K:.5f} meanE={(h*np.arange(len(h))).sum()/h.sum():.2f} "
                  f"elapsed={time.time()-t0:.0f}s", flush=True)
        out["data"][key] = rec
        out["done"].append(key)
        with open(outp, "w") as f:
            json.dump(out, f)
        print(f"[z2-{a.tag}] L={L} DONE elapsed={time.time()-t0:.0f}s", flush=True)
    print(f"[z2-{a.tag}] ALL DONE {time.time()-t0:.0f}s", flush=True)


if __name__ == "__main__":
    main()
