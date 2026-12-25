#!/usr/bin/env python3
"""质量间隙线 · Lee-Yang/Fisher 零点比值法 生产脚本（2026-12-25 第 1 项）。

预注册：leyang_prereg_20261225.md（口径全部写死）。
每 L 跑 5 个 K 点（K_c + j·ΔK, j=-2..2），Swendsen-Wang 簇更新，10 block 直方图。

用法：python3 leyang_zeros_run.py --Ls 8,12,16 --tag A
"""
import argparse, json, os, time
import numpy as np
from leyang_lib import sw_hist

HERE = os.path.dirname(os.path.abspath(__file__))

K_C = (2.0 / 3.0) * np.log(1.0 + np.sqrt(3.0))  # 0.6700349
LS = [8, 12, 16, 24, 32]
# ΔK(L) = (2/3)/σ_E(L)，σ_E(L)=12.5*(L/8)^1.2（pilot 标定），四位小数
DK = {8: 0.0533, 12: 0.0327, 16: 0.0232, 24: 0.0143, 32: 0.0101}
SWEEPS = {8: 200000, 12: 200000, 16: 200000, 24: 200000, 32: 150000}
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
    outp = os.path.join(HERE, f"leyang_partial_{a.tag}.json")
    out = {"K_c": float(K_C), "DK": {str(k): v for k, v in DK.items()},
           "sweeps": {str(k): v for k, v in SWEEPS.items()}, "burn": BURN,
           "nblocks": NBLOCKS, "seed_base": SEED_BASE, "data": {}, "done": []}
    if os.path.exists(outp):
        out = json.load(open(outp))
        print(f"[leyang-{a.tag}] resume, done: {out['done']}", flush=True)
    t0 = time.time()
    for L in Ls:
        key = str(L)
        if key in out["done"]:
            print(f"[leyang-{a.tag}] skip L={L}", flush=True)
            continue
        dK = DK[L]
        Ks = [float(np.round(K_C + j * dK, 6)) for j in range(-2, 3)]
        rec = {"Ks": Ks, "betas": [float(1.5 * k) for k in Ks],
               "hists": [], "blocks": [], "seeds": [seed_of(L, j) for j in range(-2, 3)]}
        for j, K in enumerate(Ks):
            h, bl = sw_hist(L, K, SWEEPS[L], BURN, seed_of(L, j), nblocks=NBLOCKS)
            rec["hists"].append(h.tolist())
            rec["blocks"].append(bl.tolist())
            print(f"[leyang-{a.tag}] L={L} K={K:.5f} meanE={(h*np.arange(len(h))).sum()/h.sum():.2f} "
                  f"elapsed={time.time()-t0:.0f}s", flush=True)
        out["data"][key] = rec
        out["done"].append(key)
        with open(outp, "w") as f:
            json.dump(out, f)
        print(f"[leyang-{a.tag}] L={L} DONE elapsed={time.time()-t0:.0f}s", flush=True)
    print(f"[leyang-{a.tag}] ALL DONE {time.time()-t0:.0f}s", flush=True)


if __name__ == "__main__":
    main()
