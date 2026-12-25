#!/usr/bin/env python3
"""质量间隙线 · 路线图第三级：格点 Polyakov 回路（2026-12-25 下午）。

预注册：polyakov_prereg_20261225.md。
Z_3 时钟模型（= q=3 Potts），checkerboard Metropolis（与二级精扫逐字同构）。
每 sweep 测：P(x)=ω^{Σ_t s(x,t)} 的两点关联 C(r)=Re<P(x)P*(x+r)>，r=0..L/2；
以及 P̄=(1/L)Σ_x P(x) 的 |P̄|² 与 Re P̄（诊断）。

用法：python3 polyakov_run.py
"""
import json, os, time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))

N = 3
Ls = [8, 12, 16, 24, 32]
KS = [float(np.round(0.660 + 0.0025 * i, 4)) for i in range(9)]  # 0.6600 .. 0.6800
SWEEPS = {8: 60000, 12: 60000, 16: 40000, 24: 24000, 32: 16000}
BURN = 5000
NBLOCKS = 10
SEED_BASE = 20261225 + 500


def run_L(L):
    sweeps = SWEEPS[L]
    seed = SEED_BASE + N * 100 + L
    rng = np.random.default_rng(seed)
    mask0 = (np.add.outer(np.arange(L), np.arange(L)) % 2 == 0)
    mask1 = ~mask0
    rs = np.arange(0, L // 2 + 1)
    out = {"L": L, "sweeps": sweeps, "burn": BURN, "seed": int(seed), "Ks": KS,
           "rs": rs.tolist(), "data": {}}
    for K in KS:
        s = rng.integers(0, N, size=(L, L))
        accC = np.zeros((NBLOCKS, len(rs)))
        accP2 = np.zeros(NBLOCKS)
        accPre = np.zeros(NBLOCKS)
        cnt = np.zeros(NBLOCKS, dtype=np.int64)
        for t in range(sweeps + BURN):
            for mask in (mask0, mask1):
                prop = (s + 1 + rng.integers(0, N - 1, size=s.shape)) % N

                def bond_sum(center):
                    return (np.cos(2 * np.pi * (np.roll(s, 1, 0) - center) / N) +
                            np.cos(2 * np.pi * (np.roll(s, -1, 0) - center) / N) +
                            np.cos(2 * np.pi * (np.roll(s, 1, 1) - center) / N) +
                            np.cos(2 * np.pi * (np.roll(s, -1, 1) - center) / N))

                dE = bond_sum(s) - bond_sum(prop)
                acc = (dE <= 0) | (rng.random(s.shape) < np.exp(-K * dE))
                s = np.where(mask & acc, prop, s)
            if t >= BURN:
                ph = s.sum(axis=0) % N                      # 每列绕时间方向一圈的相位
                q = np.exp(2j * np.pi * ph / N)
                b = min((t - BURN) * NBLOCKS // sweeps, NBLOCKS - 1)
                for ri, r in enumerate(rs):
                    accC[b, ri] += float(np.mean((q * np.conj(np.roll(q, -r))).real))
                pbar = q.mean()
                accP2[b] += float(abs(pbar) ** 2)
                accPre[b] += float(pbar.real)
                cnt[b] += 1
        out["data"][str(float(K))] = {
            "C_blocks": accC.tolist(), "P2_blocks": accP2.tolist(),
            "Pre_blocks": accPre.tolist(), "n": cnt.tolist(),
            "C": (accC.sum(axis=0) / cnt.sum()).tolist(),
            "P2": float(accP2.sum() / cnt.sum()),
            "Pre": float(accPre.sum() / cnt.sum()),
        }
    return out


def main():
    outp = os.path.join(HERE, "polyakov_partial.json")
    out = {"N": N, "Ls": Ls, "KS": KS, "sweeps": SWEEPS, "burn": BURN,
           "nblocks": NBLOCKS, "seed_base": SEED_BASE, "data": {}, "done": []}
    if os.path.exists(outp):
        out = json.load(open(outp))
        print(f"[polyakov] resume, done: {out['done']}", flush=True)
    t0 = time.time()
    for L in Ls:
        key = str(L)
        if key in out["done"]:
            print(f"[polyakov] skip L={L}", flush=True)
            continue
        out["data"][key] = run_L(L)
        out["done"].append(key)
        with open(outp, "w") as f:
            json.dump(out, f)
        print(f"[polyakov] L={L} DONE elapsed={time.time()-t0:.0f}s", flush=True)
    print(f"[polyakov] ALL DONE {time.time()-t0:.0f}s", flush=True)


if __name__ == "__main__":
    main()
