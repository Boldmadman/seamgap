#!/usr/bin/env python3
"""v5 断点续跑器（2026-12-22）：计算环境重启杀掉 v5 进程，partial 停在
N=3 全量 + N=4 L=8,12。本脚本只做断点续跑，不改 v5 预注册逻辑——
直接 import zn_deconf_fss 的 run_NL/bootstrap_cross/常量，种子公式
不变（20261222+N*100+L），已完成 (N,L) 单元原样保留，逐单元落盘。
跑完重算各 N 交叉点并写 zn_deconf_fss_result.json。"""
import json, os, sys, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import zn_deconf_fss as v5

HERE = os.path.dirname(os.path.abspath(__file__))
PARTIAL = v5.PARTIAL
OUT = v5.OUT

with open(PARTIAL) as f:
    out = json.load(f)

t0 = time.time()
done_units = 0
for N in (3, 4, 5, 6):
    lo, hi, npts = v5.WINDOWS[N]
    betas = [float(b) for b in v5.np.round(v5.np.linspace(lo, hi, npts), 4)]
    out["data"].setdefault(str(N), {})
    for L in v5.Ls:
        if str(L) in out["data"][str(N)]:
            continue
        out["data"][str(N)][str(L)] = v5.run_NL(N, L, betas, seed=20261222 + N*100 + L)
        done_units += 1
        with open(PARTIAL, "w") as f:
            json.dump(out, f, indent=1)
        print(f"[resume] N={N} L={L} done, elapsed {time.time()-t0:.0f}s", flush=True)
    out["crossings"][str(N)] = v5.bootstrap_cross(N, out["data"][str(N)], v5.Ls)
    print(f"[resume] N={N} crossings: {['%.4f' % c for c in out['crossings'][str(N)]]}", flush=True)
    with open(PARTIAL, "w") as f:
        json.dump(out, f, indent=1)

with open(OUT, "w") as f:
    json.dump(out, f, indent=1)
print(f"[resume] ALL DONE, {done_units} units rerun, {time.time()-t0:.0f}s", flush=True)
