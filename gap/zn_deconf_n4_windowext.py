#!/usr/bin/env python3
"""N=4 窗口下延补扫（2026-12-22，核对后追加）：
预注册窗 [1.0,1.7] 全落有序侧（K=1.0 时 U4≈0.66→2/3），交叉区在窗下方。
本补扫只做粗扫定位，窗口 [0.6,1.0]，函数/种子公式与 v5 完全一致
（run_NL, seed=20261222+N*100+L），结果单存，不回写预注册文件。"""
import json, os, sys, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import zn_deconf_fss as v5

HERE = os.path.dirname(os.path.abspath(__file__))
OUTP = os.path.join(HERE, "zn_deconf_n4_windowext_20261222.json")

betas = [float(b) for b in v5.np.round(v5.np.linspace(0.60, 1.00, 11), 4)]
out = {"note": "N=4 window extension [0.6,1.0], v5 functions & seeds, post-reconciliation supplement",
       "betas": betas, "data": {}, "crossings": None}
t0 = time.time()
for L in v5.Ls:
    out["data"][str(L)] = v5.run_NL(4, L, betas, seed=20261222 + 4*100 + L)
    with open(OUTP, "w") as f:
        json.dump(out, f, indent=1)
    print(f"[n4ext] L={L} done, elapsed {time.time()-t0:.0f}s", flush=True)
cr = v5.bootstrap_cross(4, out["data"], v5.Ls)
out["crossings"] = cr
with open(OUTP, "w") as f:
    json.dump(out, f, indent=1)
print(f"[n4ext] crossings: {['%.4f' % c for c in cr]}", flush=True)
print("[n4ext] DONE", flush=True)
