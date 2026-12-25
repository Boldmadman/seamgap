#!/usr/bin/env python3
"""质量间隙线 · 路线图第三级：格点 Polyakov 回路 分析（2026-12-25 下午）。

预注册：polyakov_prereg_20261225.md。
读 polyakov_partial.json → C(r)(L,K) → ξ/L = −1/[4 ln(C(L/2)/C(L/4))] → 交叉点 → 闸门。
"""
import json, os, time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
K_C = 0.6700349
GATE = (0.66333, 0.67674)
NBOOT = 200
BOOT_SEED = 20261225
XCAP = 10.0


def load():
    d = json.load(open(os.path.join(HERE, "polyakov_partial.json")))
    return d


def C_of(blocks, n):
    b = np.asarray(blocks, float); n = np.asarray(n, float)
    return b.sum(axis=0) / n.sum()


def xi_over_L(C, L):
    r1, r2 = L // 4, L // 2
    a, b = C[r2], C[r1]
    if b <= 0 or a <= 0:
        return XCAP
    ratio = a / b
    if ratio >= 1.0:
        return XCAP
    return float(-1.0 / (4.0 * np.log(ratio)))


def crossing_curve(Ks, y1, y2):
    """y1,y2 同 K 网格；找变号处线性插值。"""
    out = []
    for i in range(len(Ks) - 1):
        d0 = y1[i] - y2[i]; d1 = y1[i + 1] - y2[i + 1]
        if d0 == 0:
            out.append(float(Ks[i]))
        elif d0 * d1 < 0:
            t = d0 / (d0 - d1)
            out.append(float(Ks[i] + t * (Ks[i + 1] - Ks[i])))
    return out


def main():
    t0 = time.time()
    d = load()
    Ls = sorted(int(k) for k in d["data"].keys())
    Ks = d["KS"]
    out = {"K_c_exact": K_C, "gate_K": GATE, "Ls": Ls, "Ks": Ks, "nboot": NBOOT,
           "C": {}, "xi_over_L": {}, "crossings": {}, "bootstrap": {}, "verdict": {}}

    def curves(data, idx=None):
        """返回 (xi[L][k], C2[L][k])。idx: 可选 block 重抽索引。"""
        xi = {}; c2 = {}
        for L in Ls:
            xrow = []; crow = []
            for K in Ks:
                rec = data[str(L)]["data"][str(float(K))]
                blocks = np.asarray(rec["C_blocks"], float)
                n = np.asarray(rec["n"], float)
                if idx is not None:
                    ii = idx[(L, float(K))]
                    blocks = blocks[ii]; n = n[ii]
                C = blocks.sum(axis=0) / n.sum()
                xrow.append(xi_over_L(C, L))
                crow.append(float(C[L // 2]))
            xi[L] = xrow; c2[L] = crow
        return xi, c2

    xi, c2 = curves(d["data"])
    for L in Ls:
        out["xi_over_L"][str(L)] = [float(v) for v in xi[L]]
        out["C"][str(L)] = {str(float(K)): [float(v) for v in
                                            C_of(d["data"][str(L)]["data"][str(float(K))]["C_blocks"],
                                                 d["data"][str(L)]["data"][str(float(K))]["n"])]
                            for K in Ks}
        print(f"[L={L}] xi/L: " + " ".join(f"{v:.2f}" for v in xi[L]), flush=True)

    # 交叉点（全部 L 对）
    pairs = [(Ls[i], Ls[j]) for i in range(len(Ls)) for j in range(i + 1, len(Ls))]
    cr = {}
    for (a, b) in pairs:
        cr[f"{a}-{b}"] = crossing_curve(Ks, xi[a], xi[b])
        print(f"[cross {a}-{b}] {cr[f'{a}-{b}']}", flush=True)
    out["crossings"] = cr

    # C(L/2) 交叉（次要口径）
    cr2 = {}
    for (a, b) in pairs:
        cr2[f"{a}-{b}"] = crossing_curve(Ks, c2[a], c2[b])
    out["crossings_C_half"] = cr2

    # bootstrap
    rng = np.random.default_rng(BOOT_SEED)
    boot_cr = []
    for it in range(NBOOT):
        idx = {}
        for L in Ls:
            for K in Ks:
                rec = d["data"][str(L)]["data"][str(float(K))]
                nb = len(rec["n"])
                idx[(L, float(K))] = rng.integers(0, nb, size=nb)
        xb, _ = curves(d["data"], idx)
        row = {}
        for (a, b) in pairs:
            c = crossing_curve(Ks, xb[a], xb[b])
            if c:
                row[f"{a}-{b}"] = float(np.median(c))
        boot_cr.append(row)

    # 主簇（相邻 L 对 + 全部对）
    allc = [v for lst in cr.values() for v in lst]
    if allc:
        med = float(np.median(allc))
        mad = float(np.median(np.abs(np.array(allc) - med)))
        main = [v for v in allc if abs(v - med) <= 2 * mad] if mad > 0 else allc
        main_med = float(np.median(main))
        out["main_cluster"] = dict(all=allc, median=med, mad=mad, n_main=len(main), median_main=main_med)
    else:
        out["main_cluster"] = dict(all=[], median=None, n_main=0, median_main=None)

    # bootstrap 汇总：取相邻对 (8-12,12-16,16-24,24-32) 各自的中位分布
    adj = [f"{Ls[i]}-{Ls[i+1]}" for i in range(len(Ls) - 1)]
    bs = {}
    for p in adj:
        vals = [r[p] for r in boot_cr if p in r]
        if vals:
            bs[p] = dict(n=len(vals), median=float(np.median(vals)),
                         lo=float(np.percentile(vals, 16)), hi=float(np.percentile(vals, 84)))
    out["bootstrap"] = bs
    print(f"[boot] {bs}", flush=True)

    # 判定
    verdict = {}
    if out["main_cluster"]["median_main"] is None:
        verdict = dict(gate_pass=False, signal=False,
                       conclusion="扫描窗内无交叉信号（否决条款触发，记因跳过）")
    else:
        kc = out["main_cluster"]["median_main"]
        verdict = dict(gate_pass=bool(GATE[0] <= kc <= GATE[1]), signal=True,
                       K_c_cross=float(kc), conclusion="闸门过" if GATE[0] <= kc <= GATE[1] else "闸门未过")
    out["verdict"] = verdict
    print(f"[verdict] {verdict}", flush=True)

    with open(os.path.join(HERE, "polyakov_result.json"), "w") as fh:
        json.dump(out, fh, indent=1)
    print(f"[done] {time.time()-t0:.0f}s", flush=True)


if __name__ == "__main__":
    main()
