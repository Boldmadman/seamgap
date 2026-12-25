#!/usr/bin/env python3
"""质量间隙线 · 复 β 零点（Fisher 零点）比值法 分析脚本（2026-12-25 第 1 项）。

预注册：leyang_prereg_20261225.md。
读 leyang_partial_{A,B}.json → 每 L 做 WHAM → 求零点 → 稳定性检验 → 拟合 β_c/y/ν → 闸门判定。
数值注意：β≈1、E 可达 2000，直接 Σ p e^{βE} 会溢出；在 log 空间把权重重新加权到 β_c 附近
（q(E) ∝ n(E) e^{β_c(E-Ē)}），求解 δ=β-β_c 的零点，与直接求 β 数学上完全等价。
"""
import json, os, sys, time
import numpy as np
from leyang_lib import wham_density, window_bounds, poly_zeros, newton_zeros

HERE = os.path.dirname(os.path.abspath(__file__))
BETA_C = float(np.log(1.0 + np.sqrt(3.0)))   # 1.0050525
K_C = (2.0 / 3.0) * BETA_C                   # 0.6700349
GATE = (0.66333, 0.67674)                    # K 单位闸门窗
LS_MAIN = [8, 12, 16, 24]
L_DIAG = 32
W_MAIN = 4.5
W_SENS = [3.5, 6.0]
NBOOT = 200
BOOT_SEED = 20261225


# ------------------------------------------------------------------ 零点求解
def zeros_delta(q, E, scale_hint, max_zero=8, box=None):
    """解 Σ q(E) e^{δE}=0，q 为峰值 O(1) 的正权重（已含 β0 重加权），返回 δ 列表（Im>0 升序）。"""
    if box is None:
        box = 1.5 * scale_hint
    q = np.asarray(q, float); E = np.asarray(E, float)
    cand = poly_zeros(q, E, scale_hint)
    out = []
    for z in cand:
        zz, it, res = newton_zeros(z, q, E, tol=1e-13, maxit=80, box=box)
        if zz is None or zz.imag <= 1e-8:
            continue
        if abs(zz) > scale_hint:
            continue
        if all(abs(zz - o) > 1e-5 for o in out):
            out.append(zz)
    out.sort(key=lambda z: z.imag)
    return out[:max_zero]


def q_from_density(p, E, beta0):
    """p(E) 为 β=0 归一密度；返回 q(E) ∝ p(E) e^{beta0 (E-Ē)}（峰值 O(1)）。"""
    p = np.asarray(p, float); E = np.asarray(E, float)
    m = p > 0
    idx = np.nonzero(m)[0]
    sl = slice(idx[0], idx[-1] + 1)          # 保持 E 连续（poly_zeros 依赖等间隔整数 E）
    E2 = E[sl]; p2 = p[sl]
    logp = np.where(p2 > 0, np.log(np.maximum(p2, 1e-300)), -np.inf)
    w = logp + beta0 * (E2 - E2.mean())
    w = w - w.max()
    q = np.exp(w)
    return q / q.sum(), E2


def ident_ok(z, L):
    """缩放坐标零点线判据：|Im z|<=6.5 且 |Re z|<=3（剔除截断伪零点），z=(β-β_c)L^1.2。"""
    zz = (z - BETA_C) * L ** 1.2
    return abs(zz.imag) <= 6.5 and abs(zz.real) <= 3.0


def zeros_beta(p, E, beta0, L, max_zero=8):
    """返回 β=beta0+δ 的零点列表（过滤 |β-β_c|<8L^-1.2, 0<Im β<8L^-1.2, 且满足零点线判据）。"""
    scale = 8.0 * L ** (-1.2)
    q, Ee = q_from_density(p, E, beta0)
    ds = zeros_delta(q, Ee, scale, max_zero=max_zero)
    out = [beta0 + d for d in ds]
    out = [z for z in out if abs(z - BETA_C) < scale and 0 < z.imag < scale and ident_ok(z, L)]
    return out


def zeros_single_hist(h, beta0, L, max_zero=8):
    """单直方图（在 β0 处采得）重加权求零点：h(E) ∝ n(E) e^{beta0 E}。"""
    h = np.asarray(h, float)
    E = np.arange(len(h), dtype=float)
    m = h > 0
    q = h[m] / h[m].sum(); Ee = E[m]
    scale = 8.0 * L ** (-1.2)
    ds = zeros_delta(q, Ee, scale, max_zero=max_zero)
    out = [beta0 + d for d in ds]
    return [z for z in out if abs(z - BETA_C) < scale and 0 < z.imag < scale and ident_ok(z, L)]


def newton_residual(p, E, beta, beta0):
    q, Ee = q_from_density(p, E, beta0)
    d = beta - beta0
    return abs((q * np.exp(d * Ee)).sum())


# ------------------------------------------------------------------ 数据与 WHAM
def load_data():
    data = {}
    for tag in ("A", "B"):
        fn = os.path.join(HERE, f"leyang_partial_{tag}.json")
        if not os.path.exists(fn):
            continue
        d = json.load(open(fn))
        for k, rec in d["data"].items():
            data[int(k)] = rec
    return data


def wham_for_L(rec, w=W_MAIN, hists=None):
    hs = [np.asarray(h, float) for h in (hists if hists is not None else rec["hists"])]
    betas = rec["betas"]
    lo, hi, mu, sd = window_bounds(hs, w)
    Ns = [h.sum() for h in hs]
    p, E, info = wham_density(betas, hs, Ns, lo, hi)
    return p, E, dict(lo=int(lo), hi=int(hi), mu=float(mu), sd=float(sd), iters=info["iters"])


def zeros_for_L(rec, L, w=W_MAIN, max_zero=8):
    p, E, win = wham_for_L(rec, w)
    zs = zeros_beta(p, E, BETA_C, L, max_zero=max_zero)
    return zs, win, p, E


# ------------------------------------------------------------------ 拟合
def fit_fixed_y(Ls, zb, y):
    """固定 y 的线性最小二乘：Reβ_n = β_c + a_n X, Imβ_n = b_n X, X=L^-y。"""
    n = len(zb[0])
    Ls = np.asarray(Ls, float); X = Ls ** (-y)
    rows = []; rhs = []
    for i, L in enumerate(Ls):
        for k in range(n):
            # Re 方程: β_c + a_k X = Re
            r = np.zeros(1 + 2 * n); r[0] = 1.0; r[1 + k] = X[i]
            rows.append(r); rhs.append(zb[i][k].real)
            # Im 方程: b_k X = Im
            r = np.zeros(1 + 2 * n); r[1 + n + k] = X[i]
            rows.append(r); rhs.append(zb[i][k].imag)
    A = np.array(rows); b = np.array(rhs)
    sol, *_ = np.linalg.lstsq(A, b, rcond=None)
    res = A @ sol - b
    return sol, float(res @ res)


def fit_free_y(Ls, zb, ygrid=None, ylo=0.8, yhi=2.0):
    if ygrid is None:
        ygrid = np.linspace(ylo, yhi, 241)
    best = None
    for y in ygrid:
        sol, ss = fit_fixed_y(Ls, zb, y)
        if best is None or ss < best[1]:
            best = (y, ss, sol)
    # 局部细化（黄金分割）
    y0 = best[0]; dy = ygrid[1] - ygrid[0]
    a, b = y0 - dy, y0 + dy
    gr = (np.sqrt(5) - 1) / 2
    c = b - gr * (b - a); d = a + gr * (b - a)
    fc = fit_fixed_y(Ls, zb, c)[1]; fd = fit_fixed_y(Ls, zb, d)[1]
    for _ in range(60):
        if fc < fd:
            b, d, fd = d, c, fc
            c = b - gr * (b - a); fc = fit_fixed_y(Ls, zb, c)[1]
        else:
            a, c, fc = c, d, fd
            d = a + gr * (b - a); fd = fit_fixed_y(Ls, zb, d)[1]
    y = 0.5 * (a + b)
    sol, ss = fit_fixed_y(Ls, zb, y)
    return dict(y=float(y), ss=float(ss), beta_c=float(sol[0]), a=[float(v) for v in sol[1:1 + len(zb[0])]],
                b=[float(v) for v in sol[1 + len(zb[0]):]], ygrid_best=float(best[0]))


def ratios(zb):
    n = len(zb[0])
    out = {}
    for k in range(1, n):
        out[f"R{k+1}1"] = [float(zb[i][k].imag / zb[i][0].imag) for i in range(len(zb))]
    return out


def crossing(Ls, zb):
    out = []
    for i in range(len(Ls)):
        for j in range(i + 1, len(Ls)):
            a, b = zb[i][0], zb[j][0]
            bc = (a.real * b.imag - b.real * a.imag) / (b.imag - a.imag)
            out.append(dict(pair=f"{Ls[i]}-{Ls[j]}", beta_c=float(bc), K_c=float(2 * bc / 3)))
    return out


def yeff_lowest(Ls, zb):
    Ls = np.asarray(Ls, float); im = np.array([z[0].imag for z in zb])
    A = np.vstack([np.ones_like(Ls), np.log(Ls)]).T
    sol, *_ = np.linalg.lstsq(A, np.log(im), rcond=None)
    return float(-sol[1])


# ------------------------------------------------------------------ bootstrap
def _resample_hists(rec, rng):
    hs = []
    for j in range(len(rec["hists"])):
        bl = np.asarray(rec["blocks"][j], float)   # (10, nb)
        pick = rng.integers(0, bl.shape[0], size=bl.shape[0])
        hs.append(bl[pick].sum(axis=0))
    return hs


def bootstrap(data, Ls, zb_full, nboot=NBOOT, w=W_MAIN):
    """预注册口径的 block bootstrap：每 (L,K) 重抽 10 块 → WHAM → 从全数据零点牛顿起步；
    任一零点不收敛即记失败（否决条款用）。另单列 z1（最低零点）bootstrap，作诊断。"""
    rng = np.random.default_rng(BOOT_SEED)
    out = []; z1out = []
    fail_count = {}
    for it in range(nboot):
        zb = []; z1 = []; ok = True
        for iL, L in enumerate(Ls):
            rec = data[L]
            hs = _resample_hists(rec, rng)
            try:
                p, E, win = wham_for_L(rec, w, hists=hs)
                q, Ee = q_from_density(p, E, BETA_C)
                scale = 8.0 * L ** (-1.2)
                zs = []
                for k, z0 in enumerate(zb_full[iL][:3]):
                    zz, nit, res = newton_zeros(z0 - BETA_C, q, Ee, tol=1e-12, maxit=60, box=1.5 * scale)
                    if zz is None or zz.imag <= 1e-8 or abs(zz) > scale:
                        fail_count[f"L{L}z{k+1}"] = fail_count.get(f"L{L}z{k+1}", 0) + 1
                        ok = False
                        continue
                    zs.append(BETA_C + zz)
                    if k == 0:
                        z1.append(BETA_C + zz)
                zb.append(zs)
            except Exception:
                ok = False
        if ok and len(zb) == len(Ls) and all(len(z) == 3 for z in zb):
            fit = fit_free_y(Ls, zb)
            out.append(dict(beta_c=fit["beta_c"], y=fit["y"], K_c=2 * fit["beta_c"] / 3,
                            R21=[float(zb[i][1].imag / zb[i][0].imag) for i in range(len(Ls))],
                            R31=[float(zb[i][2].imag / zb[i][0].imag) for i in range(len(Ls))]))
        if len(z1) == len(Ls):
            f1 = fit_free_y(Ls, [[z] for z in z1])
            z1out.append(dict(beta_c=f1["beta_c"], y=f1["y"], K_c=2 * f1["beta_c"] / 3))

    def summ(rows, keys):
        res = {}
        if not rows:
            return res
        arr = lambda key: np.array([o[key] for o in rows])
        for key in keys:
            v = arr(key)
            res[key] = dict(median=float(np.median(v)), lo=float(np.percentile(v, 2.5)),
                            hi=float(np.percentile(v, 97.5)), std=float(v.std()))
        return res

    succ = len(out)
    res = dict(nboot=nboot, success=succ, rate=succ / nboot, fail_count=fail_count)
    if succ:
        res.update(summ(out, ["beta_c", "y", "K_c"]))
        for key in ("R21", "R31"):
            m = np.array([o[key] for o in out])
            res[key] = dict(median=[float(v) for v in np.median(m, axis=0)],
                            lo=[float(v) for v in np.percentile(m, 2.5, axis=0)],
                            hi=[float(v) for v in np.percentile(m, 97.5, axis=0)])
    res["z1_only"] = dict(nboot=nboot, success=len(z1out), rate=len(z1out) / nboot,
                          **summ(z1out, ["beta_c", "y", "K_c"]))
    return res


# ------------------------------------------------------------------ 主流程
def main():
    t0 = time.time()
    data = load_data()
    Ls_all = sorted(data.keys())
    print(f"[analyze] Ls available: {Ls_all}", flush=True)
    out = {"beta_c_exact": BETA_C, "K_c_exact": K_C, "gate_K": GATE,
           "Ls_available": Ls_all, "w_main": W_MAIN, "nboot": NBOOT, "boot_seed": BOOT_SEED,
           "zeros": {}, "stability": {}, "fits": {}, "bootstrap": {}, "verdict": {}}

    # ---- 每 L 主口径零点
    zb_main = {}
    pE_main = {}
    for L in Ls_all:
        zs, win, p, E = zeros_for_L(data[L], L, W_MAIN, max_zero=8)
        zb_main[L] = zs
        pE_main[L] = (p, E)
        print(f"[L={L}] win={win['lo']}..{win['hi']} mu={win['mu']:.1f} sd={win['sd']:.1f} "
              f"iters={win['iters']} zeros={len(zs)}", flush=True)
        for k, z in enumerate(zs[:4]):
            print(f"   z{k+1}: beta={z.real:.6f}{z.imag:+.6f}i  L^1.2*(b-bc)={((z-BETA_C)*L**1.2).real:+.4f}"
                  f"{((z-BETA_C)*L**1.2).imag:+.4f}i  |M|={newton_residual(p, E, z, BETA_C):.2e}", flush=True)
        out["zeros"][str(L)] = dict(win=win, zeros=[[float(z.real), float(z.imag)] for z in zs])

    # ---- 稳定性
    for L in Ls_all:
        st = {}
        # (a) 窗口灵敏度
        for w in W_SENS:
            zs, win, p, E = zeros_for_L(data[L], L, w, max_zero=3)
            st[f"w={w}"] = [[float(z.real), float(z.imag)] for z in zs[:3]]
        # (b) 单直方图（j=0 即 K_c）重加权
        rec = data[L]
        h0 = np.asarray(rec["hists"][2], float)
        st["single"] = [[float(z.real), float(z.imag)] for z in zeros_single_hist(h0, rec["betas"][2], L, max_zero=3)]
        # (c) 去最外两点（j=-2,2）
        hs = [np.asarray(rec["hists"][j], float) for j in (1, 2, 3)]
        betas_sub = [rec["betas"][j] for j in (1, 2, 3)]
        lo, hi, mu, sd = window_bounds(hs, W_MAIN)
        Ns = [h.sum() for h in hs]
        p, E, info = wham_density(betas_sub, hs, Ns, lo, hi)
        st["no_outer"] = [[float(z.real), float(z.imag)] for z in zeros_beta(p, E, BETA_C, L, max_zero=3)]
        # 残差
        p0, E0 = pE_main[L]
        st["resid"] = [float(newton_residual(p0, E0, z, BETA_C)) for z in zb_main[L][:3]]
        # 相对漂移（对主口径前 3 个）
        drifts = {}
        for key in [f"w={w}" for w in W_SENS] + ["single", "no_outer"]:
            ref = st[key]
            dd = []
            for k in range(min(3, len(zb_main[L]), len(ref))):
                a = zb_main[L][k]; b = complex(ref[k][0], ref[k][1])
                dd.append(abs(a - b) / a.imag)
            drifts[key] = dd
        st["rel_drift"] = drifts
        # 近邻匹配诊断（缩放坐标 |Δz|<1 才算同一零点；避免缺根/换根时按序号错配）
        def match_drift(zm_list, zv_list):
            dd = []
            for z in zm_list[:3]:
                if not zv_list:
                    dd.append(None); continue
                cand = [complex(b[0], b[1]) for b in zv_list]
                best = min(cand, key=lambda c: abs((c - z) * L ** 1.2))
                d = abs(best - z) * L ** 1.2
                dd.append(round(abs(best - z) / z.imag, 4) if d < 1.0 else None)
            return dd
        st["rel_drift_matched"] = {key: match_drift(zb_main[L], st[key])
                                   for key in [f"w={w}" for w in W_SENS] + ["single", "no_outer"]}
        out["stability"][str(L)] = st
        print(f"[stab L={L}] " + " ".join(
            f"{k}:maxdrift={max(v) if v else float('nan'):.3f}" for k, v in drifts.items()), flush=True)

    # ---- 主拟合（L=8,12,16,24，n=1..3）
    Ls_fit = [L for L in LS_MAIN if L in zb_main and len(zb_main[L]) >= 3]
    zb_fit = [zb_main[L][:3] for L in Ls_fit]
    if len(Ls_fit) >= 2:
        fit_main = fit_free_y(Ls_fit, zb_fit)
        fit_12 = fit_fixed_y(Ls_fit, zb_fit, 1.2)
        fit_y_fix = dict(beta_c=float(fit_12[0][0]), K_c=float(2 * fit_12[0][0] / 3),
                         a=[float(v) for v in fit_12[0][1:4]], b=[float(v) for v in fit_12[0][4:7]],
                         ss=fit_12[1])
        out["fits"]["main"] = dict(Ls=Ls_fit, **fit_main,
                                   K_c=float(2 * fit_main["beta_c"] / 3), nu=float(1 / fit_main["y"]))
        out["fits"]["fixed_y_1.2"] = dict(Ls=Ls_fit, **fit_y_fix)
        out["fits"]["ratios"] = dict(Ls=Ls_fit, **ratios(zb_fit))
        out["fits"]["crossing"] = crossing(Ls_fit, zb_fit)
        out["fits"]["y_eff_lowest"] = yeff_lowest(Ls_fit, zb_fit)
        print(f"[fit main] beta_c={fit_main['beta_c']:.6f} K_c={2*fit_main['beta_c']/3:.6f} "
              f"y={fit_main['y']:.4f} nu={1/fit_main['y']:.4f}", flush=True)
        print(f"[fit y=1.2] beta_c={fit_y_fix['beta_c']:.6f} K_c={fit_y_fix['K_c']:.6f}", flush=True)
        print(f"[ratios] {out['fits']['ratios']}", flush=True)
        print(f"[cross] {out['fits']['crossing']}", flush=True)
        print(f"[y_eff lowest] {out['fits']['y_eff_lowest']:.4f}", flush=True)
        # 诊断：只用最低两个零点（n=1,2）拟合，避免 z3 高零点漂移拉偏
        fit_n12 = fit_free_y(Ls_fit, [z[:2] for z in zb_fit])
        out["fits"]["n12_only"] = dict(Ls=Ls_fit, **fit_n12,
                                       K_c=float(2 * fit_n12["beta_c"] / 3), nu=float(1 / fit_n12["y"]))
        print(f"[fit n=1,2] beta_c={fit_n12['beta_c']:.6f} K_c={2*fit_n12['beta_c']/3:.6f} y={fit_n12['y']:.4f}", flush=True)
        # 诊断：只用 z1 的 Im 斜率 + z1 交叉
        out["fits"]["z1_crossing"] = crossing(Ls_fit, [z[:1] for z in zb_fit])
        out["fits"]["z1_y_eff"] = yeff_lowest(Ls_fit, [z[:1] for z in zb_fit])
        print(f"[z1 only] y_eff={out['fits']['z1_y_eff']:.4f} cross=" +
              ", ".join(f"{c['pair']}:{c['K_c']:.5f}" for c in out["fits"]["z1_crossing"]), flush=True)
        # 敏感性：含 L=32 / 去 L=8
        if L_DIAG in zb_main and len(zb_main[L_DIAG]) >= 3:
            Ls2 = Ls_fit + [L_DIAG]
            f2 = fit_free_y(Ls2, [zb_main[L][:3] for L in Ls2])
            out["fits"]["with_L32"] = dict(Ls=Ls2, **f2, K_c=float(2 * f2["beta_c"] / 3), nu=float(1 / f2["y"]))
            print(f"[fit +L32] beta_c={f2['beta_c']:.6f} K_c={2*f2['beta_c']/3:.6f} y={f2['y']:.4f}", flush=True)
        if len(Ls_fit) >= 3 and Ls_fit[0] == 8:
            Ls3 = Ls_fit[1:]
            f3 = fit_free_y(Ls3, [zb_main[L][:3] for L in Ls3])
            out["fits"]["no_L8"] = dict(Ls=Ls3, **f3, K_c=float(2 * f3["beta_c"] / 3), nu=float(1 / f3["y"]))
            print(f"[fit -L8] beta_c={f3['beta_c']:.6f} K_c={2*f3['beta_c']/3:.6f} y={f3['y']:.4f}", flush=True)

        # ---- bootstrap
        bs = bootstrap(data, Ls_fit, [zb_main[L][:3] for L in Ls_fit])
        out["bootstrap"] = bs
        print(f"[boot] rate={bs['rate']:.3f} fail={bs['fail_count']} " + (f"K_c={bs['K_c']['median']:.6f} [{bs['K_c']['lo']:.6f},{bs['K_c']['hi']:.6f}] "
              f"y={bs['y']['median']:.4f} [{bs['y']['lo']:.4f},{bs['y']['hi']:.4f}]" if bs["success"] else ""), flush=True)
        bz = bs["z1_only"]
        print(f"[boot z1] rate={bz['rate']:.3f} K_c={bz['K_c']['median']:.6f} [{bz['K_c']['lo']:.6f},{bz['K_c']['hi']:.6f}] "
              f"y={bz['y']['median']:.4f} [{bz['y']['lo']:.4f},{bz['y']['hi']:.4f}] "
              f"nu={1/bz['y']['median']:.4f}", flush=True)

        # ---- 否决条款检查
        max_drift = 0.0
        for L in Ls_all:
            for v in out["stability"][str(L)]["rel_drift"].values():
                if v:
                    max_drift = max(max_drift, max(v))
        max_res = max(max(out["stability"][str(L)]["resid"]) for L in Ls_all)
        dead = (max_drift > 0.15) or (max_res > 1e-8) or (bs["success"] and bs["rate"] < 0.9)
        kc = out["fits"]["main"]["K_c"]
        gate_pass = GATE[0] <= kc <= GATE[1]
        matched_vals = []
        for L in Ls_all:
            for v in out["stability"][str(L)]["rel_drift_matched"].values():
                for x in v:
                    if x is not None:
                        matched_vals.append(x)
        kc_z1 = bs["z1_only"]["K_c"]["median"]
        out["verdict"] = dict(max_rel_drift=float(max_drift), max_resid=float(max_res),
                              bootstrap_rate=float(bs["rate"]), dead_triggered=bool(dead),
                              gate_pass=bool(gate_pass), gate_K=GATE, K_c_main=float(kc),
                              max_rel_drift_matched=float(max(matched_vals)) if matched_vals else None,
                              gate_pass_z1=bool(GATE[0] <= kc_z1 <= GATE[1]),
                              K_c_z1_boot_median=float(kc_z1))
        print(f"[verdict] gate_pass={gate_pass} K_c={kc:.6f} dead={dead} "
              f"max_drift={max_drift:.3f} max_resid={max_res:.2e} boot_rate={bs['rate']:.3f}", flush=True)

    out["elapsed_s"] = time.time() - t0
    with open(os.path.join(HERE, "leyang_result.json"), "w") as f:
        json.dump(out, f, indent=1)
    print(f"[analyze] done {out['elapsed_s']:.0f}s", flush=True)


if __name__ == "__main__":
    main()
