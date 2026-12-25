#!/usr/bin/env python3
"""精扫分析：合并 A/B partial → U4 交叉点 + block-bootstrap + 外推拟合 → 结果 json + 核对 md。

口径写死在 zn_deconf_fine_prereg_20261224.md §4–5：
- 全部 10 个 (L1,L2) 对，U4 差变号处线性插值
- 主簇 = 与中位数偏差 <= 2*MAD；主簇中位数 = 点估计
- block-bootstrap 200 次（种子 20261225），16/84 分位
- N=3: K_c + a*L_eff^{-6/5}; N=4: K_c + a/L + b*ln(L)/L; N=5/6: 自由 omega 诊断
"""
import json, os
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
NB = 200
BS_SEED = 20261225
LS_ALL = [8, 12, 16, 24, 32]
GATE_N3 = (0.66333, 0.67674)
COARSE_BAND = {"4": (0.874, 0.897, 0.04), "5": (0.988, 1.056, 0.08), "6": (1.02, 1.16, 0.08)}


def load_merged():
    data, done = {}, []
    for tag in ("A", "B"):
        p = os.path.join(HERE, f"zn_deconf_fine_partial_{tag}.json")
        if not os.path.exists(p):
            continue
        d = json.load(open(p))
        done += d.get("done", [])
        for N, perL in d["data"].items():
            data.setdefault(N, {}).update(perL)
    return data, done


def betas_of(N, perL):
    return sorted(float(k) for k in perL[str(LS_ALL[0])].keys())


def crossings_from_U(U, betas, Ls):
    cr = []
    for i in range(len(Ls)):
        for j in range(i + 1, len(Ls)):
            d = U[Ls[j]] - U[Ls[i]]
            for k in range(len(betas) - 1):
                if d[k] == 0 or (d[k] < 0) != (d[k + 1] < 0):
                    t = abs(d[k]) / (abs(d[k]) + abs(d[k + 1]))
                    cr.append((Ls[i], Ls[j], float(betas[k] + t * (betas[k + 1] - betas[k]))))
    return cr


def main_cluster(cr):
    if not cr:
        return None, []
    vals = np.array([c[2] for c in cr])
    med = np.median(vals)
    mad = np.median(np.abs(vals - med))
    keep = np.ones(len(vals), bool) if mad == 0 else np.abs(vals - med) <= 2 * mad
    return float(np.median(vals[keep])), [cr[i] for i in range(len(cr)) if keep[i]]


def fit_power(cr, omega):
    x = np.array([(c[0] * c[1]) ** 0.5 for c in cr]); y = np.array([c[2] for c in cr])
    A = np.vstack([np.ones_like(x), x ** (-omega)]).T
    coef, *_ = np.linalg.lstsq(A, y, rcond=None)
    return float(coef[0])


def fit_power_free(cr):
    x = np.array([(c[0] * c[1]) ** 0.5 for c in cr]); y = np.array([c[2] for c in cr])
    best = None
    for om in np.arange(0.1, 2.0001, 0.05):
        A = np.vstack([np.ones_like(x), x ** (-om)]).T
        coef, *_ = np.linalg.lstsq(A, y, rcond=None)
        sse = float(np.sum((A @ coef - y) ** 2))
        if best is None or sse < best[0]:
            best = (sse, float(om), float(coef[0]))
    return best


def fit_log(cr):
    x = np.array([(c[0] * c[1]) ** 0.5 for c in cr]); y = np.array([c[2] for c in cr])
    A = np.vstack([np.ones_like(x), x ** -1, x ** -1 * np.log(x)]).T
    coef, *_ = np.linalg.lstsq(A, y, rcond=None)
    return float(coef[0])


def lag1(series):
    s = np.asarray(series, float)
    if s.std() == 0:
        return 0.0
    a, b = s[:-1] - s.mean(), s[1:] - s.mean()
    return float(np.sum(a * b) / np.sqrt(np.sum(a * a) * np.sum(b * b)))


def main():
    data, done = load_merged()
    missing = [f"{N}:{L}" for N in ("3", "4", "5", "6") for L in LS_ALL if f"{N}:{L}" not in done]
    if missing:
        print("MISSING units:", missing)
        return 1
    out = {"Ls": LS_ALL, "nblocks": 10, "nboot": NB, "bs_seed": BS_SEED,
           "units": done, "N": {}}
    rng = np.random.default_rng(BS_SEED)
    for N in ("3", "4", "5", "6"):
        perL = data[N]
        betas = betas_of(N, perL)
        # point estimate
        U = {L: np.array([perL[str(L)][str(b)]["U4"] for b in betas]) for L in LS_ALL}
        cr = crossings_from_U(U, betas, LS_ALL)
        med, cl = main_cluster(cr)
        rec = {"betas": betas, "point_crossings": cr, "point_median": med,
               "main_cluster": cl}
        # bootstrap
        bs_med, bs_ext = [], []
        for _ in range(NB):
            Ub = {}
            for L in LS_ALL:
                Ub[L] = np.zeros(len(betas))
                for i, b in enumerate(betas):
                    blk = perL[str(L)][str(b)]["blocks"]
                    m2b = np.array(blk["m2"]); m4b = np.array(blk["m4"])
                    nb = np.array(blk["n"], float)
                    idx = rng.integers(0, len(nb), len(nb))
                    m2 = m2b[idx].sum() / nb[idx].sum()
                    m4 = m4b[idx].sum() / nb[idx].sum()
                    Ub[L][i] = 1 - m4 / (3 * m2 * m2) if m2 > 0 else 0.0
            crb = crossings_from_U(Ub, betas, LS_ALL)
            mb, clb = main_cluster(crb)
            if mb is not None:
                bs_med.append(mb)
                if N == "3" and clb:
                    bs_ext.append(fit_power(clb, 1.2))
                elif N == "4" and len(clb) >= 3:
                    bs_ext.append(fit_log(clb))
        rec["boot_median"] = {"p16": float(np.percentile(bs_med, 16)),
                              "p50": float(np.percentile(bs_med, 50)),
                              "p84": float(np.percentile(bs_med, 84))}
        if N == "3" and cl:
            rec["extrap_omega_1.2"] = fit_power(cl, 1.2)
            rec["extrap_free"] = fit_power_free(cl)
            if bs_ext:
                rec["extrap_boot"] = {"p16": float(np.percentile(bs_ext, 16)),
                                      "p50": float(np.percentile(bs_ext, 50)),
                                      "p84": float(np.percentile(bs_ext, 84))}
        if N == "4" and len(cl) >= 3:
            rec["extrap_log"] = fit_log(cl)
            rec["extrap_free"] = fit_power_free(cl)
            if bs_ext:
                rec["extrap_boot"] = {"p16": float(np.percentile(bs_ext, 16)),
                                      "p50": float(np.percentile(bs_ext, 50)),
                                      "p84": float(np.percentile(bs_ext, 84))}
        if N in ("5", "6") and cl:
            rec["extrap_free"] = fit_power_free(cl)
        # L=32 pair crossings & local update diagnostic
        rec["L32_crossings"] = [c for c in cr if c[0] == 32 or c[1] == 32]
        ac_m2, ac_e = [], []
        for b in betas:
            blk = perL["32"][str(b)]["blocks"]
            ac_m2.append(lag1(np.array(blk["m2"]) / np.maximum(np.array(blk["n"]), 1)))
            ac_e.append(lag1(np.array(blk["e"]) / np.maximum(np.array(blk["n"]), 1)))
        rec["lag1_L32"] = {"m2_median": float(np.median(ac_m2)),
                           "e_median": float(np.median(ac_e))}
        out["N"][N] = rec
    with open(os.path.join(HERE, "zn_deconf_fine_result.json"), "w") as f:
        json.dump(out, f, indent=1)
    print("wrote zn_deconf_fine_result.json")
    for N in ("3", "4", "5", "6"):
        r = out["N"][N]
        print(f"N={N}: median {r['point_median']:.4f}  cluster n={len(r['main_cluster'])}  "
              f"boot [{r['boot_median']['p16']:.4f},{r['boot_median']['p84']:.4f}]  "
              f"ext={r.get('extrap_omega_1.2', r.get('extrap_log', r.get('extrap_free')))}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
