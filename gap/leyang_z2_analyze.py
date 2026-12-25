#!/usr/bin/env python3
"""质量间隙线 · 零点比值法 z2 补测分析（2026-12-25 下午）。

预注册：leyang_z2_prereg_20261225.md（只取 n=1,2；其余口径沿用首跑）。
读 leyang_z2_partial_{A,B}.json → WHAM → 零点 → 稳定性 → n=1,2 主拟合 → bootstrap → 闸门。
"""
import json, os, time
import numpy as np
import leyang_analyze as LA
from leyang_lib import window_bounds, wham_density, newton_zeros

HERE = os.path.dirname(os.path.abspath(__file__))
BETA_C = LA.BETA_C
K_C = LA.K_C
GATE = LA.GATE
LS = [8, 12, 16, 24]
W_MAIN = 4.5
W_SENS = [3.5, 6.0]
NBOOT = 200
BOOT_SEED = 20261225


def load_data():
    data = {}
    for tag in ("A", "B"):
        fn = os.path.join(HERE, f"leyang_z2_partial_{tag}.json")
        if not os.path.exists(fn):
            continue
        d = json.load(open(fn))
        for k, rec in d["data"].items():
            data[int(k)] = rec
    return data


def _resample(rec, rng):
    hs = []
    for j in range(len(rec["hists"])):
        bl = np.asarray(rec["blocks"][j], float)
        pick = rng.integers(0, bl.shape[0], size=bl.shape[0])
        hs.append(bl[pick].sum(axis=0))
    return hs


def wham_with(rec, hists, w=W_MAIN):
    hs = [np.asarray(h, float) for h in hists]
    lo, hi, mu, sd = window_bounds(hs, w)
    Ns = [h.sum() for h in hs]
    p, E, info = wham_density(rec["betas"], hs, Ns, lo, hi)
    return p, E, dict(lo=int(lo), hi=int(hi), mu=float(mu), sd=float(sd), iters=info["iters"])


def zeros12(p, E, L, max_zero=3):
    zs = LA.zeros_beta(p, E, BETA_C, L, max_zero=max_zero)
    return zs[:2]


def rel_drift(zref, zcmp):
    out = []
    for a, b in zip(zref, zcmp):
        out.append(float(abs(a - b) / a.imag))
    return out


def matched_drift(zref, zcmp, L):
    out = []
    for z in zref:
        if not zcmp:
            out.append(None); continue
        best = min(zcmp, key=lambda c: abs((c - z) * L ** 1.2))
        d = abs(best - z) * L ** 1.2
        out.append(round(float(abs(best - z) / z.imag), 4) if d < 1.0 else None)
    return out


def fit_stats(Ls, zb):
    """zb: list over L of [z1, z2]."""
    out = {}
    f = LA.fit_free_y(Ls, zb)
    out["main_n12"] = dict(Ls=Ls, **f, K_c=float(2 * f["beta_c"] / 3), nu=float(1 / f["y"]))
    sol, ss = LA.fit_fixed_y(Ls, zb, 1.2)
    out["fixed_y_1.2"] = dict(beta_c=float(sol[0]), K_c=float(2 * sol[0] / 3),
                              a=[float(v) for v in sol[1:3]], b=[float(v) for v in sol[3:5]], ss=float(ss))
    if len(Ls) >= 3:
        f3 = LA.fit_free_y(Ls[1:], [z for z in zb[1:]])
        out["no_L8"] = dict(Ls=Ls[1:], **f3, K_c=float(2 * f3["beta_c"] / 3), nu=float(1 / f3["y"]))
    f1 = LA.fit_free_y(Ls, [[z[0]] for z in zb])
    out["z1_only"] = dict(Ls=Ls, **f1, K_c=float(2 * f1["beta_c"] / 3), nu=float(1 / f1["y"]))
    out["R21"] = {str(L): float(zb[i][1].imag / zb[i][0].imag) for i, L in enumerate(Ls)}
    return out


def main():
    t0 = time.time()
    data = load_data()
    Ls_all = sorted(data.keys())
    out = {"beta_c_exact": BETA_C, "K_c_exact": K_C, "gate_K": GATE, "Ls": Ls_all,
           "w_main": W_MAIN, "nboot": NBOOT, "boot_seed": BOOT_SEED,
           "zeros": {}, "stability": {}, "fits": {}, "bootstrap": {}, "verdict": {}}
    zb_main = {}
    pE = {}
    for L in Ls_all:
        p, E, win = wham_with(data[L], data[L]["hists"], W_MAIN)
        zs = zeros12(p, E, L)
        zb_main[L] = zs
        pE[L] = (p, E)
        out["zeros"][str(L)] = dict(win=win, zeros=[[float(z.real), float(z.imag)] for z in zs],
                                    resid=[float(LA.newton_residual(p, E, z, BETA_C)) for z in zs])
        print(f"[L={L}] win={win['lo']}..{win['hi']} iters={win['iters']} "
              f"z1={zs[0].real:.6f}{zs[0].imag:+.6f}i z2={zs[1].real:.6f}{zs[1].imag:+.6f}i "
              f"R21={zs[1].imag/zs[0].imag:.4f}", flush=True)

    # 稳定性
    for L in Ls_all:
        rec = data[L]
        st = {}
        for w in W_SENS:
            p, E, win = wham_with(rec, rec["hists"], w)
            st[f"w={w}"] = zeros12(p, E, L)
        h0 = np.asarray(rec["hists"][2], float)
        st["single"] = LA.zeros_single_hist(h0, rec["betas"][2], L, max_zero=3)[:2]
        hs = [np.asarray(rec["hists"][j], float) for j in (1, 2, 3)]
        betas_sub = [rec["betas"][j] for j in (1, 2, 3)]
        lo, hi, mu, sd = window_bounds(hs, W_MAIN)
        p, E, info = wham_density(betas_sub, hs, [h.sum() for h in hs], lo, hi)
        st["no_outer"] = zeros12(p, E, L)
        drifts = {k: rel_drift(zb_main[L], v) for k, v in st.items()}
        matched = {k: matched_drift(zb_main[L], v, L) for k, v in st.items()}
        out["stability"][str(L)] = {
            "cmp": {k: [[float(z.real), float(z.imag)] for z in v] for k, v in st.items()},
            "rel_drift": drifts, "rel_drift_matched": matched,
            "resid": [float(LA.newton_residual(pE[L][0], pE[L][1], z, BETA_C)) for z in zb_main[L]],
        }
        print(f"[stab L={L}] " + " ".join(f"{k}:{max(v):.3f}" for k, v in drifts.items()), flush=True)

    # 拟合
    zb_fit = [zb_main[L] for L in LS]
    fits = fit_stats(LS, zb_fit)
    out["fits"] = fits
    f = fits["main_n12"]
    print(f"[fit n=1,2] K_c={f['K_c']:.6f} beta_c={f['beta_c']:.6f} y={f['y']:.4f} nu={f['nu']:.4f}", flush=True)
    print(f"[fit y=1.2] K_c={fits['fixed_y_1.2']['K_c']:.6f}", flush=True)
    print(f"[fit no_L8] K_c={fits['no_L8']['K_c']:.6f} y={fits['no_L8']['y']:.4f}", flush=True)
    print(f"[fit z1]    K_c={fits['z1_only']['K_c']:.6f} y={fits['z1_only']['y']:.4f}", flush=True)
    print(f"[R21] {fits['R21']}", flush=True)

    # bootstrap（n=1,2）
    rng = np.random.default_rng(BOOT_SEED)
    ok_rows = []; fail = {}
    z1_rows = []
    for it in range(NBOOT):
        zb = []; z1 = []; ok = True
        for iL, L in enumerate(LS):
            rec = data[L]
            hs = _resample(rec, rng)
            try:
                p, E, win = wham_with(rec, hs, W_MAIN)
                q, Ee = LA.q_from_density(p, E, BETA_C)
                scale = 8.0 * L ** (-1.2)
                zs = []
                for k, z0 in enumerate(zb_main[L][:2]):
                    zz, nit, res = newton_zeros(z0 - BETA_C, q, Ee, tol=1e-12, maxit=60, box=1.5 * scale)
                    if zz is None or zz.imag <= 1e-8 or abs(zz) > scale:
                        fail[f"L{L}z{k+1}"] = fail.get(f"L{L}z{k+1}", 0) + 1
                        ok = False
                        continue
                    zs.append(BETA_C + zz)
                    if k == 0:
                        z1.append(BETA_C + zz)
                zb.append(zs)
            except Exception:
                ok = False
        if ok and len(zb) == len(LS) and all(len(z) == 2 for z in zb):
            ft = LA.fit_free_y(LS, zb)
            ok_rows.append(dict(K_c=2 * ft["beta_c"] / 3, y=ft["y"],
                                R21=[float(zb[i][1].imag / zb[i][0].imag) for i in range(len(LS))]))
        if len(z1) == len(LS):
            f1 = LA.fit_free_y(LS, [[z] for z in z1])
            z1_rows.append(dict(K_c=2 * f1["beta_c"] / 3, y=f1["y"]))

    def summ(rows, keys):
        if not rows:
            return {}
        res = {}
        for key in keys:
            v = np.array([o[key] for o in rows], float)
            res[key] = dict(median=float(np.median(v)), lo=float(np.percentile(v, 2.5)),
                            hi=float(np.percentile(v, 97.5)), std=float(v.std()))
        return res

    bs = dict(nboot=NBOOT, success=len(ok_rows), rate=len(ok_rows) / NBOOT, fail_count=fail)
    bs.update(summ(ok_rows, ["K_c", "y"]))
    if ok_rows:
        m = np.array([o["R21"] for o in ok_rows])
        bs["R21"] = dict(median=[float(v) for v in np.median(m, axis=0)],
                         lo=[float(v) for v in np.percentile(m, 2.5, axis=0)],
                         hi=[float(v) for v in np.percentile(m, 97.5, axis=0)])
    bs["z1_only"] = dict(success=len(z1_rows), rate=len(z1_rows) / NBOOT, **summ(z1_rows, ["K_c", "y"]))
    out["bootstrap"] = bs
    print(f"[boot n=1,2] rate={bs['rate']:.3f} fail={fail}", flush=True)
    if ok_rows:
        print(f"   K_c={bs['K_c']['median']:.6f} [{bs['K_c']['lo']:.6f},{bs['K_c']['hi']:.6f}] "
              f"y={bs['y']['median']:.4f} [{bs['y']['lo']:.4f},{bs['y']['hi']:.4f}]", flush=True)
    bz = bs["z1_only"]
    print(f"[boot z1] rate={bz['rate']:.3f} K_c={bz.get('K_c',{}).get('median',float('nan')):.6f}", flush=True)

    # 判定
    max_drift = 0.0
    for L in Ls_all:
        for v in out["stability"][str(L)]["rel_drift"].values():
            if v:
                max_drift = max(max_drift, max(v))
    max_res = max(max(out["stability"][str(L)]["resid"]) for L in Ls_all)
    kc = fits["main_n12"]["K_c"]
    gate_pass = GATE[0] <= kc <= GATE[1]
    dead = (max_drift > 0.15) or (max_res > 1e-8) or (bs["rate"] < 0.9)
    out["verdict"] = dict(max_drift=float(max_drift), max_res=float(max_res),
                          boot_rate=float(bs["rate"]), gate_pass=bool(gate_pass),
                          dead_clause=bool(dead),
                          K_c_main=float(kc),
                          conclusion=("z2 补测通过" if (gate_pass and not dead) else
                                      ("闸门未过" if not gate_pass else "受阻条款触发")))
    print(f"[verdict] gate_pass={gate_pass} dead={dead} K_c={kc:.6f}", flush=True)
    with open(os.path.join(HERE, "leyang_z2_result.json"), "w") as fh:
        json.dump(out, fh, indent=1)
    print(f"[done] {time.time()-t0:.0f}s", flush=True)


if __name__ == "__main__":
    main()
