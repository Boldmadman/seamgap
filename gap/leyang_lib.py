#!/usr/bin/env python3
"""质量间隙线 · Lee-Yang/Fisher 零点比值法公共库（2026-12-25 ）。

约定：
- q=3 Potts，H = -β_P Σ_bonds δ(s_i,s_j)，β_P = (3/2) K（Z_3 clock 单位换算）；
- 能量 E = 等值键数 ∈ [0, 2L²]；
- 复 β 零点（Fisher 零点，本文沿用「Lee-Yang 零点」叫法）；
- Swendsen-Wang 簇更新取样直方图（每 K 点分 nblocks 块，供 block bootstrap）；
- 多直方图 WHAM 合并 → 密度 n(E) → 多项式求根 + 牛顿精化定位零点。
"""
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components


# ---------------------------------------------------------------- 模拟
def sw_hist(L, K, sweeps, burn, seed, nblocks=10):
    """Swendsen-Wang 簇更新，返回总直方图与分块直方图（E=等值键数）。"""
    beta = 1.5 * K
    p = 1.0 - np.exp(-beta)
    rng = np.random.default_rng(seed)
    s = rng.integers(0, 3, size=(L, L))
    N = L * L
    idx = np.arange(N).reshape(L, L)
    nb = 2 * L * L + 1
    hist = np.zeros(nb, dtype=np.int64)
    blocks = np.zeros((nblocks, nb), dtype=np.int64)
    rng_h = np.roll(idx, -1, axis=1)
    rng_v = np.roll(idx, -1, axis=0)
    for t in range(sweeps + burn):
        same_h = (s == np.roll(s, -1, axis=1))
        same_v = (s == np.roll(s, -1, axis=0))
        act_h = same_h & (rng.random((L, L)) < p)
        act_v = same_v & (rng.random((L, L)) < p)
        a = idx[act_h]; b = rng_h[act_h]
        c = idx[act_v]; d = rng_v[act_v]
        rows = np.concatenate([a, b, c, d])
        cols = np.concatenate([b, a, d, c])
        if len(rows):
            g = coo_matrix((np.ones(len(rows), dtype=np.int8), (rows, cols)), shape=(N, N))
            ncomp, labels = connected_components(g, directed=False)
        else:
            ncomp, labels = N, np.arange(N)
        s = rng.integers(0, 3, size=ncomp)[labels].reshape(L, L)
        if t >= burn:
            E = int((np.roll(s, 1, 0) == s).sum() + (np.roll(s, 1, 1) == s).sum())
            hist[E] += 1
            bl = min((t - burn) * nblocks // sweeps, nblocks - 1)
            blocks[bl, E] += 1
    return hist, blocks


# ---------------------------------------------------------------- WHAM
def wham_density(betas, hists, Ns, E_lo, E_hi, tol=1e-10, maxit=2000):
    """Ferrenberg-Swendsen 多直方图 WHAM。

    betas: list of real β_j (Potts 单位)
    hists: list of hist arrays (same length 2L²+1)
    Ns: list of total counts per histogram
    E_lo..E_hi: 截断窗口
    返回 n(E)（归一化到 sum=1，任意全局常数无影响）与 WHAM 收敛信息。
    """
    J = len(betas)
    E = np.arange(E_lo, E_hi + 1, dtype=float)
    H = np.array([h[E_lo:E_hi + 1] for h in hists], dtype=float)  # (J, nE)
    betas = np.asarray(betas, dtype=float)
    Ns = np.asarray(Ns, dtype=float)
    E_ref = float((H.sum(axis=0) * E).sum() / H.sum())
    # log Z_j'  (Z_j' = Z_j e^{-beta_j E_ref})
    logZ = np.zeros(J)
    logN = np.log(Ns)
    for it in range(maxit):
        # log denom_j(E) = log N_j + beta_j (E-E_ref) - logZ_j
        a = logN[:, None] + betas[:, None] * (E[None, :] - E_ref) - logZ[:, None]
        amax = a.max(axis=0)
        denom = np.exp(amax) * np.exp(a - amax).sum(axis=0)
        nE = H.sum(axis=0) / denom
        # 更新 Z_j' = sum_E nE(E) exp(beta_j (E-E_ref))
        newlogZ = np.empty(J)
        for j in range(J):
            b = np.log(np.maximum(nE, 1e-300)) + betas[j] * (E - E_ref)
            m = b.max()
            newlogZ[j] = m + np.log(np.exp(b - m).sum())
        # 归一化：减去共同的平移（不影响 n(E) 的零点）
        shift = newlogZ.mean()
        newlogZ = newlogZ - shift
        diff = np.abs(newlogZ - logZ).max()
        logZ = newlogZ
        if diff < tol:
            break
    p = nE / nE.sum()
    return p, E, {"iters": it + 1, "diff": float(diff)}


def window_bounds(hists, w_sigma=4.5):
    """按合并直方图（各 K 点求和）定 E 窗口 μ±wσ。"""
    h = np.sum([np.asarray(x, dtype=float) for x in hists], axis=0)
    E = np.arange(len(h), dtype=float)
    mu = (h * E).sum() / h.sum()
    sd = np.sqrt((h * (E - mu) ** 2).sum() / h.sum())
    lo = int(np.floor(mu - w_sigma * sd)); hi = int(np.ceil(mu + w_sigma * sd))
    lo = max(lo, 0); hi = min(hi, len(h) - 1)
    # 确保窗口内没有全零的尾部空洞：向内裁剪
    tot = h[lo:hi + 1]
    return lo, hi, mu, sd


# ---------------------------------------------------------------- 零点
def poly_zeros(p, E, scale_hint):
    """p(E) 为归一化概率（E 等间隔整数）；返回 δ 平面候选零点（Im>0, |δ|<scale_hint）。"""
    coef = np.asarray(p, dtype=float).copy()
    # 去掉两端可忽略系数
    nz = np.nonzero(coef > 1e-12 * coef.max())[0]
    if len(nz) < 3:
        return np.array([])
    c = coef[nz[0]:nz[-1] + 1]
    c = c / c.max()
    roots = np.roots(c[::-1])
    roots = roots[np.abs(roots) > 0]
    d = np.log(roots.astype(complex))
    out = []
    for z in d:
        for k in (-2, -1, 0, 1, 2):
            zz = z + 2j * np.pi * k
            if 1e-7 < zz.imag < scale_hint and abs(zz.real) < scale_hint:
                out.append(zz)
    return np.array(out)


def newton_zeros(z, p, E, tol=1e-13, maxit=80, box=1.0):
    """对 M(δ)=Σ p_E e^{δE} 做牛顿精化；E 为实际能量值数组。"""
    E = np.asarray(E, dtype=float)
    p = np.asarray(p, dtype=float)
    z = complex(z)
    for it in range(maxit):
        w = p * np.exp(z * E)
        f = w.sum(); fp = (w * E).sum()
        if not np.isfinite(f) or abs(fp) < 1e-300:
            return None, it, None
        step = f / fp
        z = z - step
        if abs(step) < tol:
            f2 = (p * np.exp(z * E)).sum()
            return z, it, abs(f2)
        if abs(z.imag) > box or abs(z.real) > box:
            return None, it, None
    return None, maxit, None


def find_zeros(p, E, scale_hint, box=1.0, w_merge=1e-5, max_zero=8):
    """多项式候选 → 牛顿精化 → 去重排序。返回 (zeros, n_poly_candidates)。"""
    cand = poly_zeros(p, E, scale_hint)
    out = []
    for z in cand:
        zz, it, res = newton_zeros(z, p, E, box=box)
        if zz is None or zz.imag <= 1e-8:
            continue
        if abs(zz) > scale_hint:
            continue
        if all(abs(zz - o) > w_merge for o in out):
            out.append(zz)
    out.sort(key=lambda z: z.imag)
    return out[:max_zero], len(cand)
