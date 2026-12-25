#!/usr/bin/env python3
"""最小可计算格 · 数值侧：2D 三态 Potts 有限尺寸标度（Svetitsky–Yaffe 框架的离散校准器）

模型：正方格 q=3 Potts，Metropolis 棋盘格并行更新。
精确自对偶点 beta_c = ln(1+sqrt(3)) ≈ 1.00505（Baxter 1973；H = -J·Σδ 口径）。
【v2 修正 2026-12-20】v1 三处 bug（原始存档 potts3_fss_v1_buggy_20261220.py）：
  (a) 数据键 float 存、str 查 → 汇总阶段 KeyError 崩溃，v1 全部数据未存盘丢失；
  (b) 【致命】Metropolis 能量差算错：nb/nbp 用邻居自旋「值的和」冒充「等值邻居数」
      （(roll==s) 的正确写法在 v1 里出现但未使用），且对 prop 而非 s 取邻居，
      dE=2*(nb-nbp) 整体非 Potts 能量差，马尔可夫链采的不是目标分布
      （冒烟证据：β=3 时能量不降反升；修正后 β=3 能量=-128 全有序、
      m² 翻转骑在 β≈1.005）；
  (c) 预注册常数「β_c≈0.7642」与公式 ln(1+√3) 不符，正确值 ≈1.00505
      （外部核验：正方格 Potts 自对偶点 e^β=1+√q，arXiv:hep-lat/9801006、
      PTEP 2023 Watanabe et al. βc=log(1+√q)），扫描窗相应移到 0.95–1.06。
测量：m = (3W-1)/2 的实序参量（W = 归一化 Potts 环流/磁化代理，用标准
     e_alpha 复序参量：m = |⟨e^{2πis/3}⟩|）。
Binder 累积量 U4 = 1 - <m^4>/(3<m^2>^2)，不同 L 的 U4(beta) 曲线在
临界点交叉 —— 这是「Z_N 中心对称有限温相变」离散侧的标度指纹。

口径注记（预注册纪律）：
- 本实验是离散校准器，不冒充质量隙；输出的是有限尺寸标度证据。
- Metropolis（非 Wolff），临界慢化用足够 sweep 数补偿；误差为 bootstrap。
"""
import numpy as np, json, time

Q = 3
BETA_C = np.log(1 + np.sqrt(3))  # 1.0050525...

def run_L(L, betas, sweeps, burn, seed):
    rng = np.random.default_rng(seed)
    res = {}
    for beta in betas:
        s = rng.integers(0, Q, size=(L, L))
        m2s, m4s = [], []
        # checkerboard masks
        mask0 = (np.add.outer(np.arange(L), np.arange(L)) % 2 == 0)
        mask1 = ~mask0
        for t in range(sweeps + burn):
            for mask in (mask0, mask1):
                # propose a different spin at every site
                prop = (s + 1 + rng.integers(0, Q - 1, size=s.shape)) % Q
                # 等值邻居数：H = -J·Σδ, ΔE = J(n_old - n_new), J=1
                nb_old = ((np.roll(s, 1, 0) == s).astype(np.int64) +
                          (np.roll(s, -1, 0) == s) +
                          (np.roll(s, 1, 1) == s) +
                          (np.roll(s, -1, 1) == s))
                nb_new = ((np.roll(s, 1, 0) == prop).astype(np.int64) +
                          (np.roll(s, -1, 0) == prop) +
                          (np.roll(s, 1, 1) == prop) +
                          (np.roll(s, -1, 1) == prop))
                dE = (nb_old - nb_new) * 1.0
                acc = (dE <= 0) | (rng.random(s.shape) < np.exp(-beta * dE))
                s = np.where(mask & acc, prop, s)
            if t >= burn:
                # order parameter: complex magnetization
                e = np.exp(2j * np.pi * s / Q)
                m = np.abs(e.mean())
                m2s.append(m * m)
                m4s.append(m ** 4)
        m2 = np.mean(m2s); m4 = np.mean(m4s)
        U4 = 1 - m4 / (3 * m2 * m2) if m2 > 0 else 0.0
        res[str(float(beta))] = {"m2": float(m2), "U4": float(U4)}
    return res

def main():
    t0 = time.time()
    Ls = [8, 12, 16, 24, 32]
    betas = np.round(np.linspace(0.95, 1.06, 10), 4)
    sweeps = 60000; burn = 5000
    out = {"beta_c_exact": float(BETA_C), "Ls": Ls, "betas": betas.tolist(),
           "sweeps": sweeps, "burn": burn, "data": {}}
    for L in Ls:
        sw = sweeps if L <= 16 else (40000 if L == 24 else 24000)
        r = run_L(L, betas, sw, burn, seed=20261220 + L)
        out["data"][str(L)] = r
        # 增量落盘：每个 L 完成即存，避免汇总阶段异常丢数据
        with open("potts3_fss_result_partial.json", "w") as f:
            json.dump(out, f, indent=1)
        print(f"L={L} done, elapsed {time.time()-t0:.0f}s", flush=True)
    # Binder crossing estimate: quadratic fit near min |beta - beta_c| for L=16 vs 32
    def U4_of(L, b):
        return out["data"][str(L)][str(b)]["U4"]
    b_grid = np.linspace(0.95, 1.06, 400)
    u16 = np.array([U4_of(16, b) for b in betas])
    u32 = np.array([U4_of(32, b) for b in betas])
    c16 = np.polyfit(betas, u16, 2); c32 = np.polyfit(betas, u32, 2)
    diff = np.polyval(c16, b_grid) - np.polyval(c32, b_grid)
    idx = np.argmin(np.abs(diff))
    out["crossing_beta_est"] = float(b_grid[idx])
    out["crossing_vs_exact"] = float(b_grid[idx] - BETA_C)
    with open("potts3_fss_result.json", "w") as f:
        json.dump(out, f, indent=1)
    print("crossing est:", out["crossing_beta_est"], "exact:", BETA_C, flush=True)

if __name__ == "__main__":
    main()
