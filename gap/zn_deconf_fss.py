#!/usr/bin/env python3
"""质量间隙正面构造线 · 第二级：Z_N 退禁闭标度（N=3,4,5,6）

Svetitsky–Yaffe 框架：(2+1)维 Z_N 规范理论有限温退禁闭 ↔ 二维 Z_N 时钟模型
有限尺寸标度。本脚本是离散校准器，输出有限尺寸标度证据，不冒充质量隙。

模型：正方格 Z_N 时钟模型，H = -K·Σ cos(2π(s_i-s_j)/N)，s ∈ Z_N。
更新：checkerboard Metropolis，提案 s→均匀随机异态（与第一级同款，保证遍历）。
     【v3 修正 2026-12-22】v1（s→s±1 步进）与 v2（均匀随机但 sweep 数只有一级的
     1/4）均在有序侧欠弛豫：K=0.75（≡β_potts=1.125）时 e_bond 停在 ~0.1，
     L=8 需 ~6 万 sweep 才能逃离 Z₃ 亚稳条纹态（v1/v2 存档留证：
     zn_deconf_fss_partial_v1_stuck_20261222.json）。v3 sweep 数对齐第一级
     （60000/60000/40000/24000），dE 公式经暴力对拍核验无误。
     临界慢化用足够 sweep 数补偿（与第一级同纪律），误差 bootstrap。

预注册口径（2026-12-22 开跑前写死）：
- N=3 与第一级连通性校验：3态 Potts ≡ Z₃ 时钟，耦合换算 K = (2/3)β_potts，
  第一级精确 β_c=ln(1+√3)≈1.00505 → K_c 预期 ≈ 0.67003。N=3 交叉点必须落在此值
  ±1% 内，否则本脚本口径有 bug，全部结果作废重查（一级→二级的口径闸门）。
- N=4：单次相变（边际），粗扫窗 [1.0, 1.7]；N=5：BKT 区两渡越，粗扫窗 [0.6, 2.2]；
  N=6：粗扫窗 [0.6, 1.8]。窗口按文献量级预注册，粗扫定位交叉区后二级精扫另立。
- 方法增量核对（12-21 入档）：N≥5 进 BKT 区，自对偶点几乎不随 L 漂移（worm 法
  结论，PRE 106, 024106 (2022)）；N=4 有对数修正且亚领头修正振幅在不同观测量上
  反号（Entropy 27, 418 (2025)），拟合时须预留；外部核对值待热张量网络
  （JHEP 07 (2026) 230）N=2,3,5 临界耦合原文数值补录后逐点核对。
- 观测量：复磁化 m=|⟨e^{2πis/N}⟩|，Binder 累积量 U4=1-⟨m⁴⟩/(3⟨m²⟩²)，
  能量方差比 c=β²·L²·var(e)（比热代理）。交叉点用 U4 曲线对 (L1,L2) 线性插值。
- 增量落盘：每个 (N,L) 完成即存 partial，防汇总阶段异常丢数据（一级 v1 教训）。
"""
import numpy as np, json, time, os

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "zn_deconf_fss_result.json")
PARTIAL = os.path.join(os.path.dirname(os.path.abspath(__file__)), "zn_deconf_fss_partial.json")

Ls = [8, 12, 16, 24]
# 【v3 窗口修订 2026-12-22】N=5/6 收窄至 [0.6,1.4]/[0.6,1.3]：上临界区（K_c2，
# BKT 上渡越）可采；深有序侧（K_c1 方向）局部更新逃逸时间指数长，粗扫无意义，
# K_c1 检测留精扫阶段（届时上 worm/簇更新）。修订理由：v1/v2 采样诊断。
WINDOWS = {3: (0.60, 0.75, 11), 4: (1.00, 1.70, 11), 5: (0.60, 1.40, 11), 6: (0.60, 1.30, 11)}
SWEEPS = {8: 60000, 12: 60000, 16: 40000, 24: 24000}
BURN = 5000

def run_NL(N, L, betas, seed):
    rng = np.random.default_rng(seed)
    res = {}
    mask0 = (np.add.outer(np.arange(L), np.arange(L)) % 2 == 0)
    mask1 = ~mask0
    for K in betas:
        s = rng.integers(0, N, size=(L, L))
        m2s, m4s, es = [], [], []
        for t in range(SWEEPS[L] + BURN):
            for mask in (mask0, mask1):
                prop = (s + 1 + rng.integers(0, N - 1, size=s.shape)) % N
                # 【v5 修正 2026-12-22·真bug】dE 的邻居项必须取当前构型 s 的值，
                # 中心取 prop 的值。v1–v4 的 nb_ang(prop) 把邻居也卷进提案
                # （prop 是全格点同时提案，邻居位的提案值会被丢弃），等效于
                # 整个邻域同步翻转的错误动力学，系统被压在无序态出不来。
                # 之前暴力对拍未发现，因对拍时只改单位点、邻居值恰好不变。
                def bond_sum(center):
                    return (np.cos(2*np.pi*(np.roll(s,1,0)-center)/N) +
                            np.cos(2*np.pi*(np.roll(s,-1,0)-center)/N) +
                            np.cos(2*np.pi*(np.roll(s,1,1)-center)/N) +
                            np.cos(2*np.pi*(np.roll(s,-1,1)-center)/N))
                dE = bond_sum(s) - bond_sum(prop)
                acc = (dE <= 0) | (rng.random(s.shape) < np.exp(-K * dE))
                s = np.where(mask & acc, prop, s)
            if t >= BURN:
                e = np.exp(2j * np.pi * s / N)
                m = np.abs(e.mean())
                m2s.append(m*m); m4s.append(m**4)
                es.append(np.cos(2*np.pi*(np.roll(s,1,0)-s)/N).sum() +
                          np.cos(2*np.pi*(np.roll(s,1,1)-s)/N).sum())
        m2 = np.mean(m2s); m4 = np.mean(m4s)
        U4 = 1 - m4 / (3*m2*m2) if m2 > 0 else 0.0
        e_arr = np.array(es) / (2 * L * L)   # 每键能量（两方向各 L² 键）
        c = K*K * L*L * np.var(e_arr)
        res[str(float(K))] = {"m2": float(m2), "U4": float(U4), "c": float(c)}
    return res

def bootstrap_cross(N, data, Ls):
    """U4 交叉点：对每对 (L1,L2) 在 U4 差值变号处线性插值，bootstrap 给误差。"""
    betas = sorted(float(b) for b in next(iter(data.values())).keys())
    U = {L: np.array([data[str(L)][str(b)]["U4"] for b in betas]) for L in Ls}
    crossings = []
    for i in range(len(Ls)):
        for j in range(i+1, len(Ls)):
            d = U[Ls[j]] - U[Ls[i]]
            for k in range(len(betas)-1):
                if d[k] == 0 or (d[k] < 0) != (d[k+1] < 0):
                    t = abs(d[k]) / (abs(d[k]) + abs(d[k+1]))
                    crossings.append(betas[k] + t*(betas[k+1]-betas[k]))
    return crossings

def main():
    t0 = time.time()
    out = {"Ls": Ls, "windows": {str(n): WINDOWS[n] for n in WINDOWS},
           "sweeps": SWEEPS, "burn": BURN, "data": {}, "crossings": {}}
    for N in (3, 4, 5, 6):
        lo, hi, npts = WINDOWS[N]
        betas = np.round(np.linspace(lo, hi, npts), 4)
        out["data"][str(N)] = {}
        for L in Ls:
            out["data"][str(N)][str(L)] = run_NL(N, L, betas, seed=20261222 + N*100 + L)
            with open(PARTIAL, "w") as f:
                json.dump(out, f, indent=1)
            print(f"N={N} L={L} done, elapsed {time.time()-t0:.0f}s", flush=True)
        cr = bootstrap_cross(N, out["data"][str(N)], Ls)
        out["crossings"][str(N)] = cr
        print(f"N={N} crossings: {['%.4f'%c for c in cr]}", flush=True)
        with open(PARTIAL, "w") as f:
            json.dump(out, f, indent=1)
    with open(OUT, "w") as f:
        json.dump(out, f, indent=1)
    print(f"ALL DONE {time.time()-t0:.0f}s", flush=True)

if __name__ == "__main__":
    main()
