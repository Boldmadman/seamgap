# 质量间隙线 · Z₃ 时钟模型的有限尺寸标度与退禁闭标度

本目录是**数值模拟记录**：预注册 → 模拟 → 分析 → 核对，全部按「先写死闸门、跑完按闸门判」的流程留下记录，含原始 partial 数据。不是形式化结果；唯一的 Lean 文件是最小有限群骨架（见 §5）。

## 1. 模型与量

- **Z₃ 时钟模型**（= q = 3 Potts）：$H = -K \sum_{\langle ij\rangle}\cos(\theta_i - \theta_j)$，$\theta_i \in \{0, 2\pi/3, 4\pi/3\}$。
- 精确临界点 $K_c = \tfrac{2}{3}\ln(1+\sqrt{3}) \approx 0.6700349$（$\beta_c = \ln(1+\sqrt{3}) \approx 1.0050525$）。
- 观测量：Binder 累积量 $U_4$ 的交叉点、$\xi/L$、复 $\beta$ 平面配分函数零点（Fisher 零点，文献常称 Lee–Yang 零点；本文一律称「复 $\beta$ 零点」）。
- 验收窗：$K \in [0.66333, 0.67674]$（精确值 ±1%）。

## 2. 结果一览

| 级 / 方法 | 日期 | 运行状态 | 判定 | 关键数字 |
|---|---|---|---|---|
| 第一级：q=3 Potts 有限尺寸标度（Binder $U_4$） | 2026-12-20 | 运行完成（v1 崩溃废弃，v2 全量完成） | **通过** | 交叉点与 $\beta_c = \ln(1+\sqrt{3})$ 偏差 ≤ 0.3% |
| 二级：Z_N 退禁闭标度粗扫（N = 3,4,5,6） | 2026-12-22 | 运行完成（中断后断点续跑补齐） | N=3 **闸门通过** | 中位交叉点 0.67114（+0.16%）；N=4 窗内无交叉，下延补扫得 0.874–0.897；N=5 0.988–1.056；N=6 1.02–1.16，$K_c$ 随 $N$ 单调上升 |
| 二级：Z_N 精扫（L = 32，外推 $\omega = 6/5$） | 2026-12-24 | 运行完成（中断后续跑，20/20 单元齐） | G1、G2 **均通过** | 主簇中位 0.67227；外推 $K_c = 0.67085$（+0.12%）；N=4/5/6 的 L=32 交叉点全在验收带内 |
| 复 $\beta$ 零点比值法首跑（n = 1,2,3） | 2026-12-25 | 运行完成；受阻不重试 | **闸门未过 + 受阻条款触发** | 主拟合 $K_c = 0.678706$（超上界约 0.4%）；bootstrap 成功率 5.0% → 记因跳过，不重试 |
| 零点比值法 z2 补测（n = 1,2，400k sweeps） | 2026-12-25 | 运行完成；已收口 | **闸门过，但受阻条款仍触发** | $K_c = 0.673204$（+0.47%）；$R_{21}$ 散布 ±0.8%（首跑 ±1.6%）；bootstrap 成功率 36.5% → 留待 |
| 格点 Polyakov 回路（N = 3） | 2026-12-25 | 运行完成 | **闸门过（弱阳性）** | $\xi/L$ 交叉点主簇中位 0.66961；绝对信号被 Z₃ 热缺陷指数压低，可信档只有 L = 8–16，L ≥ 24 落入噪声 |

**运行状态口径**：「运行完成」指预注册的扫描格点/尺寸全部跑完（部分经断点续跑补齐）；「受阻」指闸门或受阻条款触发、按预注册记因跳过不重试，**运行本身是跑完的，不是数据缺失**。本目录没有只跑一半就停止的运行。`data/partial/` 里是各次运行按单元落盘的原始输出，最终都已跑全（对照见 §2.1）；复现结论需按预注册重跑模拟，partial 文件不含分析结果。

### 2.1 `data/partial/` 文件对照

| 运行 | 数据文件 | 状态 |
|---|---|---|
| 第一级 Potts FSS | `potts3_fss_result_partial.json` | 完整（v2） |
| 二级 Z_N 粗扫 | `zn_deconf_fss_partial.json` | 完整（续跑补齐） |
| 二级 Z_N 粗扫（废弃中间态） | `zn_deconf_fss_partial_v1_stuck_20261222.json`、`zn_deconf_fss_partial_v2_underswept_20261222.json`、`zn_deconf_fss_partial_v4_buggede_20261222.json` | 不完整 / 废弃，仅留档 |
| 二级 Z_N 精扫 | `zn_deconf_fine_partial_A.json`（N=3,4）、`zn_deconf_fine_partial_B.json`（N=5,6） | 完整 |
| 复 $\beta$ 零点首跑 | `leyang_partial_A.json`（L=8,12,32）、`leyang_partial_B.json`（L=16,24） | 完整 |
| 零点比值法 z2 补测 | `leyang_z2_partial_A.json`（L=8,12）、`leyang_z2_partial_B.json`（L=16,24） | 完整 |
| Polyakov 回路 | `polyakov_partial.json`（L=8,12,16,24,32） | 完整 |

小结：临界点 $K_c$ 与标度指数 $y = 1/\nu \approx 1.17$–$1.18$ 已被三种互相独立的方法（Binder 交叉、$\xi/L$ 交叉、复 $\beta$ 零点比值）指向同一位置；其中零点比值法的高零点统计量（z2、z3）不稳定，bootstrap 成功率低，这是方法本身的统计瓶颈，记录中如实保留。

## 3. 文件

脚本（模拟 / 分析 / 校验）：

- `potts3_fss.py`、`potts3_fss_v1_buggy_20261220.py` — 第一级 Binder $U_4$ 扫描（v1 为崩溃留档版）。
- `zn_deconf_fss.py`、`zn_deconf_resume.py`、`zn_deconf_n4_windowext.py` — 二级 Z_N 粗扫、断点续跑、N=4 窗下延。
- `zn_deconf_fine.py`、`zn_deconf_fine_analyze.py` — 二级精扫（N=3,4,5,6，L=32）。
- `leyang_lib.py`、`leyang_zeros_run.py`、`leyang_analyze.py` — 复 $\beta$ 零点比值法（WHAM + 牛顿精化 + bootstrap）。
- `leyang_pilot.py`、`leyang_pilot2.py`、`leyang_tau.py`、`leyang_sw_test.py`、`leyang_grid_check.py`、`leyang_ising_check.py`、`leyang_exact_check.py`、`leyang_validate_smallL.py`、`leyang_validate_L6.py`、`leyang_diag_L4.py` — 方法校准与管线校验（结果不入结论）。
- `leyang_z2_run.py`、`leyang_z2_analyze.py` — z2 补测重跑。
- `polyakov_run.py`、`polyakov_analyze.py` — Polyakov 回路。

记录与结果：

- `*_prereg_*.md` — 预注册（跑前写死：格点、种子、sweep、分析口径、闸门与否决条款）。
- `*_reconciliation*.md` — 核对记录（逐条对闸门判定，含离群点与事故说明）。
- `*_result.json` — 分析后的结果。
- `data/partial/*.json` — **原始 partial 输出**（纯数值：直方图、窗口、种子、sweeps；无个人信息、无路径、无注释文本）。各文件对应的运行与完成状态见 §2.1；其中三个带 `_v1_stuck` / `_v2_underswept` / `_v4_buggede` 的是粗扫早期废弃中间态，不用于任何结论。
- `Z3Clock.lean` — Lean 4 骨架（见 §5）。
- `verify.sh` — 轻量自检：Python 语法 + JSON 可解析 + Lean 骨架编译。

## 4. 运行

依赖：Python 3 + NumPy + SciPy（模拟）；`z3-solver` 仅 `seam/` 侧用到。Lean 骨架需 Lean 4.36.0。

```bash
# 自检（不重跑模拟）
./verify.sh

# 示例：重跑零点比值法分析（读 data/partial 需要先复制到当前目录，或改脚本输入路径）
python3 leyang_analyze.py
```

模拟脚本运行时间：一级扫描数分钟；二级精扫约 20 分钟（4 进程 2 核）；零点比值法首跑约 17 分钟；Polyakov 约 16 分钟。种子与 sweep 数全部写在脚本与预注册里，可复现。

## 5. Lean 骨架

`Z3Clock.lean`（纯 core Lean 4.36.0，无外部依赖）：Z/3 加法群的结合律、交换律、单位元与负元，生成元 $g = 1$ 的阶恰为 3。5 条定理，公理面 `[propext, Quot.sound]`，零 `sorry`。

**边界声明**：它只是最小有限群骨架，**不承载**标度律陈述；有限尺寸标度的形式化尚未完成。

## 6. 已知限制

- 复 $\beta$ 零点比值法的高零点（z2、z3）不可稳定辨识，bootstrap 成功率 36.5%（z2 补测）与 5.0%（首跑），因此「闸门过」与「受阻」并存，不作正面结论。
- Polyakov 回路的信号被热缺陷指数压低，可信档仅 L = 8–16。
- N = 5/6 处于 BKT 型临界区，交叉带随 L 展宽，只作定性一致，不报单点 $K_c$。
- 二级精扫的自由 $\omega$ 拟合撞上网格上界（$\omega = 2.0$），只作诊断，不用于结论。

## 7. 许可

与全仓一致：MIT OR Apache-2.0。
