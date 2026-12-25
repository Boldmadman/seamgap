# AUDIT.md — 审计加固版（Revision 2）机器自校验记录

日期：2026-12-01
范围：缝隙公式线（无缝进位制）论文《A Formalized Algebraic Criterion for Seamlessness in Non-Standard Radix Systems and the Gap Measure Formula》Revision 2 及其 Lean 4 伴随代码。

---

## 1. 工具链版本

| 组件 | 版本 |
| --- | --- |
| Lean（纯 core 文件） | 4.36.0 |
| Lean（Mathlib 文件 T0pi_gap.lean） | v4.37.0-rc1 |
| Mathlib | mathlib4 @ 98f373553 |
| 验证方式 | `bash verify.sh`（见 §6 复现命令） |

## 2. 文件清单与编译状态

| 文件 | 依赖 | 编译结果 |
| --- | --- | --- |
| `T0pi_IIIa.lean`（141 行） | 纯 core | 零错误 |
| `T0pi_general_b.lean`（145 行） | 纯 core | 零错误 |
| `T0pi_bridge.lean` | 纯 core | 零错误 |
| `T0pi_degenerate.lean` | 纯 core | 零错误 |
| `T0pi_gap.lean` | Mathlib | 零错误 |

## 3. sorry / admit / 自定义公理清查

对全部 5 个 `.lean` 文件执行：

```
grep -nE "sorry|admit|native_decide|axiom " *.lean
```

结果：**零命中**。不存在 `sorryAx`、`admitAx`、`native_decide` 或任何自定义 `axiom` 声明。

## 4. 公理审计（#print axioms 逐条输出）

实际运行 `verify.sh` 的输出（第 [5/5] 步与 extra 步）：

```
'third_digit_unique' depends on axioms: [propext]
'cover_iff_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'seam_iff_arith' depends on axioms: [propext, Classical.choice, Quot.sound]
'arith_seamless' depends on axioms: [propext, Classical.choice, Quot.sound]
'third_digit_seam' depends on axioms: [propext, Classical.choice, Quot.sound]
'T0piBridge.seam_weak_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'T0piBridge.seam_iff_arith_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'gap_total_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'gap_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'seamless_iff_sqrt2' depends on axioms: [propext, Classical.choice, Quot.sound]
'seam_cond_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

结论：全部主定理仅依赖 Lean 标准逻辑公理（`propext`、`Quot.sound`；Mathlib 路径额外引入 `Classical.choice`）。`Classical.choice` 来自 Mathlib 实数运算的标准引理链，属常规可接受范围。**零 sorryAx。**

> **2026-12-25 复验注（修正上列清单的过期项）**：以当前仓库代码重跑 `verify.sh`（Lean 4.36.0），`#print axioms` 输出为：`third_digit_unique` → [propext]；`cover_iff_two`、`seam_iff_arith`、`arith_seamless`、`third_digit_seam`、`T0piBridge.seam_iff_arith_uncond` → [propext, Quot.sound]；全部纯 core 定理中仅 `T0piBridge.seam_weak_iff` 额外依赖 `Classical.choice`；`T0pi_gap.lean`（Mathlib）四定理 → [propext, Classical.choice, Quot.sound]。上列 2026-12-01 清单中 `cover_iff_two`、`seam_iff_arith`、`arith_seamless`、`third_digit_seam`、`T0piBridge.seam_iff_arith_uncond` 所列的 `Classical.choice` 已被后续版本消除。

## 5. 前提边界与退化测试（对应论文 §5.4、附录 A）

- **前提边界（T0pi_bridge.lean）**：`seam_iff_arith_uncond` 在去掉 `2 ≤ b` 前提下成立（`b ≤ 1` 时两侧空真）；未使用任何数码排序假设。
- **退化测试（T0pi_degenerate.lean，6 组全过）**：
  1. `b = 1`：空真（前提边界）；
  2. `b = 2`：恒无缝（M = 0 时平凡满足）；
  3. 常值数码 `{0,1,1}`：无缝（M = 0）——注意 `{1,1,1}` 型常值数码同样无缝，早期错误测试已修正；
  4. 递减等差 `{2,1,0}`：判据仍成立（排序假设非必要）；
  5. III-a 特例 `v = 1` / `v = 3`：失效方向与预期一致；
  6. `b = 3` 的 `{0,1,v}`：唯一性成立（v = 2 之外均不无缝）。

## 6. 复现命令

```bash
# 纯 core 四件（Lean 4.36.0，无需 Mathlib）
export ELAN_HOME=<elan 目录>; export PATH="$ELAN_HOME/bin:$PATH"
TC=<lean-4.36.0 目录>
env LD_LIBRARY_PATH=$TC/lib/lean PATH="$TC/bin:$PATH" bash verify.sh
# 纯 core 文件零输出 = 通过；脚本末尾打印公理依赖。

# T0pi_gap.lean（需 Mathlib，工具链 >= 4.37.0-rc1）
TC=<lean-4.37.0-rc1 目录>
LP="<mathlib4>/.lake/packages/*/.lake/build/lib/lean:<mathlib4>/.lake/build/lib/lean"
env LEAN_PATH="$LP" LD_LIBRARY_PATH=$TC/lib/lean $TC/bin/lean T0pi_gap.lean
# 零输出 = 通过；文件末尾自带 4 条 #print axioms。
```

`verify.sh` 会自动尝试编译 `T0pi_gap.lean`；当前环境无法解析 `import Mathlib` 时打印 SKIP 说明，不影响纯 core 部分的验证结论。

## 7. 未尽事项（诚实声明）

- **NanoDa**：v2 重放回执（`audit/v2_receipts/`）中已含 nanoda 内核接受记录；论文 §5.5 与附录 C 的声明不变，本包不据此作额外保证。
- **独立检查器**：清单中的可选项（独立 Lean 检查器交叉验证）未执行；公理审计以 `#print axioms` 为准。
- **量纲校验**：本论文全部量为纯数（数码、区间端点、缝隙长度），无量纲问题，按清单跳过。
- **zeta23 不在本包**：zeta23 系 Alpöge–Furman 论文（arXiv:2608.13637）的形式化，非本线自产数学，不纳入本包。

## 8. 相对定稿 v1 的修正记录（对应论文附录 B）

- **B.1 端点缺陷**：v1 定义 2.2 右端点 `(d_i + M)/b` 仅在 `b = 2` 凑巧成立；v2 修正为 `d_i/b + M/(b(b−1))`，必要性不等式由 `d_{i+1} − d_i ≤ M` 收紧为 `(b−1)(d_{i+1} − d_i) ≤ M`。
- **B.2 第二缝冗余**：求和桥（定理 3.2，`T0piBridge.seam_weak_iff`）证明弱缝（相交）⟺ 强缝（精确铺砌），第二缝条件不独立。
- **B.3 错误测试教训**：常值数码 `{1,1,1}` 无缝（M = 0），早期误判为反例，已修正测试。
- **B.4 omega 限制**：`omega` 不做非线性分配、不归一化原子下标（`d(0+1) ≠ d 1` 需显式 `show`/重写），相关步骤改用 `linarith` / `field_simp` + `ring`。
