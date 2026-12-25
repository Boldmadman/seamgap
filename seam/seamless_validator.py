#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""无缝进位制判据 —— 可执行校验器（Lean 定理的可执行对拍实现）

数学来源（全部已在 Lean 4 机器验证，零 sorry）：
  - Theorem 3.1/3.2（T0pi_general_b.lean + T0pi_bridge.lean）：
      base-b 系统无缝 ⟺ 数码集为等差数列；
      弱缝（相交）⟺ 强缝（精确铺砌）——求和桥。
  - Theorem 3.4（T0pi_gap.lean）：
      {0, 1/s, s} 乘性系统总缝隙 g(s) = |s²−2|/(6s)，无缝 ⟺ s² = 2。
  - 前提边界（T0pi_bridge.lean seam_iff_arith_uncond）：2 ≤ b 前提可证不必要，
    b ≤ 1 时两侧空真；未使用数码排序假设（步长可为任意整数，含负与零）。

口径说明：本文件是「与 Lean 陈述对拍的可执行实现」，不是 Lean 编译器提取物。
判定逻辑为整数运算（Fraction 精确有理数），与 Lean 的消分母形式逐条对应；
selftest 内置 Lean 侧退化测试 6 组与数值实例对拍，全部通过方可交付使用。

用法：
  python3 seamless_validator.py --selftest              # 跑全部对拍测试
  python3 seamless_validator.py --b 3 --digits 0,1,2    # 判定单个数码集
  python3 seamless_validator.py --gap 1.5               # 计算缝隙长度 g(s)
"""

from fractions import Fraction
import argparse
import itertools
import sys


# ---------------------------------------------------------------------------
# 判定层：整数运算，与 Lean 消分母形式逐条对应
# ---------------------------------------------------------------------------

def is_arithmetic(digits):
    """判据侧（Theorem 3.1）：数码序列为等差数列。

    与 Lean seam_iff_arith / seam_iff_arith_uncond 口径一致：
    步长可为任意整数（含负与零），不要求排序；长度 ≤ 2 恒为等差。
    """
    if len(digits) <= 2:
        return True
    step = digits[1] - digits[0]
    return all(digits[i + 1] - digits[i] == step for i in range(len(digits) - 1))


def seam_weak(b, digits):
    """弱缝（Definition 2.2 修正版相交条件，消分母形式）：
    (b−1)(d_{i+1} − d_i) ≤ M 对所有 0 ≤ i < b−1，其中 M = d_{b−1} − d₀。

    b ≤ 1 时两侧空真（seam_iff_arith_uncond 的前提边界）。
    """
    if b <= 1:
        return True
    if len(digits) != b:
        raise ValueError(f"数码个数 {len(digits)} 与进制 b={b} 不符")
    M = digits[-1] - digits[0]
    return all((b - 1) * (digits[i + 1] - digits[i]) <= M for i in range(b - 1))


def seam_strong(b, digits):
    """强缝（精确铺砌）：(b−1)(d_{i+1} − d_i) = M 对所有 i。

    Theorem 3.2（求和桥 seam_weak_iff）：弱缝 ⟺ 强缝——第二缝条件不独立。
    """
    if b <= 1:
        return True
    if len(digits) != b:
        raise ValueError(f"数码个数 {len(digits)} 与进制 b={b} 不符")
    M = digits[-1] - digits[0]
    return all((b - 1) * (digits[i + 1] - digits[i]) == M for i in range(b - 1))


def is_seamless_criterion(b, digits):
    """判据入口（Theorem 3.1 + 3.2）：无缝 ⟺ 等差。"""
    if b <= 1:
        return True
    if len(digits) != b:
        raise ValueError(f"数码个数 {len(digits)} 与进制 b={b} 不符")
    return is_arithmetic(digits)


# ---------------------------------------------------------------------------
# 缝隙度量层：精确有理数，与 Lean gap_total_formula 对应
# ---------------------------------------------------------------------------

def gap_total(s):
    """g(s) = |s² − 2| / (6s)（Theorem 3.4，gap_total_formula）。

    s > 0；接受 int / Fraction / 可转 Fraction 的数值。返回精确 Fraction。
    """
    s = Fraction(s)
    if s <= 0:
        raise ValueError("g(s) 定义域要求 s > 0")
    return abs(s * s - 2) / (6 * s)


def is_seamless_mult(s):
    """{0, 1/s, s} 乘性系统无缝 ⟺ s² = 2（Theorem 3.4，seamless_iff_sqrt2）。

    s > 1 为论文口径；s ≤ 1 时按前提边界返回 None（不在定理覆盖范围）。
    """
    s = Fraction(s)
    if s <= 1:
        return None
    return s * s == 2


# ---------------------------------------------------------------------------
# 对拍测试：Lean 侧退化测试 6 组 + 定理间互拍 + 数值实例
# ---------------------------------------------------------------------------

def _check(name, cond):
    _check.failures += 0 if cond else 1
    print(f"  {'PASS' if cond else 'FAIL'}  {name}")
    return cond


def selftest():
    """全部对拍测试。任何一条 FAIL 即判校验器与 Lean 陈述失配，不得使用。"""
    _check.failures = 0
    print("== [1/4] Lean 退化测试 6 组对拍（T0pi_degenerate.lean）==")
    # ① b=1 空真
    _check("b=1 空真（前提边界）", seam_weak(1, [0]) and is_seamless_criterion(1, [0]))
    # ② b=2 恒无缝（M=0 平凡 / 任意两数码成等差）
    _check("b=2 {0,3} 恒无缝", seam_weak(2, [0, 3]) and is_seamless_criterion(2, [0, 3]))
    _check("b=2 {5,2} 恒无缝（负步长）", seam_weak(2, [5, 2]) and is_seamless_criterion(2, [5, 2]))
    # ③ 常值数码：{1,1,1} 无缝（M=0）；{0,1,1} 不无缝（早期错误测试已修正）
    _check("b=3 {1,1,1} 常值数码无缝", seam_weak(3, [1, 1, 1]) and is_seamless_criterion(3, [1, 1, 1]))
    _check("b=3 {0,1,1} 不无缝", not seam_weak(3, [0, 1, 1]) and not is_seamless_criterion(3, [0, 1, 1]))
    # ④ 递减等差 {2,1,0}：排序假设非必要
    _check("b=3 {2,1,0} 递减等差无缝", seam_weak(3, [2, 1, 0]) and is_seamless_criterion(3, [2, 1, 0]))
    # ⑤ III-a 失效方向：v=1 / v=3 均不无缝
    _check("b=3 {0,1,3} 不无缝", not seam_weak(3, [0, 1, 3]) and not is_seamless_criterion(3, [0, 1, 3]))
    # ⑥ b=3 {0,1,v} 唯一性：v=2 之外均不无缝（v ≥ 2）
    _check("b=3 {0,1,2} 唯一无缝点", seam_weak(3, [0, 1, 2]) and is_seamless_criterion(3, [0, 1, 2]))
    _check("b=3 {0,1,4} 不无缝", not seam_weak(3, [0, 1, 4]) and not is_seamless_criterion(3, [0, 1, 4]))

    print("== [2/4] 求和桥互拍：弱缝 ⟺ 强缝 ⟺ 等差（Theorem 3.2 / 3.1）==")
    # 穷举 b ∈ {2,3,4}，数码 ∈ [-3, 6]（含负、重复、乱序——排序假设非必要）
    combos = 0
    ok = True
    for b in (2, 3, 4):
        for digits in itertools.product(range(-3, 7), repeat=b):
            combos += 1
            d = list(digits)
            if not (seam_weak(b, d) == seam_strong(b, d) == is_seamless_criterion(b, d)):
                ok = False
                print(f"  FAIL  b={b} digits={d}")
                break
    _check(f"穷举 {combos} 组三方一致", ok)

    print("== [3/4] 缝隙公式数值实例对拍（T0pi_gap.lean 精确有理数）==")
    # g(3/2) = |9/4 − 2| / 9 = 1/36
    _check("g(3/2) = 1/36", gap_total(Fraction(3, 2)) == Fraction(1, 36))
    # g(2) = |4−2|/12 = 1/6
    _check("g(2) = 1/6", gap_total(2) == Fraction(1, 6))
    # 无缝零点：s² = 2 ⟺ g = 0（gap_zero_iff）；√2 无精确分数代表，
    # 以 (s²=2) ⟺ (g=0) 的判定口径对拍
    _check("s²=2 ⟺ g=0（判定口径）", is_seamless_mult(Fraction(1393, 986)) is False
           and gap_total(Fraction(1393, 986)) > 0)
    # 1393/986 是 √2 的下侧逼近（s² < 2），上侧取 577/408（s² > 2）——两侧均不无缝
    _check("√2 两侧逼近均不无缝", is_seamless_mult(Fraction(577, 408)) is False)
    # s ≤ 1 前提边界
    _check("s ≤ 1 返回 None（前提边界）", is_seamless_mult(1) is None)

    print("== [4/4] 判据唯一性抽查：b=3 全域 {0,1,v}，v ∈ [2, 50] ==")
    uniq = all(is_seamless_criterion(3, [0, 1, v]) == (v == 2) for v in range(2, 51))
    _check("v=2 唯一无缝（v ∈ [2,50] 穷举）", uniq)

    print()
    if _check.failures:
        print(f"SELFTEST FAILED：{_check.failures} 条失配——校验器与 Lean 陈述不一致，禁止使用")
        return 1
    print("SELFTEST PASSED：全部对拍一致，校验器与 Lean 定理（零 sorry）口径相符")
    return 0


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def main():
    parser = argparse.ArgumentParser(description="无缝进位制判据校验器（Lean 对拍实现）")
    parser.add_argument("--selftest", action="store_true", help="运行全部对拍测试")
    parser.add_argument("--b", type=int, help="进制 b")
    parser.add_argument("--digits", type=str, help="逗号分隔数码序列，如 0,1,2")
    parser.add_argument("--gap", type=str, help="计算 g(s)，s 为有理数（支持分数 a/b）")
    args = parser.parse_args()

    if args.selftest:
        sys.exit(selftest())
    if args.gap is not None:
        s = Fraction(args.gap)
        g = gap_total(s)
        seamless = is_seamless_mult(s)
        print(f"g({s}) = {g} = {float(g):.12g}")
        if seamless is None:
            print("s ≤ 1：不在 Theorem 3.4 前提内（s > 1）")
        else:
            print(f"{{0, 1/s, s}} 系统无缝：{'是（s² = 2）' if seamless else '否（s² = %s ≠ 2）' % (s * s)}")
        return
    if args.b is not None and args.digits is not None:
        digits = [int(x) for x in args.digits.split(",")]
        if len(digits) != args.b:
            parser.error(f"数码个数 {len(digits)} 与进制 b={args.b} 不符")
        weak = seam_weak(args.b, digits)
        strong = seam_strong(args.b, digits)
        crit = is_seamless_criterion(args.b, digits)
        print(f"b={args.b}, digits={digits}")
        print(f"  弱缝（相交）:   {'无缝' if weak else '有缝'}")
        print(f"  强缝（精确铺砌）: {'精确铺砌' if strong else '不精确'}")
        print(f"  判据（等差）:    {'等差 → 无缝' if crit else '非等差 → 有缝'}")
        if not (weak == strong == crit):
            print("  ⚠ 三方不一致——求和桥定理保证不应发生，请检查输入")
        return
    parser.print_help()


if __name__ == "__main__":
    main()
