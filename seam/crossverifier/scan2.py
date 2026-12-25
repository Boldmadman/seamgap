#!/usr/bin/env python3
"""缝隙判据 Z3 扫描第二轮：有理数数码 + 非相邻缝
E: 有理数(Q)数码下单边定理是否成立；Z vs Q 缺陷谱差异
F1: 缝条件子集的最小强制集（哪些缝精确子集逼出全部等差）
F2: 非相邻区间条件（跳过相邻缝）能否单独强制等差
"""
from z3 import (
    Solver, Int, Real, IntVector, And, Or, Not, sat, unsat,
)
import json, itertools

results = {}

def digits(b, sort, prefix="d"):
    if sort == "Q":
        return [Real(f"{prefix}{i}") for i in range(b)]
    return [Int(f"{prefix}{i}") for i in range(b)]

def in_box(ds, lo, hi):
    return And([x >= lo for x in ds] + [x <= hi for x in ds])

def M_of(b, d):
    return d[b - 1] - d[0]

def seam_exact(b, d, i):
    return (b - 1) * (d[i + 1] - d[i]) == M_of(b, d)

def no_gap(b, d):
    M = M_of(b, d)
    return And([(b - 1) * (d[i + 1] - d[i]) <= M for i in range(b - 1)])

def no_overlap(b, d):
    M = M_of(b, d)
    return And([(b - 1) * (d[i + 1] - d[i]) >= M for i in range(b - 1)])

def arith(b, d):
    t = d[1] - d[0]
    return And([d[i + 1] - d[i] == t for i in range(b - 1)])

def solve(p):
    s = Solver()
    s.add(p)
    return s.check()

# ---------- E1: 有理数数码下单边定理 ----------
results["E1_rational_one_sided"] = {}
for b in range(2, 7):
    d = digits(b, "Q")
    box = in_box(d, -3, 9)
    q1 = solve(And(box, no_gap(b, d), Not(arith(b, d))))
    q2 = solve(And(box, no_overlap(b, d), Not(arith(b, d))))
    q3 = solve(And(box, no_gap(b, d), Not(no_overlap(b, d)), Not(arith(b, d))))
    results["E1_rational_one_sided"][f"b={b}"] = {
        "Q_nogap_not_arith": str(q1),
        "Q_nooverlap_not_arith": str(q2),
        "Q_nogap_nooverlap_not_arith": str(q3),
    }

# ---------- E2: Z vs Q 缺陷谱：整数禁止、有理数允许的缺陷向量 ----------
# b=4, 目标缺陷 δ=(1,-1,0)（第 2 条缝精确，另两条各差 1）
results["E2_defect_Z_vs_Q"] = {}
for sort in ("Z", "Q"):
    d = digits(4, sort)
    M = M_of(4, d)
    delta = [3 * (d[i + 1] - d[i]) - M for i in range(3)]
    p = And(in_box(d, -3, 9),
            delta[0] == 1, delta[1] == -1, delta[2] == 0)
    s = Solver()
    s.add(p)
    r = s.check()
    model = None
    if r == sat:
        m = s.model()
        model = [str(m.eval(x)) for x in d]
    results["E2_defect_Z_vs_Q"][sort] = {"check": str(r), "model": model}

# 再来一个：b=5, δ=(1,-1,0,0)（后两条缝精确）
results["E2_defect_b5_Z_vs_Q"] = {}
for sort in ("Z", "Q"):
    d = digits(5, sort)
    M = M_of(5, d)
    delta = [4 * (d[i + 1] - d[i]) - M for i in range(4)]
    p = And(in_box(d, -3, 9),
            delta[0] == 1, delta[1] == -1, delta[2] == 0, delta[3] == 0)
    s = Solver()
    s.add(p)
    r = s.check()
    model = None
    if r == sat:
        m = s.model()
        model = [str(m.eval(x)) for x in d]
    results["E2_defect_b5_Z_vs_Q"][sort] = {"check": str(r), "model": model}

# ---------- F1: 缝条件子集的最小强制集 ----------
results["F1_subset_forcing"] = {}
for b in range(3, 7):
    seams = list(range(b - 1))
    d = digits(b, "Z")
    box = in_box(d, -3, 9)
    info = {"n_seams": b - 1, "forcing_subsets": [], "nonforcing_examples": {}}
    for r_size in range(0, len(seams) + 1):
        for S in itertools.combinations(seams, r_size):
            S = list(S)
            outside = [j for j in seams if j not in S]
            if not outside:
                continue  # 全集平凡
            # S 精确 + S 外某缝不精确 是否可能
            q = solve(And(box,
                          And([seam_exact(b, d, i) for i in S]),
                          Or([Not(seam_exact(b, d, j)) for j in outside])))
            if q == unsat:
                info["forcing_subsets"].append(S)
            else:
                s = Solver()
                s.add(box,
                      And([seam_exact(b, d, i) for i in S]),
                      Or([Not(seam_exact(b, d, j)) for j in outside]))
                s.check()
                m = s.model()
                info["nonforcing_examples"][str(S)] = [str(m.eval(x)) for x in d]
    results["F1_subset_forcing"][f"b={b}"] = info

# ---------- F2: 非相邻区间条件（跳过相邻缝） ----------
results["F2_nonadjacent"] = {}
for b in (4, 5):
    d = digits(b, "Z")
    box = in_box(d, -3, 9)
    M = M_of(b, d)
    # 非相邻对：j >= i+2
    pairs = [(i, j) for i in range(b) for j in range(i + 2, b)]
    # 非相邻不重叠：I_i 右端 <= I_j 左端
    noov = And([(b - 1) * (d[j] - d[i]) >= M for (i, j) in pairs])
    # 非相邻无缝：I_i 右端 >= I_j 左端
    nogs = And([(b - 1) * (d[j] - d[i]) <= M for (i, j) in pairs])
    r1 = solve(And(box, noov, Not(arith(b, d))))
    r2 = solve(And(box, nogs, Not(arith(b, d))))
    s = Solver()
    s.add(box, noov, Not(arith(b, d)))
    model = None
    if s.check() == sat:
        m = s.model()
        model = [str(m.eval(x)) for x in d]
    results["F2_nonadjacent"][f"b={b}"] = {
        "pairs": pairs,
        "nonadj_nooverlap_not_arith": str(r1),
        "nonadj_nogap_not_arith": str(r2),
        "nooverlap_model": model,
    }

with open(__file__.rsplit("/", 1)[0] + "/scan2_results.json", "w") as f:
    json.dump(results, f, ensure_ascii=False, indent=1)

print("=== E1 有理数单边定理 ===")
for k, v in results["E1_rational_one_sided"].items():
    print(k, v)
print("=== E2 Z vs Q 缺陷 ===")
for k, v in results["E2_defect_Z_vs_Q"].items():
    print("b4", k, v)
for k, v in results["E2_defect_b5_Z_vs_Q"].items():
    print("b5", k, v)
print("=== F1 缝子集强制 ===")
for b, info in results["F1_subset_forcing"].items():
    sizes = {}
    for S in info["forcing_subsets"]:
        sizes[len(S)] = sizes.get(len(S), 0) + 1
    total_nonforcing = len(info["nonforcing_examples"])
    print(b, "强制子集按大小分布:", sizes, "| 非强制子集数:", total_nonforcing)
print("=== F2 非相邻条件 ===")
for k, v in results["F2_nonadjacent"].items():
    print(k, v)
