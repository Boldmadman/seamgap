#!/usr/bin/env python3
"""缝隙判据 Z3 参数空间扫描
判据来源：repo_seamless_radix_lean4/T0pi_general_b.lean (seam_iff_arith)
         与 T0pi_IIIa.lean (third_digit_unique)。
Seamless(b,d): forall i, (b-1)*(d[i+1]-d[i]) == M, M = d[b-1]-d[0]
Arith(b,d):    exists t, d[i+1]-d[i] == t  (t 由 d1-d0 决定)
NoGap(完备性):  (b-1)*g_i <= M  (I_i 右端 >= I_{i+1} 左端)
NoOverlap:     (b-1)*g_i >= M
缺陷 delta_i = (b-1)*g_i - M；恒等式 sum(delta_i) = 0（telescoping）。
"""
from z3 import (
    Solver, IntVector, Int, And, Or, Not, Implies, sat, unsat, unknown,
)
import json, time

PY = print

def digits_vars(b, lo, hi, prefix="d"):
    return list(IntVector(prefix, b)), lo, hi

def in_box(d, lo, hi):
    return And([x >= lo for x in d] + [x <= hi for x in d])

def gaps(b, d):
    return [d[i + 1] - d[i] for i in range(b - 1)]

def M_of(b, d):
    return d[b - 1] - d[0]

def seamless_exact(b, d):
    M = M_of(b, d)
    return And([(b - 1) * g == M for g in gaps(b, d)])

def no_gap(b, d):
    M = M_of(b, d)
    return And([(b - 1) * g <= M for g in gaps(b, d)])

def no_overlap(b, d):
    M = M_of(b, d)
    return And([(b - 1) * g >= M for g in gaps(b, d)])

def arith(b, d):
    t = d[1] - d[0]
    return And([g == t for g in gaps(b, d)])

def solve(pred):
    s = Solver()
    s.add(pred)
    return s.check()

results = {}

# ---------- Scan A: 定理核验 exact：Seamless <-> Arith ----------
results["A_theorem_check"] = {}
for b in range(2, 7):
    d, lo, hi = digits_vars(b, -3, 9)
    q1 = solve(And(in_box(d, lo, hi), seamless_exact(b, d), Not(arith(b, d))))
    q2 = solve(And(in_box(d, lo, hi), arith(b, d), Not(seamless_exact(b, d))))
    results["A_theorem_check"][f"b={b}"] = {
        "seamless_and_not_arith": str(q1),
        "arith_and_not_seamless": str(q2),
    }

# ---------- Scan B: 单边条件 ----------
results["B_one_sided"] = {}
for b in range(2, 7):
    d, lo, hi = digits_vars(b, -3, 9)
    q1 = solve(And(in_box(d, lo, hi), no_gap(b, d), Not(arith(b, d))))
    q2 = solve(And(in_box(d, lo, hi), no_overlap(b, d), Not(arith(b, d))))
    results["B_one_sided"][f"b={b}"] = {
        "nogap_and_not_arith": str(q1),
        "nooverlap_and_not_arith": str(q2),
    }

# ---------- Scan C: III-a 参数扫描 b=3, D={0,1,v} ----------
results["C_IIIa"] = {}
for v_val in range(-10, 21):
    d0, d1, d2 = Int("d0"), Int("d1"), Int("d2")
    s = Solver()
    s.add(d0 == 0, d1 == 1, d2 == v_val)
    s.add(seamless_exact(3, [d0, d1, d2]))
    exact_ok = s.check() == sat
    s2 = Solver()
    s2.add(d0 == 0, d1 == 1, d2 == v_val)
    s2.add(no_gap(3, [d0, d1, d2]))
    nogap_ok = s2.check() == sat
    s3 = Solver()
    s3.add(d0 == 0, d1 == 1, d2 == v_val)
    s3.add(no_overlap(3, [d0, d1, d2]))
    nooverlap_ok = s3.check() == sat
    results["C_IIIa"][f"v={v_val}"] = {
        "exact": exact_ok, "nogap": nogap_ok, "nooverlap": nooverlap_ok,
    }

# ---------- Scan D: 缺陷谱 ----------
def defect_spectrum(b, lo, hi, cap=30000):
    d, _, _ = digits_vars(b, lo, hi, "e")
    box = in_box(d, lo, hi)
    counts = {}
    total = 0
    sum_delta_nonzero = 0
    s = Solver()
    s.add(box)
    while total < cap:
        if s.check() != sat:
            break
        m = s.model()
        vals = [m.eval(x).as_long() for x in d]
        Mv = vals[b - 1] - vals[0]
        deltas = [(b - 1) * (vals[i + 1] - vals[i]) - Mv for i in range(b - 1)]
        if sum(deltas) != 0:
            sum_delta_nonzero += 1
        k = sum(1 for x in deltas if x == 0)
        counts[k] = counts.get(k, 0) + 1
        total += 1
        s.add(Or([d[j] != vals[j] for j in range(b)]))
    return {"total": total, "exact_seam_counts": counts,
            "sum_delta_violations": sum_delta_nonzero}

t0 = time.time()
results["D_spectrum_b3"] = defect_spectrum(3, -2, 8)
results["D_spectrum_b4"] = defect_spectrum(4, -2, 8)
results["D_spectrum_b5"] = defect_spectrum(5, -2, 6)
results["D_elapsed_s"] = round(time.time() - t0, 1)

with open(__file__.rsplit("/", 1)[0] + "/scan_results.json", "w") as f:
    json.dump(results, f, ensure_ascii=False, indent=1)

PY("=== Scan A: Seamless <-> Arith (box [-3,9]) ===")
for b, r in results["A_theorem_check"].items():
    PY(b, r)
PY("=== Scan B: 单边条件 ===")
for b, r in results["B_one_sided"].items():
    PY(b, r)
PY("=== Scan C: III-a (b=3, {0,1,v}) ===")
sat_v_exact = [v for v, r in results["C_IIIa"].items() if r["exact"]]
sat_v_nogap = [v for v, r in results["C_IIIa"].items() if r["nogap"]]
sat_v_nooverlap = [v for v, r in results["C_IIIa"].items() if r["nooverlap"]]
PY("exact 无缝的 v:", sat_v_exact)
PY("nogap 单边的 v:", sat_v_nogap)
PY("nooverlap 单边的 v:", sat_v_nooverlap)
PY("=== Scan D: 缺陷谱 ===")
for k in ("D_spectrum_b3", "D_spectrum_b4", "D_spectrum_b5"):
    PY(k, results[k])
