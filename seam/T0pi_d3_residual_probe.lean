/-!
# T0pi D3 残差身份探针（R2 第十八轮 Lean 化第四批·c1 证书化收官）

纯 core Lean 4.36，无 Mathlib，零 sorry。
数据来源：c1_certificate_decomposition.md 证书 D3 + c1_receipts_six.txt（CERT-D3，
N=27..35 全层 ✅）。生成器：exp_r2_maxgap/d3_gen_lean.py（数据确定性复算）。

D3 证书：c3 残差集 R = H3_N ∖ (两第二像 J1 = 2β²+β⁵·H3_{N−5}、J2 = 2β²+β⁴+β⁷·H3_{N−7}
的像)，逐元素可表为 r = β⁵h′+σ，像差集 σ ∈ {−(1+β), −(2+β)} = {(−1,−1,0), (−2,−1,0)}；
奇数层全部可表、偶数层恰 1 元例外；|R| = c3(N−5) + [N 偶]。

本探针 Lean 化内容：
  1. 像差集两常数的 ℤ[β] 精确见证（sig1_def / sig2_def）与 β⁻⁵ 逆元见证（cmul5_binv5）。
  2. **一般分类定理 d3_classify**：σ, σ′ ∈ 像差集时，β⁵h′+σ = β⁵h″+σ′ ⟹
     (h′=h″ ∧ σ=σ′) 或 h′−h″ = ±β⁻⁵ = ±(−2,0,1)——逐元素唯一性 up to 显式 β⁻⁵ 平移
     （β⁻⁵ ∈ ℤ[β]，故跨像差的第二表示必然存在，唯一性必须以平移对排除收口）。
     推论 d3_unique_same_sigma：同一像差下表示严格唯一（β⁵ 乘法单射，det=1）。
  3. 逐层见证 N=27..35：每层残差点列 (r, h′, σ) 的精确表示（repr，ℤ[β] 三元组级）、
     像值两两互异（img_nodup，逐元素唯一）、h′ 两两互异（h_nodup，单射）、
     全空间像值表 H3_{N−5}×σ 两两互异（full_nodup——h′ 列表 = H3_{N−5} 全集，
     生成器逐元素核实；该定理同时给出无 ±β⁻⁵ 平移对与每 r 至多一个表示）、
     可表点数 = c3(N−5)（count）。
  4. 偶层例外元素精确三元组（N=28/30/32/34，float 3896.40/8385.43/18027.42/38737.42
     的 ℤ[β] 身份）与强制预像 h* = β⁻⁵(exc−σ₁) 见证（exc_preimage，生成器核实
     h* ∉ H3_{N−5}，例外即预像落幸存集之外）。

口径注：h′ 列表 = H3_{N−5} 全集（生成器逐元素核实，9 层全过；|h′| = c3(N−5) 与
计数恒等式一致）。结构观察：偶层例外元素在 N+5 层作为 h′ 重现（N=28→33、N=30→35，
生成器核实）。公理面：全文件仅 propext / Quot.sound（decide 于 Eq 与 List.Nodup，
无 ==/∈/contains——后者在 Int 积类型上引入 Classical.choice，已规避）。
-/

/-! ### 一、cubic ℤ[β] 三元组算术（复用仓库既有约定） -/

abbrev CTriple := Int × Int × Int

def cadd (x y : CTriple) : CTriple :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)

def csub (x y : CTriple) : CTriple :=
  (x.1 - y.1, x.2.1 - y.2.1, x.2.2 - y.2.2)

def cmul (x y : CTriple) : CTriple :=
  (x.1 * y.1 + x.2.1 * y.2.2 + x.2.2 * y.2.1 + x.2.2 * y.2.2,
   x.1 * y.2.1 + x.2.1 * y.1 + x.2.2 * y.2.2,
   x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1
     + x.2.1 * y.2.2 + x.2.2 * y.2.1 + x.2.2 * y.2.2)

def cmulB (x : CTriple) : CTriple := (x.2.2, x.1, x.2.1 + x.2.2)

def C1e : CTriple := (1, 0, 0)

def cPOW : Nat → CTriple
  | 0 => C1e
  | n+1 => cmulB (cPOW n)

theorem pow1 : cPOW 1 = (0, 1, 0) := by decide
theorem pow2 : cPOW 2 = (0, 0, 1) := by decide
theorem pow5 : cPOW 5 = (1, 1, 2) := by decide
theorem pow7 : cPOW 7 = (3, 2, 4) := by decide

theorem tri_ext {x y : CTriple}
    (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) (h3 : x.2.2 = y.2.2) : x = y := by
  cases x with
  | mk a b => cases b with
    | mk b c => cases y with
      | mk d e => cases e with
        | mk e f =>
          have e1 : a = d := h1
          have e2 : b = e := h2
          have e3 : c = f := h3
          simp only [e1, e2, e3]

/-! ### 二、像差集常数（CERT-D3：σ ∈ {−(1+β), −(2+β)}） -/

/-- 像差 σ₁ = −(1+β) = (−1,−1,0)。 -/
theorem sig1_def : csub (0, 0, 0) (cadd C1e (cPOW 1)) = (-1, -1, 0) := by decide

/-- 像差 σ₂ = −(2+β) = (−2,−1,0)。 -/
theorem sig2_def : csub (0, 0, 0) (cadd (cadd C1e C1e) (cPOW 1)) = (-2, -1, 0) := by decide

/-- β⁻⁵ 元素 (−2,0,1)：β⁵·(−2,0,1) = 1（β⁵ 乘法逆元，跨像差平移的载体）。 -/
theorem cmul5_binv5 : cmul (cPOW 5) (-2, 0, 1) = C1e := by decide

/-! ### 三、一般定理：表示分类（唯一性 up to 显式 β⁻⁵ 平移） -/

/-- **D3 一般分类定理**：σ, σ′ ∈ {(−1,−1,0), (−2,−1,0)} 时，
    β⁵h′+σ = β⁵h″+σ′ ⟹ (h′=h″ ∧ σ=σ′) 或 h′−h″ = ±β⁻⁵。
    同像差：β⁵ 分量矩阵 det=1 强制 h′=h″；跨像差：σ−σ′ = ±1 = β⁵·(∓β⁻⁵)，
    分量线性系统给出显式平移。 -/
theorem d3_classify (h1 h2 : CTriple) (s1 s2 : CTriple)
    (hs1 : s1 = (-1, -1, 0) ∨ s1 = (-2, -1, 0))
    (hs2 : s2 = (-1, -1, 0) ∨ s2 = (-2, -1, 0))
    (h : cadd (cmul (cPOW 5) h1) s1 = cadd (cmul (cPOW 5) h2) s2) :
    (h1 = h2 ∧ s1 = s2) ∨
    (csub h1 h2 = (2, 0, -1) ∧ s1 = (-1, -1, 0) ∧ s2 = (-2, -1, 0)) ∨
    (csub h1 h2 = (-2, 0, 1) ∧ s1 = (-2, -1, 0) ∧ s2 = (-1, -1, 0)) := by
  cases hs1 with
  | inl e1 =>
    subst e1
    cases hs2 with
    | inl e2 =>
      subst e2
      have e1c : (cadd (cmul (cPOW 5) h1) (-1, -1, 0)).1
          = (cadd (cmul (cPOW 5) h2) (-1, -1, 0)).1 := congrArg (fun t => t.1) h
      have e2c : (cadd (cmul (cPOW 5) h1) (-1, -1, 0)).2.1
          = (cadd (cmul (cPOW 5) h2) (-1, -1, 0)).2.1 := congrArg (fun t => t.2.1) h
      have e3c : (cadd (cmul (cPOW 5) h1) (-1, -1, 0)).2.2
          = (cadd (cmul (cPOW 5) h2) (-1, -1, 0)).2.2 := congrArg (fun t => t.2.2) h
      simp only [cadd, cmul, pow5] at e1c e2c e3c
      exact Or.inl ⟨tri_ext (by omega) (by omega) (by omega), rfl⟩
    | inr e2 =>
      subst e2
      have e1c : (cadd (cmul (cPOW 5) h1) (-1, -1, 0)).1
          = (cadd (cmul (cPOW 5) h2) (-2, -1, 0)).1 := congrArg (fun t => t.1) h
      have e2c : (cadd (cmul (cPOW 5) h1) (-1, -1, 0)).2.1
          = (cadd (cmul (cPOW 5) h2) (-2, -1, 0)).2.1 := congrArg (fun t => t.2.1) h
      have e3c : (cadd (cmul (cPOW 5) h1) (-1, -1, 0)).2.2
          = (cadd (cmul (cPOW 5) h2) (-2, -1, 0)).2.2 := congrArg (fun t => t.2.2) h
      simp only [cadd, cmul, pow5] at e1c e2c e3c
      exact Or.inr (Or.inl ⟨tri_ext (by simp only [csub]; omega)
        (by simp only [csub]; omega) (by simp only [csub]; omega), rfl, rfl⟩)
  | inr e1 =>
    subst e1
    cases hs2 with
    | inl e2 =>
      subst e2
      have e1c : (cadd (cmul (cPOW 5) h1) (-2, -1, 0)).1
          = (cadd (cmul (cPOW 5) h2) (-1, -1, 0)).1 := congrArg (fun t => t.1) h
      have e2c : (cadd (cmul (cPOW 5) h1) (-2, -1, 0)).2.1
          = (cadd (cmul (cPOW 5) h2) (-1, -1, 0)).2.1 := congrArg (fun t => t.2.1) h
      have e3c : (cadd (cmul (cPOW 5) h1) (-2, -1, 0)).2.2
          = (cadd (cmul (cPOW 5) h2) (-1, -1, 0)).2.2 := congrArg (fun t => t.2.2) h
      simp only [cadd, cmul, pow5] at e1c e2c e3c
      exact Or.inr (Or.inr ⟨tri_ext (by simp only [csub]; omega)
        (by simp only [csub]; omega) (by simp only [csub]; omega), rfl, rfl⟩)
    | inr e2 =>
      subst e2
      have e1c : (cadd (cmul (cPOW 5) h1) (-2, -1, 0)).1
          = (cadd (cmul (cPOW 5) h2) (-2, -1, 0)).1 := congrArg (fun t => t.1) h
      have e2c : (cadd (cmul (cPOW 5) h1) (-2, -1, 0)).2.1
          = (cadd (cmul (cPOW 5) h2) (-2, -1, 0)).2.1 := congrArg (fun t => t.2.1) h
      have e3c : (cadd (cmul (cPOW 5) h1) (-2, -1, 0)).2.2
          = (cadd (cmul (cPOW 5) h2) (-2, -1, 0)).2.2 := congrArg (fun t => t.2.2) h
      simp only [cadd, cmul, pow5] at e1c e2c e3c
      exact Or.inl ⟨tri_ext (by omega) (by omega) (by omega), rfl⟩

/-- 推论：同一像差下表示严格唯一（β⁵ 乘法单射，分量矩阵 det=1）。 -/
theorem d3_unique_same_sigma (h1 h2 : CTriple) (s : CTriple)
    (hs : s = (-1, -1, 0) ∨ s = (-2, -1, 0))
    (h : cadd (cmul (cPOW 5) h1) s = cadd (cmul (cPOW 5) h2) s) : h1 = h2 := by
  rcases d3_classify h1 h2 s s hs hs h with ⟨e, _⟩ | ⟨_, e1, e2⟩ | ⟨_, e1, e2⟩
  . exact e
  . exact absurd e2 (by rw [e1]; decide)
  . exact absurd e2 (by rw [e1]; decide)

/-! ### 四、逐层见证 N=27（CERT-D3） -/

/-- N=27 层残差点列 (r, h′, σ)：5 点 = c3(22)，奇数层无例外。 -/
def d3_27_pts : List (CTriple × CTriple × CTriple) :=
  [((498, 340, 732), (73, 50, 109), (-2, -1, 0)), ((509, 347, 747), (75, 51, 111), (-1, -1, 0)), ((518, 353, 760), (76, 52, 113), (-1, -1, 0)), ((569, 388, 835), (84, 57, 124), (-1, -1, 0)), ((578, 394, 848), (85, 58, 126), (-1, -1, 0))]

/-- N=27：逐点表示 r = β⁵h′+σ 精确成立（ℤ[β] 三元组级，回执 float 的精确化）。 -/
theorem d3_27_repr :
    (d3_27_pts.all fun p => cadd (cmul (cPOW 5) p.2.1) p.2.2 = p.1) = true := by decide

/-- N=27：像值两两互异（逐元素唯一）。 -/
theorem d3_27_img_nodup :
    List.Nodup (d3_27_pts.map fun p => cadd (cmul (cPOW 5) p.2.1) p.2.2) := by decide

/-- N=27：h′ 两两互异（h′ 单射）。 -/
theorem d3_27_h_nodup : List.Nodup (d3_27_pts.map fun p => p.2.1) := by decide

/-- N=27：全空间像值表 H3_{N−5}×σ 两两互异（h′ 列表 = H3_{N−5} 全集，生成器逐元素核实）。
    由 d3_classify，此即严格唯一性：无 ±β⁻⁵ 平移对、每 r 至多一个 (h′,σ) 表示。 -/
def d3_27_imgfull : List CTriple :=
  (d3_27_pts.map fun p => p.2.1).flatMap
    (fun h => [cadd (cmul (cPOW 5) h) (-1, -1, 0),
               cadd (cmul (cPOW 5) h) (-2, -1, 0)])

theorem d3_27_full_nodup : List.Nodup d3_27_imgfull := by decide

/-- N=27：可表点数 = c3(22)（D2：|R| = c3(22) + [N 偶]）。 -/
theorem d3_27_count : d3_27_pts.length = 5 := by decide

/-! ### 四、逐层见证 N=28（CERT-D3） -/

/-- N=28 层残差点列 (r, h′, σ)：8 点 = c3(23)，偶数层恰 1 例外。 -/
def d3_28_pts : List (CTriple × CTriple × CTriple) :=
  [((627, 428, 921), (92, 63, 137), (-2, -1, 0)), ((638, 435, 936), (94, 64, 139), (-1, -1, 0)), ((646, 441, 949), (95, 65, 141), (-2, -1, 0)), ((698, 476, 1024), (103, 70, 152), (-1, -1, 0)), ((707, 482, 1037), (104, 71, 154), (-1, -1, 0)), ((758, 517, 1112), (112, 76, 165), (-1, -1, 0)), ((767, 523, 1125), (113, 77, 167), (-1, -1, 0)), ((775, 529, 1138), (114, 78, 169), (-2, -1, 0))]

/-- N=28：逐点表示 r = β⁵h′+σ 精确成立（ℤ[β] 三元组级，回执 float 的精确化）。 -/
theorem d3_28_repr :
    (d3_28_pts.all fun p => cadd (cmul (cPOW 5) p.2.1) p.2.2 = p.1) = true := by decide

/-- N=28：像值两两互异（逐元素唯一）。 -/
theorem d3_28_img_nodup :
    List.Nodup (d3_28_pts.map fun p => cadd (cmul (cPOW 5) p.2.1) p.2.2) := by decide

/-- N=28：h′ 两两互异（h′ 单射）。 -/
theorem d3_28_h_nodup : List.Nodup (d3_28_pts.map fun p => p.2.1) := by decide

/-- N=28：全空间像值表 H3_{N−5}×σ 两两互异（h′ 列表 = H3_{N−5} 全集，生成器逐元素核实）。
    由 d3_classify，此即严格唯一性：无 ±β⁻⁵ 平移对、每 r 至多一个 (h′,σ) 表示。 -/
def d3_28_imgfull : List CTriple :=
  (d3_28_pts.map fun p => p.2.1).flatMap
    (fun h => [cadd (cmul (cPOW 5) h) (-1, -1, 0),
               cadd (cmul (cPOW 5) h) (-2, -1, 0)])

theorem d3_28_full_nodup : List.Nodup d3_28_imgfull := by decide

/-- N=28：可表点数 = c3(23)（D2：|R| = c3(23) + [N 偶] = 9）。 -/
theorem d3_28_count : d3_28_pts.length = 8 := by decide

/-- N=28 偶层例外元素（float 3896.402685 的精确 ℤ[β] 三元组）。 -/
def d3_28_exc : CTriple := (756, 516, 1110)

/-- N=28：例外元素加入全空间像值表仍两两互异 ⟹ 例外不被 H3_{N−5}×σ 中任何对表出。 -/
theorem d3_28_exc_full_nodup : List.Nodup (d3_28_exc :: d3_28_imgfull) := by decide

/-- N=28：例外强制预像 h* = β⁻⁵(exc−σ₁)（生成器核实 h* ∉ H3_{N−5}，例外即预像落幸存集之外）。 -/
theorem d3_28_exc_preimage :
    cadd (cmul (cPOW 5) (113, 76, 164)) (-1, -1, 0) = d3_28_exc := by decide

/-! ### 四、逐层见证 N=29（CERT-D3） -/

/-- N=29 层残差点列 (r, h′, σ)：8 点 = c3(24)，奇数层无例外。 -/
def d3_29_pts : List (CTriple × CTriple × CTriple) :=
  [((1093, 746, 1604), (161, 110, 238), (-2, -1, 0)), ((1104, 753, 1619), (163, 111, 240), (-1, -1, 0)), ((1113, 759, 1632), (164, 112, 242), (-1, -1, 0)), ((1164, 794, 1707), (172, 117, 253), (-1, -1, 0)), ((1173, 800, 1720), (173, 118, 255), (-1, -1, 0)), ((1222, 834, 1793), (180, 123, 266), (-2, -1, 0)), ((1233, 841, 1808), (182, 124, 268), (-1, -1, 0)), ((1241, 847, 1821), (183, 125, 270), (-2, -1, 0))]

/-- N=29：逐点表示 r = β⁵h′+σ 精确成立（ℤ[β] 三元组级，回执 float 的精确化）。 -/
theorem d3_29_repr :
    (d3_29_pts.all fun p => cadd (cmul (cPOW 5) p.2.1) p.2.2 = p.1) = true := by decide

/-- N=29：像值两两互异（逐元素唯一）。 -/
theorem d3_29_img_nodup :
    List.Nodup (d3_29_pts.map fun p => cadd (cmul (cPOW 5) p.2.1) p.2.2) := by decide

/-- N=29：h′ 两两互异（h′ 单射）。 -/
theorem d3_29_h_nodup : List.Nodup (d3_29_pts.map fun p => p.2.1) := by decide

/-- N=29：全空间像值表 H3_{N−5}×σ 两两互异（h′ 列表 = H3_{N−5} 全集，生成器逐元素核实）。
    由 d3_classify，此即严格唯一性：无 ±β⁻⁵ 平移对、每 r 至多一个 (h′,σ) 表示。 -/
def d3_29_imgfull : List CTriple :=
  (d3_29_pts.map fun p => p.2.1).flatMap
    (fun h => [cadd (cmul (cPOW 5) h) (-1, -1, 0),
               cadd (cmul (cPOW 5) h) (-2, -1, 0)])

theorem d3_29_full_nodup : List.Nodup d3_29_imgfull := by decide

/-- N=29：可表点数 = c3(24)（D2：|R| = c3(24) + [N 偶]）。 -/
theorem d3_29_count : d3_29_pts.length = 8 := by decide

/-! ### 四、逐层见证 N=30（CERT-D3） -/

/-- N=30 层残差点列 (r, h′, σ)：9 点 = c3(25)，偶数层恰 1 例外。 -/
def d3_30_pts : List (CTriple × CTriple × CTriple) :=
  [((1370, 935, 2010), (202, 138, 298), (-2, -1, 0)), ((1499, 1023, 2199), (221, 151, 326), (-2, -1, 0)), ((1510, 1030, 2214), (223, 152, 328), (-1, -1, 0)), ((1518, 1036, 2227), (224, 153, 330), (-2, -1, 0)), ((1570, 1071, 2302), (232, 158, 341), (-1, -1, 0)), ((1579, 1077, 2315), (233, 159, 343), (-1, -1, 0)), ((1630, 1112, 2390), (241, 164, 354), (-1, -1, 0)), ((1639, 1118, 2403), (242, 165, 356), (-1, -1, 0)), ((1647, 1124, 2416), (243, 166, 358), (-2, -1, 0))]

/-- N=30：逐点表示 r = β⁵h′+σ 精确成立（ℤ[β] 三元组级，回执 float 的精确化）。 -/
theorem d3_30_repr :
    (d3_30_pts.all fun p => cadd (cmul (cPOW 5) p.2.1) p.2.2 = p.1) = true := by decide

/-- N=30：像值两两互异（逐元素唯一）。 -/
theorem d3_30_img_nodup :
    List.Nodup (d3_30_pts.map fun p => cadd (cmul (cPOW 5) p.2.1) p.2.2) := by decide

/-- N=30：h′ 两两互异（h′ 单射）。 -/
theorem d3_30_h_nodup : List.Nodup (d3_30_pts.map fun p => p.2.1) := by decide

/-- N=30：全空间像值表 H3_{N−5}×σ 两两互异（h′ 列表 = H3_{N−5} 全集，生成器逐元素核实）。
    由 d3_classify，此即严格唯一性：无 ±β⁻⁵ 平移对、每 r 至多一个 (h′,σ) 表示。 -/
def d3_30_imgfull : List CTriple :=
  (d3_30_pts.map fun p => p.2.1).flatMap
    (fun h => [cadd (cmul (cPOW 5) h) (-1, -1, 0),
               cadd (cmul (cPOW 5) h) (-2, -1, 0)])

theorem d3_30_full_nodup : List.Nodup d3_30_imgfull := by decide

/-- N=30：可表点数 = c3(25)（D2：|R| = c3(25) + [N 偶] = 10）。 -/
theorem d3_30_count : d3_30_pts.length = 9 := by decide

/-- N=30 偶层例外元素（float 8385.432536 的精确 ℤ[β] 三元组）。 -/
def d3_30_exc : CTriple := (1628, 1111, 2388)

/-- N=30：例外元素加入全空间像值表仍两两互异 ⟹ 例外不被 H3_{N−5}×σ 中任何对表出。 -/
theorem d3_30_exc_full_nodup : List.Nodup (d3_30_exc :: d3_30_imgfull) := by decide

/-- N=30：例外强制预像 h* = β⁻⁵(exc−σ₁)（生成器核实 h* ∉ H3_{N−5}，例外即预像落幸存集之外）。 -/
theorem d3_30_exc_preimage :
    cadd (cmul (cPOW 5) (242, 164, 353)) (-1, -1, 0) = d3_30_exc := by decide

/-! ### 四、逐层见证 N=31（CERT-D3） -/

/-- N=31 层残差点列 (r, h′, σ)：13 点 = c3(26)，奇数层无例外。 -/
def d3_31_pts : List (CTriple × CTriple × CTriple) :=
  [((1976, 1348, 2897), (292, 199, 429), (-1, -1, 0)), ((1985, 1354, 2910), (293, 200, 431), (-1, -1, 0)), ((2036, 1389, 2985), (301, 205, 442), (-1, -1, 0)), ((2045, 1395, 2998), (302, 206, 444), (-1, -1, 0)), ((2371, 1618, 3477), (350, 239, 515), (-2, -1, 0)), ((2382, 1625, 3492), (352, 240, 517), (-1, -1, 0)), ((2391, 1631, 3505), (353, 241, 519), (-1, -1, 0)), ((2442, 1666, 3580), (361, 246, 530), (-1, -1, 0)), ((2451, 1672, 3593), (362, 247, 532), (-1, -1, 0)), ((2500, 1706, 3666), (369, 252, 543), (-2, -1, 0)), ((2511, 1713, 3681), (371, 253, 545), (-1, -1, 0)), ((2519, 1719, 3694), (372, 254, 547), (-2, -1, 0)), ((2648, 1807, 3883), (391, 267, 575), (-2, -1, 0))]

/-- N=31：逐点表示 r = β⁵h′+σ 精确成立（ℤ[β] 三元组级，回执 float 的精确化）。 -/
theorem d3_31_repr :
    (d3_31_pts.all fun p => cadd (cmul (cPOW 5) p.2.1) p.2.2 = p.1) = true := by decide

/-- N=31：像值两两互异（逐元素唯一）。 -/
theorem d3_31_img_nodup :
    List.Nodup (d3_31_pts.map fun p => cadd (cmul (cPOW 5) p.2.1) p.2.2) := by decide

/-- N=31：h′ 两两互异（h′ 单射）。 -/
theorem d3_31_h_nodup : List.Nodup (d3_31_pts.map fun p => p.2.1) := by decide

/-- N=31：全空间像值表 H3_{N−5}×σ 两两互异（h′ 列表 = H3_{N−5} 全集，生成器逐元素核实）。
    由 d3_classify，此即严格唯一性：无 ±β⁻⁵ 平移对、每 r 至多一个 (h′,σ) 表示。 -/
def d3_31_imgfull : List CTriple :=
  (d3_31_pts.map fun p => p.2.1).flatMap
    (fun h => [cadd (cmul (cPOW 5) h) (-1, -1, 0),
               cadd (cmul (cPOW 5) h) (-2, -1, 0)])

theorem d3_31_full_nodup : List.Nodup d3_31_imgfull := by decide

/-- N=31：可表点数 = c3(26)（D2：|R| = c3(26) + [N 偶]）。 -/
theorem d3_31_count : d3_31_pts.length = 13 := by decide

/-! ### 四、逐层见证 N=32（CERT-D3） -/

/-- N=32 层残差点列 (r, h′, σ)：13 点 = c3(27)，偶数层恰 1 例外。 -/
def d3_32_pts : List (CTriple × CTriple × CTriple) :=
  [((3243, 2213, 4755), (479, 327, 704), (-2, -1, 0)), ((3372, 2301, 4944), (498, 340, 732), (-2, -1, 0)), ((3383, 2308, 4959), (500, 341, 734), (-1, -1, 0)), ((3391, 2314, 4972), (501, 342, 736), (-2, -1, 0)), ((3443, 2349, 5047), (509, 347, 747), (-1, -1, 0)), ((3452, 2355, 5060), (510, 348, 749), (-1, -1, 0)), ((3503, 2390, 5135), (518, 353, 760), (-1, -1, 0)), ((3512, 2396, 5148), (519, 354, 762), (-1, -1, 0)), ((3520, 2402, 5161), (520, 355, 764), (-2, -1, 0)), ((3849, 2626, 5642), (569, 388, 835), (-1, -1, 0)), ((3858, 2632, 5655), (570, 389, 837), (-1, -1, 0)), ((3909, 2667, 5730), (578, 394, 848), (-1, -1, 0)), ((3918, 2673, 5743), (579, 395, 850), (-1, -1, 0))]

/-- N=32：逐点表示 r = β⁵h′+σ 精确成立（ℤ[β] 三元组级，回执 float 的精确化）。 -/
theorem d3_32_repr :
    (d3_32_pts.all fun p => cadd (cmul (cPOW 5) p.2.1) p.2.2 = p.1) = true := by decide

/-- N=32：像值两两互异（逐元素唯一）。 -/
theorem d3_32_img_nodup :
    List.Nodup (d3_32_pts.map fun p => cadd (cmul (cPOW 5) p.2.1) p.2.2) := by decide

/-- N=32：h′ 两两互异（h′ 单射）。 -/
theorem d3_32_h_nodup : List.Nodup (d3_32_pts.map fun p => p.2.1) := by decide

/-- N=32：全空间像值表 H3_{N−5}×σ 两两互异（h′ 列表 = H3_{N−5} 全集，生成器逐元素核实）。
    由 d3_classify，此即严格唯一性：无 ±β⁻⁵ 平移对、每 r 至多一个 (h′,σ) 表示。 -/
def d3_32_imgfull : List CTriple :=
  (d3_32_pts.map fun p => p.2.1).flatMap
    (fun h => [cadd (cmul (cPOW 5) h) (-1, -1, 0),
               cadd (cmul (cPOW 5) h) (-2, -1, 0)])

theorem d3_32_full_nodup : List.Nodup d3_32_imgfull := by decide

/-- N=32：可表点数 = c3(27)（D2：|R| = c3(27) + [N 偶] = 14）。 -/
theorem d3_32_count : d3_32_pts.length = 13 := by decide

/-- N=32 偶层例外元素（float 18027.415423 的精确 ℤ[β] 三元组）。 -/
def d3_32_exc : CTriple := (3501, 2389, 5133)

/-- N=32：例外元素加入全空间像值表仍两两互异 ⟹ 例外不被 H3_{N−5}×σ 中任何对表出。 -/
theorem d3_32_exc_full_nodup : List.Nodup (d3_32_exc :: d3_32_imgfull) := by decide

/-- N=32：例外强制预像 h* = β⁻⁵(exc−σ₁)（生成器核实 h* ∉ H3_{N−5}，例外即预像落幸存集之外）。 -/
theorem d3_32_exc_preimage :
    cadd (cmul (cPOW 5) (519, 353, 759)) (-1, -1, 0) = d3_32_exc := by decide

/-! ### 四、逐层见证 N=33（CERT-D3） -/

/-- N=33 层残差点列 (r, h′, σ)：21 点 = c3(28)，奇数层无例外。 -/
def d3_33_pts : List (CTriple × CTriple × CTriple) :=
  [((4244, 2896, 6222), (627, 428, 921), (-2, -1, 0)), ((4255, 2903, 6237), (629, 429, 923), (-1, -1, 0)), ((4263, 2909, 6250), (630, 430, 925), (-2, -1, 0)), ((4315, 2944, 6325), (638, 435, 936), (-1, -1, 0)), ((4324, 2950, 6338), (639, 436, 938), (-1, -1, 0)), ((4373, 2984, 6411), (646, 441, 949), (-2, -1, 0)), ((4384, 2991, 6426), (648, 442, 951), (-1, -1, 0)), ((4392, 2997, 6439), (649, 443, 953), (-2, -1, 0)), ((4721, 3221, 6920), (698, 476, 1024), (-1, -1, 0)), ((4730, 3227, 6933), (699, 477, 1026), (-1, -1, 0)), ((4781, 3262, 7008), (707, 482, 1037), (-1, -1, 0)), ((4790, 3268, 7021), (708, 483, 1039), (-1, -1, 0)), ((5116, 3491, 7500), (756, 516, 1110), (-2, -1, 0)), ((5127, 3498, 7515), (758, 517, 1112), (-1, -1, 0)), ((5136, 3504, 7528), (759, 518, 1114), (-1, -1, 0)), ((5187, 3539, 7603), (767, 523, 1125), (-1, -1, 0)), ((5196, 3545, 7616), (768, 524, 1127), (-1, -1, 0)), ((5245, 3579, 7689), (775, 529, 1138), (-2, -1, 0)), ((5256, 3586, 7704), (777, 530, 1140), (-1, -1, 0)), ((5264, 3592, 7717), (778, 531, 1142), (-2, -1, 0)), ((5393, 3680, 7906), (797, 544, 1170), (-2, -1, 0))]

/-- N=33：逐点表示 r = β⁵h′+σ 精确成立（ℤ[β] 三元组级，回执 float 的精确化）。 -/
theorem d3_33_repr :
    (d3_33_pts.all fun p => cadd (cmul (cPOW 5) p.2.1) p.2.2 = p.1) = true := by decide

/-- N=33：像值两两互异（逐元素唯一）。 -/
theorem d3_33_img_nodup :
    List.Nodup (d3_33_pts.map fun p => cadd (cmul (cPOW 5) p.2.1) p.2.2) := by decide

/-- N=33：h′ 两两互异（h′ 单射）。 -/
theorem d3_33_h_nodup : List.Nodup (d3_33_pts.map fun p => p.2.1) := by decide

/-- N=33：全空间像值表 H3_{N−5}×σ 两两互异（h′ 列表 = H3_{N−5} 全集，生成器逐元素核实）。
    由 d3_classify，此即严格唯一性：无 ±β⁻⁵ 平移对、每 r 至多一个 (h′,σ) 表示。 -/
def d3_33_imgfull : List CTriple :=
  (d3_33_pts.map fun p => p.2.1).flatMap
    (fun h => [cadd (cmul (cPOW 5) h) (-1, -1, 0),
               cadd (cmul (cPOW 5) h) (-2, -1, 0)])

theorem d3_33_full_nodup : List.Nodup d3_33_imgfull := by decide

/-- N=33：可表点数 = c3(28)（D2：|R| = c3(28) + [N 偶]）。 -/
theorem d3_33_count : d3_33_pts.length = 21 := by decide

/-! ### 四、逐层见证 N=34（CERT-D3） -/

/-- N=34 层残差点列 (r, h′, σ)：21 点 = c3(29)，偶数层恰 1 例外。 -/
def d3_34_pts : List (CTriple × CTriple × CTriple) :=
  [((7266, 4958, 10651), (1074, 733, 1576), (-2, -1, 0)), ((7395, 5046, 10840), (1093, 746, 1604), (-2, -1, 0)), ((7406, 5053, 10855), (1095, 747, 1606), (-1, -1, 0)), ((7414, 5059, 10868), (1096, 748, 1608), (-2, -1, 0)), ((7466, 5094, 10943), (1104, 753, 1619), (-1, -1, 0)), ((7475, 5100, 10956), (1105, 754, 1621), (-1, -1, 0)), ((7526, 5135, 11031), (1113, 759, 1632), (-1, -1, 0)), ((7535, 5141, 11044), (1114, 760, 1634), (-1, -1, 0)), ((7543, 5147, 11057), (1115, 761, 1636), (-2, -1, 0)), ((7872, 5371, 11538), (1164, 794, 1707), (-1, -1, 0)), ((7881, 5377, 11551), (1165, 795, 1709), (-1, -1, 0)), ((7932, 5412, 11626), (1173, 800, 1720), (-1, -1, 0)), ((7941, 5418, 11639), (1174, 801, 1722), (-1, -1, 0)), ((8267, 5641, 12118), (1222, 834, 1793), (-2, -1, 0)), ((8278, 5648, 12133), (1224, 835, 1795), (-1, -1, 0)), ((8286, 5654, 12146), (1225, 836, 1797), (-2, -1, 0)), ((8338, 5689, 12221), (1233, 841, 1808), (-1, -1, 0)), ((8347, 5695, 12234), (1234, 842, 1810), (-1, -1, 0)), ((8396, 5729, 12307), (1241, 847, 1821), (-2, -1, 0)), ((8407, 5736, 12322), (1243, 848, 1823), (-1, -1, 0)), ((8415, 5742, 12335), (1244, 849, 1825), (-2, -1, 0))]

/-- N=34：逐点表示 r = β⁵h′+σ 精确成立（ℤ[β] 三元组级，回执 float 的精确化）。 -/
theorem d3_34_repr :
    (d3_34_pts.all fun p => cadd (cmul (cPOW 5) p.2.1) p.2.2 = p.1) = true := by decide

/-- N=34：像值两两互异（逐元素唯一）。 -/
theorem d3_34_img_nodup :
    List.Nodup (d3_34_pts.map fun p => cadd (cmul (cPOW 5) p.2.1) p.2.2) := by decide

/-- N=34：h′ 两两互异（h′ 单射）。 -/
theorem d3_34_h_nodup : List.Nodup (d3_34_pts.map fun p => p.2.1) := by decide

/-- N=34：全空间像值表 H3_{N−5}×σ 两两互异（h′ 列表 = H3_{N−5} 全集，生成器逐元素核实）。
    由 d3_classify，此即严格唯一性：无 ±β⁻⁵ 平移对、每 r 至多一个 (h′,σ) 表示。 -/
def d3_34_imgfull : List CTriple :=
  (d3_34_pts.map fun p => p.2.1).flatMap
    (fun h => [cadd (cmul (cPOW 5) h) (-1, -1, 0),
               cadd (cmul (cPOW 5) h) (-2, -1, 0)])

theorem d3_34_full_nodup : List.Nodup d3_34_imgfull := by decide

/-- N=34：可表点数 = c3(29)（D2：|R| = c3(29) + [N 偶] = 22）。 -/
theorem d3_34_count : d3_34_pts.length = 21 := by decide

/-- N=34 偶层例外元素（float 38737.421169 的精确 ℤ[β] 三元组）。 -/
def d3_34_exc : CTriple := (7524, 5134, 11029)

/-- N=34：例外元素加入全空间像值表仍两两互异 ⟹ 例外不被 H3_{N−5}×σ 中任何对表出。 -/
theorem d3_34_exc_full_nodup : List.Nodup (d3_34_exc :: d3_34_imgfull) := by decide

/-- N=34：例外强制预像 h* = β⁻⁵(exc−σ₁)（生成器核实 h* ∉ H3_{N−5}，例外即预像落幸存集之外）。 -/
theorem d3_34_exc_preimage :
    cadd (cmul (cPOW 5) (1114, 759, 1631)) (-1, -1, 0) = d3_34_exc := by decide

/-! ### 四、逐层见证 N=35（CERT-D3） -/

/-- N=35 层残差点列 (r, h′, σ)：26 点 = c3(30)，奇数层无例外。 -/
def d3_35_pts : List (CTriple × CTriple × CTriple) :=
  [((9139, 6236, 13396), (1351, 922, 1982), (-2, -1, 0)), ((9268, 6324, 13585), (1370, 935, 2010), (-2, -1, 0)), ((9279, 6331, 13600), (1372, 936, 2012), (-1, -1, 0)), ((9287, 6337, 13613), (1373, 937, 2014), (-2, -1, 0)), ((9416, 6425, 13802), (1392, 950, 2042), (-2, -1, 0)), ((10140, 6919, 14863), (1499, 1023, 2199), (-2, -1, 0)), ((10151, 6926, 14878), (1501, 1024, 2201), (-1, -1, 0)), ((10159, 6932, 14891), (1502, 1025, 2203), (-2, -1, 0)), ((10211, 6967, 14966), (1510, 1030, 2214), (-1, -1, 0)), ((10220, 6973, 14979), (1511, 1031, 2216), (-1, -1, 0)), ((10269, 7007, 15052), (1518, 1036, 2227), (-2, -1, 0)), ((10280, 7014, 15067), (1520, 1037, 2229), (-1, -1, 0)), ((10288, 7020, 15080), (1521, 1038, 2231), (-2, -1, 0)), ((10617, 7244, 15561), (1570, 1071, 2302), (-1, -1, 0)), ((10626, 7250, 15574), (1571, 1072, 2304), (-1, -1, 0)), ((10677, 7285, 15649), (1579, 1077, 2315), (-1, -1, 0)), ((10686, 7291, 15662), (1580, 1078, 2317), (-1, -1, 0)), ((11012, 7514, 16141), (1628, 1111, 2388), (-2, -1, 0)), ((11023, 7521, 16156), (1630, 1112, 2390), (-1, -1, 0)), ((11032, 7527, 16169), (1631, 1113, 2392), (-1, -1, 0)), ((11083, 7562, 16244), (1639, 1118, 2403), (-1, -1, 0)), ((11092, 7568, 16257), (1640, 1119, 2405), (-1, -1, 0)), ((11141, 7602, 16330), (1647, 1124, 2416), (-2, -1, 0)), ((11152, 7609, 16345), (1649, 1125, 2418), (-1, -1, 0)), ((11160, 7615, 16358), (1650, 1126, 2420), (-2, -1, 0)), ((11289, 7703, 16547), (1669, 1139, 2448), (-2, -1, 0))]

/-- N=35：逐点表示 r = β⁵h′+σ 精确成立（ℤ[β] 三元组级，回执 float 的精确化）。 -/
theorem d3_35_repr :
    (d3_35_pts.all fun p => cadd (cmul (cPOW 5) p.2.1) p.2.2 = p.1) = true := by decide

/-- N=35：像值两两互异（逐元素唯一）。 -/
theorem d3_35_img_nodup :
    List.Nodup (d3_35_pts.map fun p => cadd (cmul (cPOW 5) p.2.1) p.2.2) := by decide

/-- N=35：h′ 两两互异（h′ 单射）。 -/
theorem d3_35_h_nodup : List.Nodup (d3_35_pts.map fun p => p.2.1) := by decide

/-- N=35：全空间像值表 H3_{N−5}×σ 两两互异（h′ 列表 = H3_{N−5} 全集，生成器逐元素核实）。
    由 d3_classify，此即严格唯一性：无 ±β⁻⁵ 平移对、每 r 至多一个 (h′,σ) 表示。 -/
def d3_35_imgfull : List CTriple :=
  (d3_35_pts.map fun p => p.2.1).flatMap
    (fun h => [cadd (cmul (cPOW 5) h) (-1, -1, 0),
               cadd (cmul (cPOW 5) h) (-2, -1, 0)])

theorem d3_35_full_nodup : List.Nodup d3_35_imgfull := by decide

/-- N=35：可表点数 = c3(30)（D2：|R| = c3(30) + [N 偶]）。 -/
theorem d3_35_count : d3_35_pts.length = 26 := by decide

/-! ### 五、公理审计 -/

#print axioms sig1_def
#print axioms sig2_def
#print axioms cmul5_binv5
#print axioms d3_classify
#print axioms d3_unique_same_sigma
#print axioms d3_27_repr
#print axioms d3_27_img_nodup
#print axioms d3_27_h_nodup
#print axioms d3_27_full_nodup
#print axioms d3_27_count
#print axioms d3_28_repr
#print axioms d3_28_img_nodup
#print axioms d3_28_h_nodup
#print axioms d3_28_full_nodup
#print axioms d3_28_count
#print axioms d3_28_exc_full_nodup
#print axioms d3_28_exc_preimage
#print axioms d3_29_repr
#print axioms d3_29_img_nodup
#print axioms d3_29_h_nodup
#print axioms d3_29_full_nodup
#print axioms d3_29_count
#print axioms d3_30_repr
#print axioms d3_30_img_nodup
#print axioms d3_30_h_nodup
#print axioms d3_30_full_nodup
#print axioms d3_30_count
#print axioms d3_30_exc_full_nodup
#print axioms d3_30_exc_preimage
#print axioms d3_31_repr
#print axioms d3_31_img_nodup
#print axioms d3_31_h_nodup
#print axioms d3_31_full_nodup
#print axioms d3_31_count
#print axioms d3_32_repr
#print axioms d3_32_img_nodup
#print axioms d3_32_h_nodup
#print axioms d3_32_full_nodup
#print axioms d3_32_count
#print axioms d3_32_exc_full_nodup
#print axioms d3_32_exc_preimage
#print axioms d3_33_repr
#print axioms d3_33_img_nodup
#print axioms d3_33_h_nodup
#print axioms d3_33_full_nodup
#print axioms d3_33_count
#print axioms d3_34_repr
#print axioms d3_34_img_nodup
#print axioms d3_34_h_nodup
#print axioms d3_34_full_nodup
#print axioms d3_34_count
#print axioms d3_34_exc_full_nodup
#print axioms d3_34_exc_preimage
#print axioms d3_35_repr
#print axioms d3_35_img_nodup
#print axioms d3_35_h_nodup
#print axioms d3_35_full_nodup
#print axioms d3_35_count
