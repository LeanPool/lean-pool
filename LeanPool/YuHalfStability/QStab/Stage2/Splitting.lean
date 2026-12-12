/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage2.Defs
public import LeanPool.YuHalfStability.QStab.Analysis.DFun

/-!
# The asymmetric splitting `G` ((M) Section 9.1 and Lemma 9.2)

Properties of `ψ(x) = D(x) - 1` ((M) Sec. 9.1, l. 2162-2167), the correlation parameter conversions
`r = D(ρ)`, `s = √(1-ρ²) = r² - 1`, `δ = (1-ρ)/2`, `ρ = rhoOf r` ((M) (9.2), l. 2184-2196), and
(M) Lemma 9.2 (a)-(d) (l. 2230-2276):

* (a) `λ(h) ≥ L_G + U_G = 207/500 > 0` for `h ∈ [0, 1]`, and `G` is continuous on `[0, 1]`;
* (b) `G(p) ≥ 0` on `[0, 1]` and `G(0) = G(1) = 0`;
* (c) `G(p) + G(1 - p) = 2 ψ(2p - 1)` for `p ∈ [0, 1]`;
* (d) endpoint factorizations (9.5)-(9.7) for `y ∈ [0, 1]`:
  `G(y²) = y² N(y)`, `G(y²) = g₀ y² - y³ M(y)`, `G(1 - y²) = y R(y)`, with denominators `1 + c ≥ 1`
  and
  `1 + h λ(h) ≥ 1`.

Paper reference: `refs/M/qstability_below_one_v6.txt` lines 2152-2281.
-/

@[expose] public section

namespace QStab.Sec9

/-! ## Properties of `ψ = D - 1` ((M) Sec. 9.1, l. 2162-2167) -/

/-- `ψ(-x) = ψ(x)` ((M) l. 2164). -/
theorem psi_neg (x : ℝ) : psi (-x) = psi x := by
  simp only [psi, D_neg]

/-- `ψ(|x|) = ψ(x)` ((M) l. 2164). -/
theorem psi_abs (x : ℝ) : psi |x| = psi x := by
  simp only [psi, D_abs]

/-- `ψ(1) = 0` ((M) l. 2164). -/
theorem psi_one : psi 1 = 0 := by
  norm_num [psi, Spec.D]

/-- `ψ(-1) = 0` ((M) l. 2164). -/
theorem psi_neg_one : psi (-1) = 0 := by
  norm_num [psi, Spec.D]

/-- `ψ(x) ≥ 0` for `x ∈ [-1, 1]` ((M) l. 2164). -/
theorem psi_nonneg (x : ℝ) : 0 ≤ psi x := by
  unfold psi Spec.D
  have : (1 : ℝ) ≤ 1 + Real.sqrt (1 - x ^ 2) := by linarith [Real.sqrt_nonneg (1 - x ^ 2)]
  linarith [Real.one_le_sqrt.mpr this]

/-- `ψ(x) > 0` for `|x| < 1` ((M) l. 2164, 2434). -/
theorem psi_pos {x : ℝ} (hx : |x| < 1) : 0 < psi x := by
  unfold psi Spec.D
  have hx2 : x ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg x]
  have hs : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have : Real.sqrt 1 < Real.sqrt (1 + Real.sqrt (1 - x ^ 2)) :=
    Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  rw [Real.sqrt_one] at this
  linarith

/-- `ψ` is strictly concave on `[-1, 1]` because `D` is ((M) l. 2164). -/
theorem psi_strictConcaveOn : StrictConcaveOn ℝ (Set.Icc (-1) 1) psi := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have h := D_strictConcaveOn.2 hx hy hxy ha hb hab
  simp only [psi, smul_eq_mul] at h ⊢
  linarith

/-- `ψ` is concave on `[-1, 1]` ((M) l. 2164). -/
theorem psi_concaveOn : ConcaveOn ℝ (Set.Icc (-1) 1) psi :=
  psi_strictConcaveOn.concaveOn

/-- With `p = (1 + x)/2 ∈ [0, 1]`, `ψ(2p - 1) = √p + √(1 - p) - 1` ((M) l. 2165-2167). -/
theorem psi_two_mul_sub_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    psi (2 * p - 1) = Real.sqrt p + Real.sqrt (1 - p) - 1 := by
  unfold psi
  rw [D_eq_add_sqrt (abs_le.mpr ⟨by linarith, by linarith⟩)]
  have e1 : (1 + (2 * p - 1)) / 2 = p := by ring
  have e2 : (1 - (2 * p - 1)) / 2 = 1 - p := by ring
  rw [e1, e2]

/-! ## Correlation conversions ((M) (9.2), l. 2184-2196) -/

/-- `(D(ρ))² - 1 = √(1 - ρ²)` for `|ρ| ≤ 1` ((M) (9.2), l. 2188-2191). -/
theorem sq_D_sub_one (ρ : ℝ) : (Spec.D ρ) ^ 2 - 1 = Real.sqrt (1 - ρ ^ 2) := by
  unfold Spec.D
  have : 0 ≤ 1 + Real.sqrt (1 - ρ ^ 2) := by positivity
  rw [Real.sq_sqrt this]
  ring

/-- `4δ(1 - δ) = 1 - ρ²` for `δ = (1 - ρ)/2` ((M) (9.2), l. 2191). -/
theorem four_delta_mul_one_sub (ρ : ℝ) :
    4 * ((1 - ρ) / 2) * (1 - (1 - ρ) / 2) = 1 - ρ ^ 2 := by
  ring

/-- `D(rhoOf r) = r` for `1 ≤ r ≤ √2` ((M) (9.2), l. 2184-2194). -/
theorem D_rhoOf {r : ℝ} (hr0 : 1 ≤ r) (hr1 : r ≤ Real.sqrt 2) : Spec.D (rhoOf r) = r := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr2_le : r ^ 2 ≤ 2 := by
    have := pow_le_pow_left₀ (by linarith) hr1 2
    linarith
  have hr2_ge : 1 ≤ r ^ 2 := by nlinarith
  have hsub0 : 0 ≤ r ^ 2 - 1 := by linarith
  have hsub1 : (r ^ 2 - 1) ^ 2 ≤ 1 := by nlinarith
  unfold Spec.D rhoOf
  rw [Real.sq_sqrt (by linarith), show 1 - (1 - (r ^ 2 - 1) ^ 2) = (r ^ 2 - 1) ^ 2 by ring,
    Real.sqrt_sq hsub0, show 1 + (r ^ 2 - 1) = r ^ 2 by ring, Real.sqrt_sq (by linarith)]

/-- `rhoOf (D ρ) = ρ` for `0 ≤ ρ ≤ 1` ((M) (9.2), l. 2184-2194). -/
theorem rhoOf_D {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : rhoOf (Spec.D ρ) = ρ := by
  unfold rhoOf
  rw [sq_D_sub_one, Real.sq_sqrt (by nlinarith), show 1 - (1 - ρ ^ 2) = ρ ^ 2 by ring,
    Real.sqrt_sq hρ0]

/-- For `1 < r < √2`, `0 < rhoOf r < 1` ((M) l. 2194). -/
theorem rhoOf_mem_Ioo {r : ℝ} (hr0 : 1 < r) (hr1 : r < Real.sqrt 2) :
    0 < rhoOf r ∧ rhoOf r < 1 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr2_lt : r ^ 2 < 2 := by
    have := pow_lt_pow_left₀ hr1 (by linarith) (by decide : 2 ≠ 0)
    linarith
  have hr2_gt : 1 < r ^ 2 := by nlinarith
  have hsq_pos : 0 < (r ^ 2 - 1) ^ 2 := sq_pos_of_pos (by linarith)
  have hsq_lt : (r ^ 2 - 1) ^ 2 < 1 := by nlinarith
  unfold rhoOf
  refine ⟨Real.sqrt_pos.2 (by linarith), ?_⟩
  calc Real.sqrt (1 - (r ^ 2 - 1) ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by
    linarith)
    _ = 1 := Real.sqrt_one

/-! ## (M) Lemma 9.2 (a)-(d): properties of the splitting `G` (l. 2230-2276) -/

/-- `0 ≤ h(p)` for all `p` ((M) l. 2226). -/
theorem hfun_nonneg (p : ℝ) : 0 ≤ hfun p := by
  unfold hfun; positivity

/-- `h(p) ≤ 1` for `p ∈ [0, 1]` ((M) l. 2226, 2247). -/
theorem hfun_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : hfun p ≤ 1 := by
  have _ := And.intro hp0 hp1
  unfold hfun
  have hle : Real.sqrt (p * (1 - p)) ≤ 1 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith [sq_nonneg (2 * p - 1)]
  linarith

/-- `h(1 - p) = h(p)` ((M) l. 2251). -/
theorem hfun_symm (p : ℝ) : hfun (1 - p) = hfun p := by
  unfold hfun
  congr 2
  ring

/-- (M) Lemma 9.2(a) (l. 2230, 2247): `λ(h) ≥ L_G + U_G = 207/500 > 0` for `h ∈ [0, 1]`. -/
theorem lam_ge {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) : (LG : ℝ) + (UG : ℝ) ≤ lam h := by
  have _ := hh0
  unfold lam LG UG VG
  push_cast
  nlinarith [sq_nonneg h]

/-- (M) Lemma 9.2(a) (l. 2230): `λ(h) > 0` for `h ∈ [0, 1]`. -/
theorem lam_pos {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) : 0 < lam h := by
  have := lam_ge hh0 hh1
  unfold LG UG at this
  push_cast at this
  linarith

/-- Denominator bound `1 ≤ 1 + h(p) λ(h(p))` for `p ∈ [0, 1]` ((M) l. 2249, 2274). -/
theorem one_le_one_add_hfun_lam {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 ≤ 1 + hfun p * lam (hfun p) := by
  have hh0 := hfun_nonneg p
  have hh1 := hfun_le_one hp0 hp1
  have hlam := (lam_pos hh0 hh1).le
  nlinarith

/-- (M) Lemma 9.2(a) (l. 2230-2231): `G` is continuous on `[0, 1]`. -/
theorem continuousOn_G : ContinuousOn G (Set.Icc 0 1) := by
  have hpsi : Continuous (fun p : ℝ => psi (2 * p - 1)) := by
    unfold psi Spec.D; fun_prop
  have hh : Continuous hfun := by
    unfold hfun; fun_prop
  have hlam : Continuous (fun p : ℝ => lam (hfun p)) := by
    unfold lam; fun_prop
  have hnum : Continuous (fun p : ℝ => 2 * p + hfun p * lam (hfun p)) := by fun_prop
  have hden : Continuous (fun p : ℝ => 1 + hfun p * lam (hfun p)) := by fun_prop
  exact hpsi.continuousOn.mul (hnum.continuousOn.div hden.continuousOn
    fun p hp => by linarith [one_le_one_add_hfun_lam hp.1 hp.2])

/-- (M) Lemma 9.2(b) (l. 2232, 2249-2250): `G(p) ≥ 0` for `p ∈ [0, 1]`. -/
theorem G_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ G p := by
  unfold G
  have hpsi := psi_nonneg (2 * p - 1)
  have hh0 := hfun_nonneg p
  have hh1 := hfun_le_one hp0 hp1
  have hlam := (lam_pos hh0 hh1).le
  positivity

/-- (M) Lemma 9.2(b) (l. 2232): `G(0) = 0`. -/
theorem G_zero : G 0 = 0 := by
  unfold G hfun
  simp [psi_neg_one]

/-- (M) Lemma 9.2(b) (l. 2232): `G(1) = 0`. -/
theorem G_one : G 1 = 0 := by
  unfold G hfun
  norm_num [psi_one]

/-- (M) Lemma 9.2(c) (l. 2233, 2251-2253): `G(p) + G(1 - p) = 2 ψ(2p - 1)` for `p ∈ [0, 1]`. -/
theorem G_add_symm {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    G p + G (1 - p) = 2 * psi (2 * p - 1) := by
  have hden : 0 < 1 + hfun p * lam (hfun p) := by linarith [one_le_one_add_hfun_lam hp0 hp1]
  have hpsi : psi (2 * (1 - p) - 1) = psi (2 * p - 1) := by
    rw [show 2 * (1 - p) - 1 = -(2 * p - 1) by ring, psi_neg]
  unfold G
  rw [hfun_symm, hpsi]
  field_simp [hden.ne']
  ring

private lemma hfun_sq_eq_hy {y : ℝ} (hy0 : 0 ≤ y) : hfun (y ^ 2) = hy y := by
  unfold hfun hy cy
  rw [Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy0, mul_assoc]

private lemma psi_sq_eq {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    psi (2 * y ^ 2 - 1) = y * ay y := by
  have hy2 : y ^ 2 ≤ 1 := by nlinarith
  rw [psi_two_mul_sub_one (sq_nonneg y) hy2, Real.sqrt_sq hy0]
  unfold ay
  have hc0 : 0 ≤ cy y := Real.sqrt_nonneg _
  have hc2 : cy y ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by linarith)
  have h1c : 1 + cy y ≠ 0 := by positivity
  change y + cy y - 1 = y * (1 - y / (1 + cy y))
  field_simp [h1c]
  linear_combination hc2

/-- (M) Lemma 9.2(d) (9.5) (l. 2236-2237, 2254-2256): `G(y²) = y² N(y)` for `y ∈ [0, 1]`. -/
theorem G_sq_eq_N {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    G (y ^ 2) = y ^ 2 * Nfun y := by
  unfold G Nfun etay
  rw [psi_sq_eq hy0 hy1, hfun_sq_eq_hy hy0]
  unfold hy
  ring

/-- (M) Lemma 9.2(d) (l. 2256-2270): `2 L_G - N(y) = y M(y)` for `y ∈ [0, 1]`. -/
theorem two_LG_sub_N_eq_M {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    2 * (LG : ℝ) - Nfun y = y * Mfun y := by
  have hy2 : y ^ 2 ≤ 1 := by nlinarith
  have hc0 : 0 ≤ cy y := Real.sqrt_nonneg _
  have hc2 : cy y ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by linarith)
  have h1c : 1 + cy y ≠ 0 := by positivity
  have hden : 1 + hy y * lam (hy y) ≠ 0 := by
    rw [← hfun_sq_eq_hy hy0]
    linarith [one_le_one_add_hfun_lam (sq_nonneg y) hy2]
  have heta : (1 + hy y * lam (hy y)) * etay y = 1 :=
    mul_one_div_cancel hden
  have hcy : 1 - cy y = y ^ 2 / (1 + cy y) := by
    rw [eq_div_iff h1c]; linear_combination -hc2
  unfold Nfun Mfun ay lam hy
  unfold hy lam at heta
  linear_combination -(2 * (LG : ℝ)) * heta + (2 * (LG : ℝ) * etay y) * hcy

/-- (M) Lemma 9.2(d) (9.6) (l. 2238-2243, 2256-2270): `G(y²) = g₀ y² - y³ M(y)` for `y ∈ [0, 1]`. -/
theorem G_sq_eq_M {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    G (y ^ 2) = (g0 : ℝ) * y ^ 2 - y ^ 3 * Mfun y := by
  rw [G_sq_eq_N hy0 hy1]
  have h := two_LG_sub_N_eq_M hy0 hy1
  have hg : (g0 : ℝ) = 2 * (LG : ℝ) := by unfold g0 LG; push_cast; ring
  rw [hg]
  linear_combination -y ^ 2 * h

/-- (M) Lemma 9.2(d) (9.7) (l. 2244, 2271-2272): `G(1 - y²) = y R(y)` for `y ∈ [0, 1]`. -/
theorem G_one_sub_sq_eq_R {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    G (1 - y ^ 2) = y * Rfun y := by
  have hy2 : y ^ 2 ≤ 1 := by nlinarith
  have hc2 : cy y ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by linarith)
  have hpsi : psi (2 * (1 - y ^ 2) - 1) = y * ay y := by
    rw [show 2 * (1 - y ^ 2) - 1 = -(2 * y ^ 2 - 1) by ring, psi_neg, psi_sq_eq hy0 hy1]
  have hh : hfun (1 - y ^ 2) = hy y := by rw [hfun_symm, hfun_sq_eq_hy hy0]
  unfold G Rfun etay
  rw [hpsi, hh, ← hc2]
  unfold hy
  ring

/-- (M) Lemma 9.2(d) (l. 2245-2246, 2274-2275): denominators `1 + c(y) ≥ 1` and
`1 + h(y) λ(h(y)) ≥ 1` for `y ∈ [0, 1]`. -/
theorem denom_ge_one {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    1 ≤ 1 + cy y ∧ 1 ≤ 1 + hy y * lam (hy y) := by
  refine ⟨by unfold cy; linarith [Real.sqrt_nonneg (1 - y ^ 2)], ?_⟩
  rw [← hfun_sq_eq_hy hy0]
  exact one_le_one_add_hfun_lam (sq_nonneg y) (by nlinarith)

end QStab.Sec9
