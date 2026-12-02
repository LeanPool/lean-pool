/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Analysis.Order.ConeNormBound
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Analysis.Real.BirkhoffOrderTransport

/-!
# Birkhoff contraction with an interior finite diameter bound

The projective distance is represented by the negative log of the two lower
ratios on comparable nonzero vectors. For a positive map, a finite
bound on the distances of images of interior pairs gives the coefficient
\(\tanh(\Delta/4)\). We relax the two input scales and take a real scalar
limit; the optimal scales of the varying residuals need not converge.

Wolf, *Quantum Channels & Operations*, Eqs. (8.62), (8.88)–(8.89);
Reeb, Kastoryano and Wolf, arXiv:1102.5170, Theorem 4.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace ProperCone

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- This formula represents Hilbert's projective distance when both lower
ratios are strictly positive. It is not an extended-valued distance. -/
noncomputable def finiteProjectiveDistance (C : ProperCone ℝ E) (x y : E) : ℝ :=
  -Real.log (C.lowerRatio x y * C.lowerRatio y x)

/-- A finite interior diameter bound requires both output ratios to be
positive, in addition to bounding the logarithmic distance. -/
def HasFiniteProjectiveDiameter (C : ProperCone ℝ E) (K : ProperCone ℝ F)
    (T : E →ₗ[ℝ] F) (Δ : ℝ) : Prop :=
  ∀ x ∈ interior (C : Set E), ∀ y ∈ interior (C : Set E),
    0 < K.lowerRatio (T x) (T y) ∧ 0 < K.lowerRatio (T y) (T x) ∧
      K.finiteProjectiveDistance (T x) (T y) ≤ Δ

/-- A nonzero positive map into a salient cone cannot send an interior
vector to zero. -/
theorem map_ne_zero_of_mem_interior {C : ProperCone ℝ E} {K : ProperCone ℝ F}
    (hs : (K : ConvexCone ℝ F).Salient) {T : E →ₗ[ℝ] F} (hT₀ : T ≠ 0)
    (hT : ∀ x ∈ C, T x ∈ K) {x : E} (hx : x ∈ interior (C : Set E)) : T x ≠ 0 := by
  intro hx₀
  apply hT₀
  ext v
  change T v = 0
  by_contra hv
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hlim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hplus : Tendsto (fun n ↦ x + e n • v) atTop (𝓝 x) := by
    simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (hlim.smul_const v)
  have hminus : Tendsto (fun n ↦ x - e n • v) atTop (𝓝 x) := by
    simpa only [zero_smul, sub_zero] using tendsto_const_nhds.sub (hlim.smul_const v)
  have he := (hplus.eventually (mem_interior_iff_mem_nhds.mp hx)).and
    (hminus.eventually (mem_interior_iff_mem_nhds.mp hx))
  obtain ⟨n, hp, hm⟩ := he.exists
  have hn : 0 < e n := by dsimp only [e]; positivity
  have hp' := hT _ hp
  have hm' := hT _ hm
  rw [map_add, map_smul, hx₀, zero_add] at hp'
  rw [map_sub, map_smul, hx₀, zero_sub] at hm'
  have hnv : e n • T v ≠ 0 := smul_ne_zero hn.ne' hv
  exact hs _ hp' hnv hm'

/-- Any positive order sandwich bounds the projective distance from above
by the logarithmic ratio of the two scales. -/
theorem finiteProjectiveDistance_le_of_sandwich {C : ProperCone ℝ E}
    (hs : (C : ConvexCone ℝ E).Salient) {x y : E} (hx : x ∈ C) (hy : y ∈ C)
    (hx₀ : x ≠ 0) (hy₀ : y ≠ 0) {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (hlo : x - l • y ∈ C) (hhi : u • y - x ∈ C) :
    C.finiteProjectiveDistance x y ≤ Real.log (u / l) := by
  have hu := hl.trans_le hlu
  have hlo' : l ≤ C.lowerRatio x y :=
    le_csSup (lowerRatio_bddAbove_of_salient hs hy hy₀) ⟨hl.le, hlo⟩
  have hr : y - u⁻¹ • x ∈ C := by
    simpa only [smul_sub, smul_smul, inv_mul_cancel₀ hu.ne', one_smul] using
      C.smul_mem hhi (inv_nonneg.mpr hu.le)
  have hhi' : u⁻¹ ≤ C.lowerRatio y x :=
    le_csSup (lowerRatio_bddAbove_of_salient hs hx hx₀) ⟨(inv_pos.mpr hu).le, hr⟩
  have hmul : l * u⁻¹ ≤ C.lowerRatio x y * C.lowerRatio y x :=
    mul_le_mul hlo' hhi' (inv_nonneg.mpr hu.le) (hl.le.trans hlo')
  calc
    C.finiteProjectiveDistance x y ≤ -Real.log (l * u⁻¹) :=
      neg_le_neg (Real.log_le_log (mul_pos hl (inv_pos.mpr hu)) hmul)
    _ = Real.log (u / l) := by
      rw [← div_eq_mul_inv, Real.log_div hl.ne' hu.ne', Real.log_div hu.ne' hl.ne']
      ring

private theorem lowerRatio_zero_zero (K : ProperCone ℝ F) :
    K.lowerRatio 0 0 = 0 := by
  apply Real.sSup_of_not_bddAbove
  apply not_bddAbove_iff.mpr
  intro r
  refine ⟨max r 0 + 1, ⟨by positivity, by simp⟩, ?_⟩
  linarith [le_max_left r 0]

/-- Birkhoff's finite-diameter contraction for arbitrary interior pairs.
This includes pairs on the same ray, since no division by input distance is
used. The parameter \(\Delta\) bounds only images of interior pairs. -/
theorem finiteProjectiveDistance_map_le_tanh_mul {C : ProperCone ℝ E} {K : ProperCone ℝ F}
    (hC : (C : ConvexCone ℝ E).Salient) (hK : (K : ConvexCone ℝ F).Salient)
    {T : E →ₗ[ℝ] F} (hT : ∀ x ∈ C, T x ∈ K)
    {Δ : ℝ} (hD : C.HasFiniteProjectiveDiameter K T Δ)
    {x y : E} (hx : x ∈ interior (C : Set E)) (hy : y ∈ interior (C : Set E)) :
    K.finiteProjectiveDistance (T x) (T y) ≤
      Real.tanh (Δ / 4) * C.finiteProjectiveDistance x y := by
  have hT₀ : T ≠ 0 := by
    intro h
    have hself := (hD x hx x hx).1
    rw [h, LinearMap.zero_apply, lowerRatio_zero_zero] at hself
    exact (lt_irrefl 0) hself
  have hxC : x ∈ C := interior_subset hx
  have hyC : y ∈ C := interior_subset hy
  have hTx₀ := map_ne_zero_of_mem_interior hK hT₀ hT hx
  have hTy₀ := map_ne_zero_of_mem_interior hK hT₀ hT hy
  have hx₀ : x ≠ 0 := fun h ↦ hTx₀ (by rw [h, map_zero])
  have hy₀ : y ≠ 0 := fun h ↦ hTy₀ (by rw [h, map_zero])
  let m := C.lowerRatio x y
  let r := C.lowerRatio y x
  let M := r⁻¹
  have hm : 0 < m := lowerRatio_pos_of_mem_interior hC hx hyC hy₀
  have hr : 0 < r := lowerRatio_pos_of_mem_interior hC hy hxC hx₀
  have hM : 0 < M := inv_pos.mpr hr
  have hmM : m ≤ M := by
    change m ≤ r⁻¹
    rw [← one_div]
    exact (le_div_iff₀ hr).2 (lowerRatio_mul_le_one_of_salient hC hxC hyC hx₀ hy₀)
  have hlo : x - m • y ∈ C := (lowerRatio_mem_of_salient hC hxC hyC hy₀).2
  have hhi : M • y - x ∈ C :=
    (inv_lowerRatio_isLeast_upperScale_of_salient hC hxC hyC hx₀ hr).1.2
  let e (n : ℕ) : ℝ := (m / 2) * (1 / ((n : ℝ) + 1))
  have he (n : ℕ) : 0 < e n := by dsimp only [e]; positivity
  have hem (n : ℕ) : e n < m := by
    have hm₂ : 0 < m / 2 := by positivity
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    calc
      e n ≤ m / 2 * 1 := mul_le_mul_of_nonneg_left (div_le_one (by positivity) |>.2 hn) hm₂.le
      _ < m := by linarith
  have hlim : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (m / 2)
  have hpos (n : ℕ) : 0 < m - e n := sub_pos.mpr (hem n)
  have hratio : Tendsto (fun n ↦ (M + e n) / (m - e n)) atTop (𝓝 (M / m)) := by
    have h₁ : Tendsto (fun n ↦ M + e n) atTop (𝓝 M) := by
      simpa only [add_zero] using tendsto_const_nhds.add hlim
    have h₂ : Tendsto (fun n ↦ m - e n) atTop (𝓝 m) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hlim
    exact h₁.div h₂ hm.ne'
  have hDxy : Real.log (M / m) = C.finiteProjectiveDistance x y := by
    rw [finiteProjectiveDistance]
    change Real.log (r⁻¹ / m) = -Real.log (m * r)
    rw [div_eq_mul_inv, ← mul_inv_rev, Real.log_inv]
  rw [← hDxy]
  apply ge_of_tendsto' ((hratio.log (div_ne_zero hM.ne' hm.ne')).const_mul (Real.tanh (Δ / 4)))
  intro n
  let ml := m - e n
  let Mu := M + e n
  let u := x - ml • y
  let v := Mu • y - x
  obtain ⟨hu, hv⟩ := C.birkhoff_relaxed_residuals_mem_interior hy (he n) hlo hhi
  have hTuC : T u ∈ K := hT _ (interior_subset hu)
  have hTvC : T v ∈ K := hT _ (interior_subset hv)
  have hTu₀ := map_ne_zero_of_mem_interior hK hT₀ hT hu
  have hTv₀ := map_ne_zero_of_mem_interior hK hT₀ hT hv
  let a := K.lowerRatio (T u) (T v)
  let b := K.lowerRatio (T v) (T u)
  obtain ⟨ha, hb, hres⟩ := hD u hu v hv
  have hab : a ≤ b⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hb).2 (lowerRatio_mul_le_one_of_salient hK hTuC hTvC hTu₀ hTv₀)
  have hα : T u - a • T v ∈ K :=
    (lowerRatio_mem_of_salient hK hTuC hTvC hTv₀).2
  have hβ : b⁻¹ • T v - T u ∈ K :=
    (inv_lowerRatio_isLeast_upperScale_of_salient hK hTuC hTvC hTu₀ hb).1.2
  have hLog : Real.log (b⁻¹ / a) ≤ Δ := by
    rw [div_eq_mul_inv, ← mul_inv_rev, Real.log_inv]
    exact hres
  have hmlMu : ml ≤ Mu := by dsimp only [ml, Mu]; linarith [he n]
  obtain ⟨L, U, hL, hLU, hlo', hhi', hlog⟩ :=
    K.exists_birkhoff_order_sandwich (x := T x) (y := T y) (m := ml) (M := Mu)
      (α := a) (β := b⁻¹) ha hab (hpos n) hmlMu hLog
      (by simpa only [u, v, map_sub, map_smul] using hα)
      (by simpa only [u, v, map_sub, map_smul] using hβ)
  exact (finiteProjectiveDistance_le_of_sandwich hK (hT _ hxC) (hT _ hyC)
    hTx₀ hTy₀ hL hLU hlo' hhi').trans hlog

end ProperCone
