/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Analysis.Real.BirkhoffProjectiveDistance

/-!
# Geometry of Hilbert's extended projective distance

Composing order comparisons multiplies their admissible scales. Taking
logarithms turns this into the triangle inequality. Salience identifies
the zero-distance nonzero pairs precisely with points on the same
positive ray. The zero vector forms its own class at infinite distance
from all nonzero points.
-/

@[expose] public section

open scoped ENNReal

namespace ProperCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {C : ProperCone ℝ E} {x y z : E}

/-- Composing two optimal lower-scale comparisons yields an admissible
lower scale for the outer pair. -/
theorem lowerRatio_mul_le_lowerRatio_of_salient
    (hC : (C : ConvexCone ℝ E).Salient) (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hy₀ : y ≠ 0) (hz₀ : z ≠ 0) :
    C.lowerRatio x y * C.lowerRatio y z ≤ C.lowerRatio x z := by
  obtain ⟨ha, hxy⟩ := lowerRatio_mem_of_salient hC hx hy hy₀
  obtain ⟨hb, hyz⟩ := lowerRatio_mem_of_salient hC hy hz hz₀
  apply le_csSup (lowerRatio_bddAbove_of_salient hC hz hz₀)
  refine ⟨mul_nonneg ha hb, ?_⟩
  have heq : x - (C.lowerRatio x y * C.lowerRatio y z) • z =
      (x - C.lowerRatio x y • y) + C.lowerRatio x y • (y - C.lowerRatio y z • z) := by
    module
  rw [heq]
  exact C.add_mem hxy (C.smul_mem hyz ha)

/-- A mixed pair has infinite extended distance. -/
theorem projectiveEDist_zero_left (C : ProperCone ℝ E) (hy₀ : y ≠ 0) :
    C.projectiveEDist 0 y = ⊤ := by
  simp [projectiveEDist, hy₀]

/-- The extended projective distance is symmetric, including zero pairs. -/
theorem projectiveEDist_comm (C : ProperCone ℝ E) (x y : E) :
    C.projectiveEDist x y = C.projectiveEDist y x := by
  classical
  simp only [projectiveEDist, finiteProjectiveDistance]
  have h₀ : (x = 0 ∧ y = 0) ↔ (y = 0 ∧ x = 0) := and_comm
  have h : (x ≠ 0 ∧ y ≠ 0 ∧ 0 < C.lowerRatio x y ∧ 0 < C.lowerRatio y x) ↔
      (y ≠ 0 ∧ x ≠ 0 ∧ 0 < C.lowerRatio y x ∧ 0 < C.lowerRatio x y) := by tauto
  simp only [h₀, h, mul_comm (C.lowerRatio x y)]

/-- A mixed pair has infinite extended distance in either order. -/
theorem projectiveEDist_zero_right (C : ProperCone ℝ E) (hx₀ : x ≠ 0) :
    C.projectiveEDist x 0 = ⊤ := by
  rw [projectiveEDist_comm, projectiveEDist_zero_left C hx₀]

/-- For comparable nonzero cone vectors, the finite Hilbert distance is nonnegative. -/
theorem finiteProjectiveDistance_nonneg_of_salient
    (hC : (C : ConvexCone ℝ E).Salient) (hx : x ∈ C) (hy : y ∈ C)
    (hx₀ : x ≠ 0) (hy₀ : y ≠ 0) (hxy : 0 < C.lowerRatio x y) (hyx : 0 < C.lowerRatio y x) :
    0 ≤ C.finiteProjectiveDistance x y :=
  neg_nonneg.mpr (Real.log_nonpos (mul_pos hxy hyx).le
    (lowerRatio_mul_le_one_of_salient hC hx hy hx₀ hy₀))

/-- The extended distance satisfies the triangle inequality on the cone,
including pairs on incomparable rays and the zero vector. -/
theorem projectiveEDist_triangle
    (hC : (C : ConvexCone ℝ E).Salient) (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) :
    C.projectiveEDist x z ≤ C.projectiveEDist x y + C.projectiveEDist y z := by
  by_cases hxyTop : C.projectiveEDist x y = ⊤
  · simp [hxyTop]
  by_cases hyzTop : C.projectiveEDist y z = ⊤
  · simp [hyzTop]
  by_cases hy₀ : y = 0
  · subst y
    have hx₀ : x = 0 := by
      by_contra hx₀
      exact hxyTop (projectiveEDist_zero_right C hx₀)
    have hz₀ : z = 0 := by
      by_contra hz₀
      exact hyzTop (projectiveEDist_zero_left C hz₀)
    simp [hx₀, hz₀]
  have hx₀ : x ≠ 0 := fun h ↦ hxyTop (h ▸ projectiveEDist_zero_left C hy₀)
  have hz₀ : z ≠ 0 := fun h ↦ hyzTop (h ▸ projectiveEDist_zero_right C hy₀)
  obtain ⟨hxy, hyx⟩ := (projectiveEDist_ne_top_iff hx₀ hy₀).1 hxyTop
  obtain ⟨hyz, hzy⟩ := (projectiveEDist_ne_top_iff hy₀ hz₀).1 hyzTop
  have h₁ := lowerRatio_mul_le_lowerRatio_of_salient hC hx hy hz hy₀ hz₀
  have h₂ := lowerRatio_mul_le_lowerRatio_of_salient hC hz hy hx hy₀ hx₀
  have hxz := (mul_pos hxy hyz).trans_le h₁
  have hzx := (mul_pos hzy hyx).trans_le h₂
  rw [projectiveEDist_eq_ofReal hx₀ hz₀ hxz hzx,
    projectiveEDist_eq_ofReal hx₀ hy₀ hxy hyx, projectiveEDist_eq_ofReal hy₀ hz₀ hyz hzy,
    ← ENNReal.ofReal_add (finiteProjectiveDistance_nonneg_of_salient hC hx hy hx₀ hy₀ hxy hyx)
      (finiteProjectiveDistance_nonneg_of_salient hC hy hz hy₀ hz₀ hyz hzy)]
  apply ENNReal.ofReal_le_ofReal
  have hmul : (C.lowerRatio x y * C.lowerRatio y x) * (C.lowerRatio y z * C.lowerRatio z y) ≤
      C.lowerRatio x z * C.lowerRatio z x := by
    calc
      _ = (C.lowerRatio x y * C.lowerRatio y z) * (C.lowerRatio z y * C.lowerRatio y x) := by ring
      _ ≤ _ := mul_le_mul h₁ h₂ (mul_pos hzy hyx).le hxz.le
  have hlog := Real.log_le_log (mul_pos (mul_pos hxy hyx) (mul_pos hyz hzy)) hmul
  rw [Real.log_mul (mul_pos hxy hyx).ne' (mul_pos hyz hzy).ne'] at hlog
  unfold finiteProjectiveDistance
  linarith

/-- Among nonzero cone vectors, the extended distance vanishes precisely
when one vector is a positive multiple of the other. -/
theorem projectiveEDist_eq_zero_iff_exists_pos_smul
    (hC : (C : ConvexCone ℝ E).Salient) (hx : x ∈ C) (hy : y ∈ C)
    (hx₀ : x ≠ 0) (hy₀ : y ≠ 0) :
    C.projectiveEDist x y = 0 ↔ ∃ t : ℝ, 0 < t ∧ x = t • y := by
  constructor
  · intro h
    obtain ⟨hxy, hyx⟩ := (projectiveEDist_ne_top_iff hx₀ hy₀).1
      (by rw [h]; exact ENNReal.zero_ne_top)
    have hnn := finiteProjectiveDistance_nonneg_of_salient hC hx hy hx₀ hy₀ hxy hyx
    rw [projectiveEDist_eq_ofReal hx₀ hy₀ hxy hyx] at h
    have hd : C.finiteProjectiveDistance x y = 0 :=
      le_antisymm (ENNReal.ofReal_eq_zero.mp h) hnn
    have hp : C.lowerRatio x y * C.lowerRatio y x = 1 :=
      Real.eq_one_of_pos_of_log_eq_zero (mul_pos hxy hyx) (neg_eq_zero.mp hd)
    have hu := (lowerRatio_mem_of_salient hC hx hy hy₀).2
    have hv := (lowerRatio_mem_of_salient hC hy hx hx₀).2
    have hneg : -(x - C.lowerRatio x y • y) ∈ C := by
      convert C.smul_mem hv hxy.le using 1
      rw [smul_sub, smul_smul, hp, one_smul, neg_sub]
    refine ⟨_, hxy, sub_eq_zero.mp ?_⟩
    by_contra hn
    exact hC _ hu hn hneg
  · rintro ⟨t, ht, heq⟩
    have hzero : (0 : E) ∈ C := by
      simpa only [zero_smul] using C.smul_mem hy (le_refl (0 : ℝ))
    have h₁ : t ≤ C.lowerRatio x y := le_csSup (lowerRatio_bddAbove_of_salient hC hy hy₀)
      ⟨ht.le, by simpa only [heq, sub_self] using hzero⟩
    have h₂ : t⁻¹ ≤ C.lowerRatio y x := le_csSup (lowerRatio_bddAbove_of_salient hC hx hx₀)
      ⟨(inv_pos.mpr ht).le, by
        simpa only [heq, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, sub_self] using hzero⟩
    have hxy := ht.trans_le h₁
    have hyx := (inv_pos.mpr ht).trans_le h₂
    have hle := mul_le_mul h₁ h₂ (inv_pos.mpr ht).le hxy.le
    rw [mul_inv_cancel₀ ht.ne'] at hle
    have hp := le_antisymm (lowerRatio_mul_le_one_of_salient hC hx hy hx₀ hy₀) hle
    simp [projectiveEDist_eq_ofReal hx₀ hy₀ hxy hyx, finiteProjectiveDistance, hp]

/-- The extended distance from any cone vector to itself is zero. -/
theorem projectiveEDist_self (hC : (C : ConvexCone ℝ E).Salient) (hx : x ∈ C) :
    C.projectiveEDist x x = 0 := by
  by_cases hx₀ : x = 0
  · simp [hx₀]
  exact (projectiveEDist_eq_zero_iff_exists_pos_smul hC hx hx hx₀ hx₀).2
    ⟨1, zero_lt_one, by simp⟩

/-- Independently rescaling either nonzero argument by a positive scalar
does not change the projective distance. -/
theorem projectiveEDist_pos_smul_pos_smul
    (hC : (C : ConvexCone ℝ E).Salient) (hx : x ∈ C) (hy : y ∈ C)
    (hx₀ : x ≠ 0) (hy₀ : y ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    C.projectiveEDist (a • x) (b • y) = C.projectiveEDist x y := by
  have hax := C.smul_mem hx ha.le
  have hby := C.smul_mem hy hb.le
  have h₁ : C.projectiveEDist (a • x) x = 0 :=
    (projectiveEDist_eq_zero_iff_exists_pos_smul hC hax hx (smul_ne_zero ha.ne' hx₀) hx₀).2
      ⟨a, ha, rfl⟩
  have h₂ : C.projectiveEDist (b • y) y = 0 :=
    (projectiveEDist_eq_zero_iff_exists_pos_smul hC hby hy (smul_ne_zero hb.ne' hy₀) hy₀).2
      ⟨b, hb, rfl⟩
  have h₁' : C.projectiveEDist x (a • x) = 0 := (C.projectiveEDist_comm _ _).trans h₁
  have h₂' : C.projectiveEDist y (b • y) = 0 := (C.projectiveEDist_comm _ _).trans h₂
  apply le_antisymm
  · have hl := projectiveEDist_triangle hC hax hx hby
    have hr := projectiveEDist_triangle hC hx hy hby
    exact (by simpa only [h₁, zero_add] using hl :
      C.projectiveEDist (a • x) (b • y) ≤ C.projectiveEDist x (b • y)).trans
        (by simpa only [h₂', add_zero] using hr)
  · have hl := projectiveEDist_triangle hC hx hax hy
    have hr := projectiveEDist_triangle hC hax hby hy
    exact (by simpa only [h₁', zero_add] using hl :
      C.projectiveEDist x y ≤ C.projectiveEDist (a • x) y).trans
        (by simpa only [h₂, add_zero] using hr)

section PositiveMap

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {K : ProperCone ℝ F} {T : E →ₗ[ℝ] F}

private theorem map_eq_zero_of_lowerRatio_pos
    (hC : (C : ConvexCone ℝ E).Salient) (hK : (K : ConvexCone ℝ F).Salient)
    (hT : ∀ q ∈ C, T q ∈ K) (hx : x ∈ C) (hy : y ∈ C) (hy₀ : y ≠ 0)
    (hxy : 0 < C.lowerRatio x y) (hTx : T x = 0) : T y = 0 := by
  by_contra hTy
  have h₁ := K.smul_mem (hT _ hy) hxy.le
  have h₂ := hT _ (lowerRatio_mem_of_salient hC hx hy hy₀).2
  rw [map_sub, map_smul, hTx, zero_sub] at h₂
  exact hK _ h₁ (smul_ne_zero hxy.ne' hTy) h₂

/-- A positive linear map is nonexpansive on the whole cone, including
boundary points and pairs whose images vanish. -/
theorem projectiveEDist_map_le
    (hC : (C : ConvexCone ℝ E).Salient) (hK : (K : ConvexCone ℝ F).Salient)
    (hT : ∀ q ∈ C, T q ∈ K) (hx : x ∈ C) (hy : y ∈ C) :
    K.projectiveEDist (T x) (T y) ≤ C.projectiveEDist x y := by
  by_cases htop : C.projectiveEDist x y = ⊤
  · rw [htop]
    exact le_top
  by_cases hx₀ : x = 0
  · subst x
    have hy₀ : y = 0 := by
      by_contra hn
      exact htop (projectiveEDist_zero_left C hn)
    simp [hy₀]
  have hy₀ : y ≠ 0 := fun h ↦ htop (h ▸ projectiveEDist_zero_right C hx₀)
  obtain ⟨hxy, hyx⟩ := (projectiveEDist_ne_top_iff hx₀ hy₀).1 htop
  by_cases hTx : T x = 0
  · rw [hTx, map_eq_zero_of_lowerRatio_pos hC hK hT hx hy hy₀ hxy hTx,
      projectiveEDist_zero_zero]
    exact bot_le
  have hTy : T y ≠ 0 := fun h ↦ hTx (map_eq_zero_of_lowerRatio_pos hC hK hT hy hx hx₀ hyx h)
  exact projectiveEDist_map_le_of_images_ne_zero hC hK hT hx hy hTx hTy

end PositiveMap

section NormComparison

/-- Wolf Corollary 8.2, Eq. (8.67), in finite projective distance: for nonzero
cone vectors with both lower ratios in `(0, 1]` and a cone-monotone norm,
`‖a - b‖ ≤ 3 * ((‖a‖ + ‖b‖) / 2 - √(‖a‖ * ‖b‖) * exp(-D(a, b) / 2))`. -/
theorem norm_sub_le_finiteProjectiveDistance (hm : C.NormMonotone)
    {a b : E} (ha : a ∈ C) (hb : b ∈ C) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hν : C.lowerRatio b a ≤ 1) (hμ : C.lowerRatio a b ≤ 1)
    (hνpos : 0 < C.lowerRatio b a) (hμpos : 0 < C.lowerRatio a b) :
    ‖a - b‖ ≤ 3 * ((‖a‖ + ‖b‖) / 2 - Real.sqrt (‖a‖ * ‖b‖) *
      Real.exp (-C.finiteProjectiveDistance a b / 2)) := by
  have h := norm_sub_le_lowerRatio_log hm ha hb ha0 hb0 hν hμ hνpos hμpos
  simpa only [finiteProjectiveDistance, neg_neg, mul_comm (C.lowerRatio a b)] using h

/-- Wolf Corollary 8.2, Eq. (8.67), in extended projective distance: for any
nonzero cone vectors with `inf(b/a) ≤ 1` and `inf(a/b) ≤ 1` under a
cone-monotone norm, the bound holds unconditionally, with `exp(-∞ / 2) = 0` at
infinite distance. -/
theorem norm_sub_le_projectiveEDist (hm : C.NormMonotone)
    {a b : E} (ha : a ∈ C) (hb : b ∈ C) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hν : C.lowerRatio b a ≤ 1) (hμ : C.lowerRatio a b ≤ 1) :
    ‖a - b‖ ≤ 3 * ((‖a‖ + ‖b‖) / 2 - Real.sqrt (‖a‖ * ‖b‖) *
      if C.projectiveEDist a b = ⊤ then 0
      else Real.exp (-(C.projectiveEDist a b).toReal / 2)) := by
  by_cases hTop : C.projectiveEDist a b = ⊤
  · rw [ite_eq_left hTop, mul_zero, sub_zero]
    have hsqrt := norm_sub_le_lowerRatio_sqrt hm ha hb ha0 hb0 hν hμ
    have hnonneg : 0 ≤ Real.sqrt (C.lowerRatio b a * ‖a‖ * (C.lowerRatio a b * ‖b‖)) :=
      Real.sqrt_nonneg _
    linarith
  · rw [ite_eq_right hTop]
    obtain ⟨hμpos, hνpos⟩ := (projectiveEDist_ne_top_iff ha0 hb0).1 hTop
    have hnn := finiteProjectiveDistance_nonneg_of_salient hm.salient ha hb ha0 hb0 hμpos hνpos
    rw [projectiveEDist_eq_ofReal ha0 hb0 hμpos hνpos, ENNReal.toReal_ofReal hnn]
    exact norm_sub_le_finiteProjectiveDistance hm ha hb ha0 hb0 hν hμ hνpos hμpos

end NormComparison

end ProperCone
