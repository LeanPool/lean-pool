/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Analysis.Real.BirkhoffFiniteDiameter

/-!
# Extended projective distance and Birkhoff's diameter coefficient

On nonzero cone vectors the extended Hilbert distance is infinite exactly
when the two vectors do not dominate positive multiples of one another.
For zero output pairs we set \(D(0,0)=0\), so the zero map has contraction
coefficient zero without assigning a projective ray to zero. A mixed pair
of a zero and a nonzero vector is assigned infinity.

The diameter is the supremum over images of interior points (Wolf, Eq. 8.88).
A finite diameter uses the finite estimate; an infinite diameter gives
coefficient one and uses order preservation directly (Eq. 8.89).
-/

@[expose] public section

open scoped ENNReal

namespace ProperCone

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

open scoped Classical in
/-- Hilbert's extended projective distance, with an explicit value for
zero pairs. For comparable nonzero vectors, use the two positive order ratios. -/
noncomputable def projectiveEDist (C : ProperCone ℝ E) (x y : E) : ℝ≥0∞ :=
  if x = 0 ∧ y = 0 then 0 else
    if x ≠ 0 ∧ y ≠ 0 ∧ 0 < C.lowerRatio x y ∧ 0 < C.lowerRatio y x then
      ENNReal.ofReal (C.finiteProjectiveDistance x y)
    else ⊤

/-- A pair of zero vectors has distance zero, without treating zero as a
projective ray. -/
@[simp] theorem projectiveEDist_zero_zero (C : ProperCone ℝ E) :
    C.projectiveEDist 0 0 = 0 := by
  simp [projectiveEDist]

/-- For nonzero vectors, finiteness is equivalent to positivity of both
lower order ratios. -/
theorem projectiveEDist_ne_top_iff {C : ProperCone ℝ E} {x y : E}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    C.projectiveEDist x y ≠ ⊤ ↔
      0 < C.lowerRatio x y ∧ 0 < C.lowerRatio y x := by
  classical
  by_cases h : 0 < C.lowerRatio x y ∧ 0 < C.lowerRatio y x
  · simp [projectiveEDist, hx, hy, h.1, h.2]
  · simp [projectiveEDist, hx, hy, h]

/-- The real formula embeds into the extended distance on nonzero
comparable pairs. -/
theorem projectiveEDist_eq_ofReal {C : ProperCone ℝ E} {x y : E}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : 0 < C.lowerRatio x y)
    (hyx : 0 < C.lowerRatio y x) :
    C.projectiveEDist x y = ENNReal.ofReal (C.finiteProjectiveDistance x y) := by
  classical
  simp [projectiveEDist, hx, hy, hxy, hyx]

/-- The supremum in Wolf (8.88) over images of interior pairs. -/
noncomputable def projectiveDiameter (C : ProperCone ℝ E) (K : ProperCone ℝ F)
    (T : E →ₗ[ℝ] F) : ℝ≥0∞ :=
  ⨆ x : {x // x ∈ interior (C : Set E)},
    ⨆ y : {y // y ∈ interior (C : Set E)}, K.projectiveEDist (T x) (T y)

/-- The Birkhoff coefficient is \(\tanh(\Delta/4)\) at finite diameter
and one at infinite diameter. -/
noncomputable def projectiveContractionFactor (δ : ℝ≥0∞) : ℝ≥0∞ :=
  if δ = ⊤ then 1 else ENNReal.ofReal (Real.tanh (δ.toReal / 4))

/-- The projective contraction coefficient is finite even at infinite diameter. -/
theorem projectiveContractionFactor_ne_top (δ : ℝ≥0∞) :
    projectiveContractionFactor δ ≠ ⊤ := by
  by_cases h : δ = ⊤ <;> simp [projectiveContractionFactor, h]

/-- The extended projective contraction coefficient is nondecreasing. -/
theorem projectiveContractionFactor_mono :
    Monotone projectiveContractionFactor := by
  intro a b h
  by_cases hb : b = ⊤
  · subst b
    by_cases ha : a = ⊤
    · simp [ha]
    · simp only [projectiveContractionFactor, ha, ite_false, ite_true]
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.tanh_lt_one _).le
  · have ha : a ≠ ⊤ := fun ha => hb (top_unique (ha ▸ h))
    simp only [projectiveContractionFactor, ha, hb, ite_false]
    exact ENNReal.ofReal_le_ofReal (Real.birkhoff_tanh_quarter_mono (ENNReal.toReal_mono hb h))

/-- The real-valued coefficient is nondecreasing since the extended
coefficient is always finite. -/
theorem projectiveContractionFactor_toReal_mono :
    Monotone (fun d : ℝ≥0∞ ↦ (projectiveContractionFactor d).toReal) := by
  intro a b h
  exact ENNReal.toReal_mono (projectiveContractionFactor_ne_top b)
    (projectiveContractionFactor_mono h)

/-- The zero map has diameter zero and contraction coefficient zero. -/
theorem projectiveDiameter_zero_and_factor_zero (C : ProperCone ℝ E) (K : ProperCone ℝ F) :
    C.projectiveDiameter K (0 : E →ₗ[ℝ] F) = 0 ∧ projectiveContractionFactor 0 = 0 := by
  constructor
  · apply le_antisymm _ bot_le
    exact iSup_le fun _ ↦ iSup_le fun _ ↦ by simp
  · simp [projectiveContractionFactor, Real.tanh_zero]

/-- A positive linear map cannot increase the extended distance when both
images are nonzero. Input pairs with infinite distance require no bound. -/
theorem projectiveEDist_map_le_of_images_ne_zero
    {C : ProperCone ℝ E} {K : ProperCone ℝ F}
    (hC : (C : ConvexCone ℝ E).Salient) (hK : (K : ConvexCone ℝ F).Salient)
    {T : E →ₗ[ℝ] F} (hT : ∀ x ∈ C, T x ∈ K)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) (hTx₀ : T x ≠ 0) (hTy₀ : T y ≠ 0) :
    K.projectiveEDist (T x) (T y) ≤ C.projectiveEDist x y := by
  have hx₀ : x ≠ 0 := fun h ↦ hTx₀ (by rw [h, map_zero])
  have hy₀ : y ≠ 0 := fun h ↦ hTy₀ (by rw [h, map_zero])
  by_cases hf : C.projectiveEDist x y = ⊤
  · rw [hf]
    exact le_top
  obtain ⟨hxy, hyx⟩ := (projectiveEDist_ne_top_iff hx₀ hy₀).1 hf
  have h₁ := lowerRatio_le_map_of_salient hC hK hT hx hy hy₀ hTy₀
  have h₂ := lowerRatio_le_map_of_salient hC hK hT hy hx hx₀ hTx₀
  rw [projectiveEDist_eq_ofReal hTx₀ hTy₀ (hxy.trans_le h₁) (hyx.trans_le h₂),
    projectiveEDist_eq_ofReal hx₀ hy₀ hxy hyx]
  exact ENNReal.ofReal_le_ofReal
    (neg_log_lowerRatio_map_le_of_salient hC hK hT hx hy hx₀ hy₀ hTx₀ hTy₀ hxy hyx)

/-- Wolf's diameter contraction on all interior pairs, including
infinite diameter and the zero map under the explicit zero-pair convention. -/
theorem projectiveEDist_map_le_diameter_factor
    {C : ProperCone ℝ E} {K : ProperCone ℝ F}
    (hC : (C : ConvexCone ℝ E).Salient) (hK : (K : ConvexCone ℝ F).Salient)
    {T : E →ₗ[ℝ] F} (hT : ∀ x ∈ C, T x ∈ K)
    {x y : E} (hx : x ∈ interior (C : Set E)) (hy : y ∈ interior (C : Set E)) :
    K.projectiveEDist (T x) (T y) ≤
      projectiveContractionFactor (C.projectiveDiameter K T) * C.projectiveEDist x y := by
  by_cases hT₀ : T = 0
  · rw [hT₀, LinearMap.zero_apply, LinearMap.zero_apply, projectiveEDist_zero_zero]
    exact bot_le
  have hTx₀ := map_ne_zero_of_mem_interior hK hT₀ hT hx
  have hTy₀ := map_ne_zero_of_mem_interior hK hT₀ hT hy
  let δ := C.projectiveDiameter K T
  change K.projectiveEDist (T x) (T y) ≤ projectiveContractionFactor δ * C.projectiveEDist x y
  by_cases hδ : δ = ⊤
  · rw [projectiveContractionFactor, ite_eq_left hδ, one_mul]
    exact projectiveEDist_map_le_of_images_ne_zero hC hK hT (interior_subset hx)
      (interior_subset hy) hTx₀ hTy₀
  have hle (u v : E) (hu : u ∈ interior (C : Set E)) (hv : v ∈ interior (C : Set E)) :
      K.projectiveEDist (T u) (T v) ≤ δ :=
    le_iSup_of_le ⟨u, hu⟩ (le_iSup_of_le ⟨v, hv⟩ le_rfl)
  have hd : C.HasFiniteProjectiveDiameter K T δ.toReal := by
    intro u hu v hv
    have hu₀ := map_ne_zero_of_mem_interior hK hT₀ hT hu
    have hv₀ := map_ne_zero_of_mem_interior hK hT₀ hT hv
    have hf : K.projectiveEDist (T u) (T v) ≠ ⊤ := ne_top_of_le_ne_top hδ (hle u v hu hv)
    obtain ⟨huv, hvu⟩ := (projectiveEDist_ne_top_iff hu₀ hv₀).1 hf
    refine ⟨huv, hvu, (ENNReal.ofReal_le_iff_le_toReal hδ).1 ?_⟩
    rw [← projectiveEDist_eq_ofReal hu₀ hv₀ huv hvu]
    exact hle u v hu hv
  have hx₀ : x ≠ 0 := fun h ↦ hTx₀ (by rw [h, map_zero])
  have hy₀ : y ≠ 0 := fun h ↦ hTy₀ (by rw [h, map_zero])
  have hxy := lowerRatio_pos_of_mem_interior hC hx (interior_subset hy) hy₀
  have hyx := lowerRatio_pos_of_mem_interior hC hy (interior_subset hx) hx₀
  obtain ⟨hTxTy, hTyTx, _⟩ := hd x hx y hy
  have hc : 0 ≤ Real.tanh (δ.toReal / 4) := by
    simpa only [zero_div, Real.tanh_zero] using
      Real.birkhoff_tanh_quarter_mono (a := 0) (b := δ.toReal) ENNReal.toReal_nonneg
  rw [projectiveContractionFactor, ite_eq_right hδ,
    projectiveEDist_eq_ofReal hTx₀ hTy₀ hTxTy hTyTx,
    projectiveEDist_eq_ofReal hx₀ hy₀ hxy hyx, ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal (finiteProjectiveDistance_map_le_tanh_mul hC hK hT hd hx hy)

end ProperCone
