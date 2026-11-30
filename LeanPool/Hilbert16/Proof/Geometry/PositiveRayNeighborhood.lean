/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Order.Basic

/-! # Positive ray orientations on an open neighborhood -/

public section

namespace Hilbert16

open Set

/-- A nonzero vector in a finite real coordinate space has a normalized
linear projection. -/
theorem exists_normalized_projection {n : ℕ} (w : Fin n → ℝ) (hw : w ≠ 0) :
    ∃ π : (Fin n → ℝ) →L[ℝ] ℝ, π w = 1 := by
  classical
  by_contra h
  apply hw
  funext i
  by_contra hi
  have hwi : w i ≠ 0 := hi
  let π : (Fin n → ℝ) →L[ℝ] ℝ :=
    (w i)⁻¹ • ContinuousLinearMap.proj i
  exact h ⟨π, by simp [π, hwi]⟩

open Filter in
/-- A differentiable displacement that is nonnegative immediately to the right
of zero has a nonnegative derivative at zero. -/
theorem derivative_nonneg_of_right_displacement {f : ℝ → ℝ} {slope : ℝ}
    (hder : HasDerivAt f slope 0) (hnonneg : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0),
      0 ≤ f x - f 0) : 0 ≤ slope := by
  apply ge_of_tendsto hder.tendsto_slope_zero_right
  filter_upwards [hnonneg, self_mem_nhdsWithin] with x hx hxp
  simp only [zero_add, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt hxp)) hx

/-- A positive projection of both tangent and ray makes their proportionality
coefficient positive throughout a smaller open neighborhood. -/
theorem exists_positive_ray_neighborhood {Q E : Type*} [TopologicalSpace Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set Q) (hS : IsOpen S) (p₀ : Q) (hp₀ : p₀ ∈ S)
    (curve : Q → ℝ → E) (v ray : Q → E) (π : E →L[ℝ] ℝ)
    (hv : ContinuousOn v S) (hr : ContinuousOn ray S)
    (hvp : 0 < π (v p₀)) (hrp : 0 < π (ray p₀))
    (hcol : ∀ p ∈ S, ∃ b : ℝ, b ≠ 0 ∧ v p = b • ray p)
    (hder : ∀ p ∈ S, HasDerivAt (curve p) (v p) 0) :
    ∃ W : Set Q, IsOpen W ∧ p₀ ∈ W ∧ W ⊆ S ∧
      ∀ p ∈ W, ∃ b : ℝ, 0 < b ∧ HasDerivAt (curve p) (b • ray p) 0 := by
  let W := S ∩ (fun p ↦ π (v p)) ⁻¹' Ioi 0 ∩ (fun p ↦ π (ray p)) ⁻¹' Ioi 0
  have hW : IsOpen W :=
    ((π.continuous.comp_continuousOn hr).mono inter_subset_left).isOpen_inter_preimage
      ((π.continuous.comp_continuousOn hv).isOpen_inter_preimage hS isOpen_Ioi) isOpen_Ioi
  refine ⟨W, hW, ⟨⟨hp₀, hvp⟩, hrp⟩, fun _ hp ↦ hp.1.1, ?_⟩
  intro p hp
  obtain ⟨b, _, hb⟩ := hcol p hp.1.1
  refine ⟨b, ?_, hb ▸ hder p hp.1.1⟩
  have he : 0 < π (v p) := hp.1.2
  rw [hb, map_smul, smul_eq_mul] at he
  exact pos_of_mul_pos_left he hp.2.le

end Hilbert16
