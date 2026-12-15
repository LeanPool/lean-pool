/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegLocal.Geometry
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Symmetry

/-! # Forward and backward connections at the reference length -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

/-- The event that some site in the forward connection rectangle is too expensive. -/
def regLocalForward (μ : PtNorm 1) (t b w q L : ℝ) (m : ℕ) (x : Vertex 1) :
    Set (Config 1) :=
  {ω | ∃ y : Vertex 1,
    |((y.1 : ℝ) - (x.1 : ℝ)) - m| ≤ w * m ∧
    |regTransverse t x y| ≤ w * q ^ 2 ∧
    L < (passageTime ω x y : ℝ) - regLinear μ t b x y}

/-- The event that some site in the backward connection rectangle is too expensive. -/
def regLocalBackward (μ : PtNorm 1) (t b w q L : ℝ) (m : ℕ) (y : Vertex 1) :
    Set (Config 1) :=
  {ω | ∃ x : Vertex 1,
    |((y.1 : ℝ) - (x.1 : ℝ)) - m| ≤ w * m ∧
    |regTransverse t x y| ≤ w * q ^ 2 ∧
    L < (passageTime ω x y : ℝ) - regLinear μ t b x y}

private theorem regLocal_forward_measurable (μ : PtNorm 1) (t b w q L : ℝ)
    (m : ℕ) (x : Vertex 1) : MeasurableSet (regLocalForward μ t b w q L m x) := by
  simp only [regLocalForward, Set.ofPred_exists]
  refine MeasurableSet.iUnion fun y => ?_
  by_cases h : |((y.1 : ℝ) - (x.1 : ℝ)) - m| ≤ w * m ∧
      |regTransverse t x y| ≤ w * q ^ 2
  · simpa only [h.1, h.2, true_and] using measurableSet_lt (f := fun _ : Config 1 => L)
      measurable_const ((measurable_passageTime_real x y).sub_const (regLinear μ t b x y))
  · have he : {ω : Config 1 | |((y.1 : ℝ) - (x.1 : ℝ)) - m| ≤ w * m ∧
        |regTransverse t x y| ≤ w * q ^ 2 ∧
        L < (passageTime ω x y : ℝ) - regLinear μ t b x y} = ∅ := by
      ext ω
      exact ⟨fun hω => (h ⟨hω.1, hω.2.1⟩).elim, fun hω => hω.elim⟩
    rw [he]
    exact MeasurableSet.empty

theorem regLocal_measure_backward {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t b w q L : ℝ) (m : ℕ) (y : Vertex 1) :
    P (regLocalBackward μ t b w q L m y) = P (regLocalForward μ t b w q L m (-y)) := by
  let s : Option (Fin 1) → ℤ := fun _ => -1
  let Φ := signedPermIso (σ := Equiv.refl _) (s := s) (fun _ => Or.inr rfl)
  have hΦ (x : Vertex 1) : Φ x = -x := by
    apply vertexCoord_injective
    funext j
    rw [show vertexCoord (Φ x) j = (-1 : ℤ) * vertexCoord x j from
      congrFun (vertexCoord_signedPerm _ _ _) j]
    cases j <;> simp [vertexCoord]
  have hchange (x : Vertex 1) :
      (((-x).1 : ℝ) - ((-y).1 : ℝ)) = (y.1 : ℝ) - (x.1 : ℝ) := by
    simp only [Prod.fst_neg, Int.cast_neg]
    ring
  have ht (x : Vertex 1) : regTransverse t (-y) (-x) = regTransverse t x y := by
    rw [regLocal_transverse_neg]
    unfold regTransverse
    ring
  have hl (x : Vertex 1) : regLinear μ t b (-y) (-x) = regLinear μ t b x y := by
    rw [regLocal_linear_eq, regLocal_linear_eq, ht, hchange]
  have he : transport Φ ⁻¹' regLocalForward μ t b w q L m (-y) =
      regLocalBackward μ t b w q L m y := by
    ext ω
    constructor
    · rintro ⟨x, hr, htx, hL⟩
      obtain ⟨x, rfl⟩ := neg_surjective x
      rw [hchange] at hr
      rw [ht] at htx
      rw [hl, passageTime_transport, hΦ, hΦ, neg_neg, neg_neg, passageTime_symm] at hL
      exact ⟨x, hr, htx, hL⟩
    · rintro ⟨x, hr, htx, hL⟩
      refine ⟨-x, by rwa [hchange], by rwa [ht], ?_⟩
      rw [hl, passageTime_transport, hΦ, hΦ, neg_neg, neg_neg, passageTime_symm]
      exact hL
  rw [← he]
  exact (IsIIDWeights.measurePreserving_transport hP Φ).measure_preimage
    (regLocal_forward_measurable μ t b w q L m (-y)).nullMeasurableSet

end FPPLattice
