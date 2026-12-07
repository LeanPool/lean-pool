/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22V.DraftSharedModeTrial
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! From an invertible factor A with A* A = V* V construct the actual
normalized isometry W = V A^{-1}; do not assume isometric exterior maps
or normalized approximants as separate hypotheses. -/

@[expose] public section

noncomputable section
namespace U22P
open U22V ContinuousLinearMap
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Exterior map after changing the input coordinates by the inverse of `A`. -/
def normExterior (V : H →L[ℂ] F) (A : H ≃L[ℂ] H) : H →L[ℂ] F :=
  V.comp A.symm.toContinuousLinearMap

theorem normExterior_iso (V : H →L[ℂ] F) (A : H ≃L[ℂ] H)
    (h : adjoint V ∘L V = adjoint A.toContinuousLinearMap ∘L A.toContinuousLinearMap)
    (x : H) : ‖normExterior V A x‖ = ‖x‖ := by
  change ‖V (A.symm x)‖ = ‖x‖
  rw [V.apply_norm_eq_sqrt_inner_adjoint_left, h,
      ← A.toContinuousLinearMap.apply_norm_eq_sqrt_inner_adjoint_left]
  simp

theorem normExterior_trial {I K E : Type*} [Fintype I] [Fintype K]
    [AddCommGroup E] [Module ℂ E]
    {H : I → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i,
        CompleteSpace (H i)]
    (T : E →ₗ[ℂ] F) (hT : Function.Injective T)
    (P : ∀ i, E →ₗ[ℂ] H i) (V : ∀ i, H i →L[ℂ] F) (A : ∀ i, H i ≃L[ℂ] H i)
    (hA : ∀ i, adjoint (V i) ∘L (V i) = adjoint (A i).toContinuousLinearMap ∘L (A
        i).toContinuousLinearMap)
    (u : I → EuclideanSpace ℂ K) (hu : ∀ i, ‖u i‖ = 1)
    (b : I → ℂ) (hb : ∑ i, ‖b i‖ ^ 2 = 1)
    {e : ℝ} (he : 0 ≤ e) (he' : e < 1)
    (herr : ∀ i z, ‖V i (P i z) - T z‖ ≤ e * ‖T z‖) :
    ∃ Q : E →ₗ[ℂ] PiLp 2 H,
      Function.Injective Q ∧ Module.finrank ℂ Q.range = Module.finrank ℂ E ∧
      ∀ h ∈ Q.range, ‖∑ i, exteriorTagged (u i) (normExterior (V i) (A i) (h i))‖ ≤
        (‖∑ i, b i • u i‖ + Real.sqrt (Fintype.card I)*e)/(1-e) * ‖h‖ := by
  apply normalized_exterior_trial_range T hT
    (fun i => (A i).toLinearEquiv.toLinearMap.comp (P i)) (fun i => (normExterior (V i) (A
        i)).toLinearMap)
    (fun i => normExterior_iso _ _ (hA i)) u hu b hb he he'
  intro i z
  simpa [normExterior] using herr i z

end U22P
