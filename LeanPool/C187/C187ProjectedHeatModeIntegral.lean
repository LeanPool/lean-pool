/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187DualHeatApproximation
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The projected heat integral has the reduced resolvent coefficient on each form eigenmode. -/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace C187.PassB

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The bounded form-dual heat pairing on a graph eigenmode keeps its exact
exponential multiplier. Injectivity is only needed on the form graph. -/
theorem graph_dual_heat_eigenmode_pair (J : F →L[ℝ] H) (hJ : Function.Injective J)
    (S : H →L[ℝ] H) (L : H →L[ℝ] F) (D : StrongDual ℝ F →L[ℝ] H)
    (hLift : J.comp L = S) (hPair : ∀ g v, ⟪D g, v⟫_ℝ = g (L v))
    {m : ℝ} {z : F} (hEig : S (J z) = m • J z) (f : StrongDual ℝ F) :
    ⟪D f, J z⟫_ℝ = m * f z := by
  have hz : L (J z) = m • z := hJ (by
    exact (congrArg (fun A : H →L[ℝ] H => A (J z)) hLift).trans (hEig.trans (J.map_smul m z).symm))
  exact (hPair f (J z)).trans ((congrArg f hz).trans (f.map_smul m z))

/-- The ground-subtracted positive-time heat integrates to the exact reduced
resolvent coefficient on a graph mode above the ground energy. The subtraction
uses the same normalized ground ray as the weak form. -/
theorem graph_dual_heat_projected_integral_mode (J : F →L[ℝ] H)
    (D : ℝ → StrongDual ℝ F →L[ℝ] H) (f : StrongDual ℝ F) (z₀ z : F) {E₀ E : ℝ}
    (hE : E₀ < E) (hOrth : ⟪J z₀, J z⟫_ℝ = 0)
    (hMode : ∀ t : ℝ, 0 < t → ⟪D t f, J z⟫_ℝ = Real.exp (-t * E) * f z) :
    (∫ t in Ioi (0 : ℝ), Real.exp (t * E₀) * ⟪D t f, J z⟫_ℝ - f z₀ * ⟪J z₀, J z⟫_ℝ) =
      (E - E₀)⁻¹ * f z := by
  have hneg : -(E - E₀) < 0 := neg_neg_of_pos (sub_pos.mpr hE)
  calc
    _ = ∫ t in Ioi (0 : ℝ), (Real.exp (-(E - E₀) * t)) * f z := by
      apply integral_congr_ae
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      change Real.exp (t * E₀) * ⟪D t f, J z⟫_ℝ - f z₀ * ⟪J z₀, J z⟫_ℝ = _
      rw [hOrth, mul_zero, sub_zero, hMode t ht, ← mul_assoc, ← Real.exp_add]
      have h : t * E₀ + -t * E = -(E - E₀) * t := by ring
      rw [h]
    _ = _ := by
      rw [integral_mul_const, integral_exp_mul_Ioi hneg, mul_zero, Real.exp_zero, div_neg,
          neg_div, neg_neg, one_div]

end C187.PassB
