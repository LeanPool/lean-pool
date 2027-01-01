/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
module
public import LeanPool.DuguePowerDomains.Dugue.Cone
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Lean Pool module documentation for Dugué power domains. -/

@[expose] public section

namespace Dugue

/-- The real log of a continuous positive multiplicative law is determined by
its values on the coordinate vectors, also at negative exponents. -/
theorem exp_sum_basis {d : ℕ} (f : (Fin d → ℝ) → ℝ) (ha : ∀ x y, f (x + y) = f x + f y)
    (hc : Continuous f) (q : Fin d → ℝ) :
    Complex.exp (∑ i, (q i : ℂ) * (f (Pi.single i 1) : ℂ)) = ((Real.exp (f q) : ℝ) : ℂ) := by
  let L := (AddMonoidHom.mk' f ha).toRealLinearMap hc
  have he : (∑ i, q i • (Pi.single i 1 : Fin d → ℝ)) = q := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hf := congrArg L he
  rw [map_sum] at hf
  simp only [map_smul, smul_eq_mul] at hf
  rw [Complex.ofReal_exp, ← show (∑ i, q i * f (Pi.single i 1)) = f q from hf]
  simp

end Dugue
