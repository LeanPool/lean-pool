/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanTunnelingDerivation. -/
module

public import LeanPool.C19Tunneling.Decay
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-! # Hyperbolic form of the finite rectangular transmission coefficient -/

@[expose] public section
namespace Tunneling

noncomputable section
open Polynomial Polynomial.Chebyshev

/-- The native strip coefficient is precisely Mathlib's second-kind Chebyshev
 polynomial at the scalar recurrence coefficient divided by two. This includes
 the zero-width case via the independently defined index −1 polynomial. -/
theorem strip_chebyshev (b : ℝ) (n : ℕ) :
    stripPoly b n = (U ℝ ((n : ℤ)-1)).eval (b/2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [stripPoly]
  | one => norm_num [stripPoly]
  | more n ih₀ ih₁ =>
    rw [stripPoly, ih₀, ih₁]
    rw [show ((n+2 : ℕ) : ℤ)-1 = (n : ℤ)-1+2 by omega, U_add_two]
    rw [show ((n+1 : ℕ) : ℤ)-1 = (n : ℤ)-1+1 by omega]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    rw [show (2 : ℝ[X]).eval (b/2) = 2 by norm_num]
    ring

theorem strip_sinh_scaled (g : ℝ) (n : ℕ) :
    Real.sinh g * stripPoly (2 * Real.cosh g) n = Real.sinh ((n : ℝ) * g) := by
  rw [strip_chebyshev, show 2 * Real.cosh g / 2 = Real.cosh g by ring]
  have h := U_real_cosh g ((n : ℤ)-1)
  have he : (((n : ℤ)-1 : ℤ) : ℝ)+1 = (n : ℝ) := by
    push_cast
    ring
  rw [he] at h
  simpa only [mul_comm] using h

/-- The unit spatial phase of an exterior wave at site-to-site angle theta. -/
def leadPhase (θ : ℝ) : ℂ := ⟨Real.cos θ, Real.sin θ⟩

theorem leadPhase_unit (θ : ℝ) : Complex.normSq (leadPhase θ) = 1 := by
  simp only [leadPhase, Complex.normSq_apply]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Exact coefficient before sending the mesh to zero. The strip grows in
number of planes while its physical thickness can be kept fixed separately. -/
theorem hyperbolic_transmission {g θ : ℝ} (hg : 0 < g) (hθ : 0 < Real.sin θ) (n : ℕ) :
    transmission (2 * Real.cosh g) (leadPhase θ) n =
      1 / (1 + ((Real.cosh g - Real.cos θ) / (Real.sin θ * Real.sinh g)) ^ 2 *
        (Real.sinh ((n : ℝ) * g)) ^ 2) := by
  rw [transmission_formula hθ (leadPhase_unit θ)]
  change 1 / (1 + (2 * Real.cosh g - 2 * Real.cos θ) ^ 2 * (stripPoly (2 * Real.cosh g) n) ^ 2 /
    (4 * Real.sin θ ^ 2)) = _
  rw [← strip_sinh_scaled]
  have hz : Real.sinh g ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hg)
  congr 2
  field_simp [ne_of_gt hθ, hz]
  ring

end

end Tunneling
