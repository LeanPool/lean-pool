/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanTunnelingDerivation. -/
module

public import LeanPool.C19Tunneling.Decay
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Hyperbolic form of the finite rectangular transmission coefficient -/

@[expose] public section
namespace Tunneling

noncomputable section

theorem strip_sinh_scaled (g : ℝ) (n : ℕ) :
    Real.sinh g * stripPoly (2 * Real.cosh g) n = Real.sinh ((n : ℝ) * g) := by
  have hinv : Real.exp g * Real.exp (-g) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h := strip_closed hinv n
  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul] at h
  rw [show (n : ℝ) * (-g) = -((n : ℝ) * g) by ring] at h
  have hcosh : Real.exp g + Real.exp (-g) = 2 * Real.cosh g := by
    rw [Real.cosh_eq]
    ring
  rw [hcosh] at h
  rw [Real.sinh_eq, Real.sinh_eq]
  linarith only [h]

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
