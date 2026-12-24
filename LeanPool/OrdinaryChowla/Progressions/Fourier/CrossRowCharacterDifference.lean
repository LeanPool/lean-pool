/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Estimates.BooleanCubeProduct
public import LeanPool.OrdinaryChowla.Progressions.Fourier.FiniteFourierSmoothing

/-! # Cross Row Character Difference -/

@[expose] public section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Product of `f n` with the conjugates of `g (n + h)` and the row character `χ h n`. -/
noncomputable def characterCrossRow (f g : G → ℂ) (χ : G → AddChar G ℂ) (h n : G) : ℂ :=
  (f n * star (g (n + h))) * star (χ h n)

omit [Fintype G] in
theorem characterCrossRow_norm [Finite G] (f g : G → ℂ) (χ : G → AddChar G ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) (h n : G) :
    ‖characterCrossRow f g χ h n‖ ≤ 1 := by
  let _ := Fintype.ofFinite G
  simp only [characterCrossRow, norm_mul, norm_star, AddChar.norm_apply, mul_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf n)).trans (hg (n + h))

omit [Fintype G] in
theorem characterCrossRow_derivative [Finite G] (f g : G → ℂ) (χ : G → AddChar G ℂ) (h k n : G) :
    multiplicativeDerivative (characterCrossRow f g χ h) k n =
      (multiplicativeDerivative f k n * star (multiplicativeDerivative g k (n + h))) * χ h k := by
  let _ := Fintype.ofFinite G
  have hcancel : χ h n * star (χ h n) = 1 := by
    change χ h n * (starRingEnd ℂ) (χ h n) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, AddChar.norm_apply]
    norm_num
  have hshift : n + k + h = n + h + k := by abel
  simp only [characterCrossRow, multiplicativeDerivative, star_mul, star_star,
    (χ h).map_add_eq_mul, hshift]
  calc
    _ = (((f n * star (f (n + k))) * (star (g (n + h)) * g (n + h + k))) * χ h k) *
        (χ h n * star (χ h n)) := by ring
    _ = _ := by rw [hcancel, mul_one]; ring

theorem characterCrossRow_derivative_correlation_norm (f g : G → ℂ)
    (χ : G → AddChar G ℂ) (h k : G) (K : G → ℂ) :
    ‖𝔼 n, multiplicativeDerivative (characterCrossRow f g χ h) k n * star (K n)‖ =
      ‖𝔼 n, (multiplicativeDerivative f k n * star (multiplicativeDerivative g k (n + h))) *
        star (K n)‖ := by
  have heq : (𝔼 n, multiplicativeDerivative (characterCrossRow f g χ h) k n * star (K n)) =
      χ h k * (𝔼 n, (multiplicativeDerivative f k n *
        star (multiplicativeDerivative g k (n + h))) * star (K n)) := by
    rw [Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro n _
    rw [characterCrossRow_derivative]
    ring
  rw [heq, norm_mul, AddChar.norm_apply, one_mul]

end Erdos3

end

end OAI
