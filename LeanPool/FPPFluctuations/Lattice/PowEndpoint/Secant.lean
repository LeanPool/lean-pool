/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Secant comparison for the discretely convex mean strip metric. -/

public section

namespace FPPLattice

private theorem pow_endpoint_discrete_secants (A : ℤ → ℝ)
    (hA : Monotone fun y => A (y + 1) - A y) (y : ℤ) (m : ℕ) :
    A y - A (y - m) ≤ m * (A (y + 1) - A y) ∧
      m * (A (y + 1) - A y) ≤ A (y + m) - A y := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hl := hA (show y - ((m + 1 : ℕ) : ℤ) ≤ y by omega)
    have hr := hA (show y ≤ y + (m : ℤ) by omega)
    simp only [Nat.cast_succ] at hl ⊢
    change A (y - ((m : ℤ) + 1) + 1) - A (y - ((m : ℤ) + 1)) ≤ A (y + 1) - A y at hl
    have he : y - ((m : ℤ) + 1) + 1 = y - m := by omega
    rw [he] at hl
    rw [← add_assoc y (m : ℤ) 1]
    constructor
    · linarith only [ih.1, hl]
    · linarith only [ih.2, hr]

/-- An adjacent increment of a convex sequence is controlled by its two
macroscopic secants. A shape approximation at the three secant vertices and
a Hölder bound for the shape derivative give the advertised error. -/
theorem pow_endpoint_secant_error (A : ℤ → ℝ)
    (hA : Monotone fun y => A (y + 1) - A y)
    (g : ℝ → ℝ) (hd : Differentiable ℝ g)
    {n H E : ℝ} (hn : 0 < n) (y : ℤ) (m : ℕ) (hm : 0 < m)
    (hder : ∀ s ∈ Set.Icc (((y : ℝ) - m) / n) (((y : ℝ) + m) / n),
      |deriv g s - deriv g ((y : ℝ) / n)| ≤ H)
    (hlo : |A (y - m) - n * g (((y : ℝ) - m) / n)| ≤ E)
    (hmid : |A y - n * g ((y : ℝ) / n)| ≤ E)
    (hhi : |A (y + m) - n * g (((y : ℝ) + m) / n)| ≤ E) :
    |(A (y + 1) - A y) - deriv g ((y : ℝ) / n)| ≤ H + 2 * E / m := by
  let l := ((y : ℝ) - m) / n
  let x := (y : ℝ) / n
  let u := ((y : ℝ) + m) / n
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hlx : l < x := by dsimp [l, x]; gcongr; linarith only [hm']
  have hxu : x < u := by dsimp [x, u]; gcongr; linarith only [hm']
  obtain ⟨cl, hcl, hl⟩ := exists_deriv_eq_slope g hlx hd.continuous.continuousOn
    hd.differentiableOn
  obtain ⟨cr, hcr, hr⟩ := exists_deriv_eq_slope g hxu hd.continuous.continuousOn
    hd.differentiableOn
  have hcL := (abs_le.mp (hder cl ⟨hcl.1.le, hcl.2.le.trans hxu.le⟩)).1
  have hcU := (abs_le.mp (hder cr ⟨hlx.le.trans hcr.1.le, hcr.2.le⟩)).2
  have heL : x - l = (m : ℝ) / n := by dsimp [x, l]; ring
  have heU : u - x = (m : ℝ) / n := by dsimp [x, u]; ring
  have hsl : (m : ℝ) * deriv g cl = n * (g x - g l) := by
    rw [hl, heL]
    field_simp
  have hsu : (m : ℝ) * deriv g cr = n * (g u - g x) := by
    rw [hr, heU]
    field_simp
  have ⟨hAlo, hAhi⟩ := pow_endpoint_discrete_secants A hA y m
  have hL : (m : ℝ) * (deriv g x - H) ≤ (m : ℝ) * deriv g cl :=
    mul_le_mul_of_nonneg_left (by linarith only [hcL]) hm'.le
  have hU : (m : ℝ) * deriv g cr ≤ (m : ℝ) * (deriv g x + H) :=
    mul_le_mul_of_nonneg_left (by linarith only [hcU]) hm'.le
  have hL' := (abs_le.mp hlo).2
  have hM₁ := (abs_le.mp hmid).1
  have hM₂ := (abs_le.mp hmid).2
  have hU' := (abs_le.mp hhi).2
  change A (y - m) - n * g l ≤ E at hL'
  change -E ≤ A y - n * g x at hM₁
  change A y - n * g x ≤ E at hM₂
  change A (y + m) - n * g u ≤ E at hU'
  rw [hsl] at hL
  rw [hsu] at hU
  have hden : (2 * E / (m : ℝ)) * m = 2 * E := div_mul_cancel₀ _ hm'.ne'
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_right _ hm'
    nlinarith only [hden, hL, hL', hM₁, hAlo]
  · apply le_of_mul_le_mul_right _ hm'
    nlinarith only [hden, hU, hU', hM₁, hM₂, hAhi]

end FPPLattice
