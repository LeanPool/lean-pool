/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! # Mass -/

@[expose] public section
namespace U1
open Finset
variable {O : Type*} [Fintype O]

/-- Sum the mass of the target value chosen by the decision at each observation. -/
noncomputable def success (p n : O → ℝ) (d : O → Bool) : ℝ :=
  ∑ o, if d o then p o else n o
/-- Choose the target with greater mass at each observation, breaking ties toward `true`. -/
noncomputable def mapRule (p n : O → ℝ) (o : O) : Bool :=
  decide (n o ≤ p o)

theorem map_success (p n : O → ℝ) : success p n (mapRule p n) = ∑ o, max (p o) (n o) :=
  by
  apply sum_congr rfl
  intro o _
  by_cases h : n o ≤ p o
  · simp [mapRule, h]
  · simp [mapRule, h, max_eq_right (le_of_not_ge h)]

theorem randomized_le_map (p n d : O → ℝ) (lo : ∀ o, 0 ≤ d o) (hi : ∀ o, d o ≤ 1) :
    ∑ o, (d o * p o + (1 - d o) * n o) ≤ success p n (mapRule p n) :=
  by
  rw [map_success]
  apply sum_le_sum
  intro o _
  have a := mul_le_mul_of_nonneg_left (le_max_left (p o) (n o)) (lo o)
  have b := mul_le_mul_of_nonneg_left (le_max_right (p o) (n o)) (sub_nonneg.mpr (hi o))
  linarith

theorem signed_mass_advantage (p n : O → ℝ) (norm : ∑ o, (p o + n o) = 1) :
    success p n (mapRule p n) - 1 / 2 = (∑ o, |p o - n o|) / 2 :=
  by
  have pt (o : O) : max (p o) (n o) + max (p o) (n o) = (p o + n o) + |p o - n o| :=
    by
    by_cases h : n o ≤ p o
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    · rw [max_eq_right (le_of_not_ge h), abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))];
      ring
  have e := sum_congr (s₁ := univ) rfl (fun o _ => pt o)
  simp only [sum_add_distrib] at e norm
  rw [map_success]; linarith
end U1
