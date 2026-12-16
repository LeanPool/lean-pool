/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.FunctionField.RiemannSpaceBasic
public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.FunctionField.WeakRiemannRoch

/-!
# Sections of divisors in large degree
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

open Filter

variable {F : Type} [Field F] [Algebra K F] {D : Divisor F} [IsCurve F]

theorem exists_effective (h : (genus F : ℤ) ≤ deg D) : ∃ x, x ≠ 0 ∧ 0 ≤ divs x + D :=
  ell_pos_iff_effective.mp (by have := rr_lower D; omega)

theorem ell_genus_zero (hg : genus F = 0) (hD : 0 ≤ deg D) :
    (ell D : ℤ) = deg D + 1 := by
  have := ell_le_deg hD
  have := rr_lower D
  omega


theorem section_high (F : Type) [Field F] [Algebra K F] [IsCurve F] :
    ∃ m : ℤ, ∀ D : Divisor F, m ≤ deg D → ∀ P,
      ∃ x ∈ space D, x ≠ 0 ∧ P.ord x = -D P := by
  obtain ⟨m,hm⟩ := rr_high F
  refine ⟨m+1, fun D hD P => ell_jump_iff.mp ?_⟩
  have hd := hm D (by omega)
  have he := hm (D - Finsupp.single P 1) (by rw [map_sub, deg_single]; omega)
  rw [map_sub, deg_single] at he
  omega

theorem Place.exists_poles_single (P : Place F) :
    ∀ᶠ n : ℤ in atTop, ∃ x, poles x = Finsupp.single P n := by
  obtain ⟨m,hm⟩ := section_high F
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop (0 : ℤ)] with n hn h0
  obtain ⟨x, hx, -, ho⟩ := hm (Finsupp.single P n) (by rwa [deg_single]) P
  exact ⟨x, poles_single_of_ord h0 hx (by simpa using ho)⟩

end OAI.NumberTheory.Vojta.Unbounded.Four
