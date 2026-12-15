/-
Copyright (c) 2026 The Artin Quintic Green 98 Lean Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nakamoto Umaru
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

public import LeanPool.ArtinQuintic.Defs
public import LeanPool.ArtinQuintic.Descent

/-!
# The 2-adic quintic counterexample and the threshold equality in Green's Problem 98

This module proves the four headline results in `namespace Green98`, using the verbatim definitions
`Green98.HasNontrivialZero` and `Green98.nu` from `FormalConjectures/GreensOpenProblems/98.lean`:

1. `Green98.not_hasNontrivialZero_5_27`: There exists a homogeneous degree-5 form in 27 variables
   over `ℤ` with no nontrivial integer zero.
2. `Green98.disproof_green_98`: Refutation of the equality `nu d = d ^ 2` for all odd
   `d ≥ 3` discussed in Green's Problem 98. This is the negation of `Green98.green_98`
   in Formal Conjectures.
3. `Green98.nu_five_ge_27`: Conditional on Birch's theorem for degree 5, `27 ≤ nu 5`.
4. `Green98.artin_odd_degree_5_Q2_counterexample`: Explicit odd-degree (`d = 5`) counterexample to
   Artin's conjecture over `ℚ_[2]` in `27 > 5 ^ 2` variables.
-/

@[expose] public section

namespace Green98

/-- There exists a homogeneous quintic form in 27 variables over `ℤ` with no nontrivial integer
zero. -/
theorem not_hasNontrivialZero_5_27 : ¬ HasNontrivialZero 5 27 := by
  intro h
  obtain ⟨x, hx, heval⟩ := h ArtinQuintic.formF ArtinQuintic.formF_isHomogeneous
  exact ArtinQuintic.formF_anisotropic_int x hx heval

/-- The threshold equality discussed in Green's Problem 98 fails: the natural-number
infimum `nu d` does not equal `d ^ 2` for every odd `d ≥ 3`. -/
theorem disproof_green_98 : ¬ (∀ d : ℕ, Odd d → 3 ≤ d → nu d = d ^ 2) := by
  intro h
  have h5 : nu 5 = 25 := h 5 ⟨2, rfl⟩ (by decide)
  exact nu_five_ne_25_of_not_hasNontrivialZero not_hasNontrivialZero_5_27 h5

/-- Conditional on Birch's theorem for degree 5 (nonemptiness of the threshold set),
`27 ≤ nu 5`. -/
theorem nu_five_ge_27
    (hbirch : ∃ ν : ℕ, ∀ n : ℕ, ν < n → HasNontrivialZero 5 n) :
    27 ≤ nu 5 :=
  nu_five_ge_27_of_not_hasNontrivialZero not_hasNontrivialZero_5_27 hbirch

/-- **Odd-Degree Counterexample to Artin's Conjecture over `ℚ_[2]`**: there exists a homogeneous
degree-5 integer polynomial in `27 > 5 ^ 2` variables with no nontrivial zero in `ℚ_[2] ^ 27`. -/
theorem artin_odd_degree_5_Q2_counterexample :
    ∃ F : MvPolynomial (Fin 27) ℤ, F.IsHomogeneous 5 ∧
      ∀ x : Fin 27 → ℚ_[2], x ≠ 0 → MvPolynomial.aeval x F ≠ 0 :=
  ⟨ArtinQuintic.formF, ArtinQuintic.formF_isHomogeneous, ArtinQuintic.formF_anisotropic_padic⟩

end Green98
