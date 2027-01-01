/-
Copyright (c) 2026 Matija Bucić. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matija Bucić
-/
module

public import LeanPool.BabaiDiameter
meta import LeanPoolLinters.Challenge

/-! # Polynomial diameter of alternating and symmetric groups -/

challenge_pair

public theorem problem_polynomial_diameter :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      (∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤ (n : ℝ) ^ C) ∧
      (∀ S : Set (Equiv.Perm (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤ (n : ℝ) ^ C) :=
  Babai.polynomial_diameter

public theorem problem_signed_words :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, 3 ≤ n →
      (∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
        ∀ g, ∃ w : List (alternatingGroup (Fin n)),
          (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧ w.length ≤ n ^ d ∧ w.prod = g) ∧
      (∀ S : Set (Equiv.Perm (Fin n)), Subgroup.closure S = ⊤ →
        ∀ g, ∃ w : List (Equiv.Perm (Fin n)),
          (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧ w.length ≤ n ^ d ∧ w.prod = g) :=
  Babai.signed_words

public theorem problem_diameter_in_group_order :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      (∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤
          (Real.log (Nat.card (alternatingGroup (Fin n)) : ℝ)) ^ C) ∧
      (∀ S : Set (Equiv.Perm (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤
          (Real.log (Nat.card (Equiv.Perm (Fin n)) : ℝ)) ^ C) :=
  Babai.diameter_in_group_order
