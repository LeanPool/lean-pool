/-
Copyright (c) 2026 Matija Bucić. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matija Bucić
-/
module

public import LeanPool.BabaiDiameter.Conclusion

/-! # Proofs of the three diameter bounds -/

public section

namespace Babai

/-- One positive exponent works for all degrees and all generating sets of both groups. -/
theorem polynomial_diameter :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      (∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤ (n : ℝ) ^ C) ∧
      (∀ S : Set (Equiv.Perm (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤ (n : ℝ) ^ C) :=
  BabaiDiameter.PolyDiam.polynomial_diameter

/-- Every element has a word of polynomial length in the generators and their inverses.
The exponent is a single positive integer. -/
theorem signed_words :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, 3 ≤ n →
      (∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
        ∀ g, ∃ w : List (alternatingGroup (Fin n)),
          (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧ w.length ≤ n ^ d ∧ w.prod = g) ∧
      (∀ S : Set (Equiv.Perm (Fin n)), Subgroup.closure S = ⊤ →
        ∀ g, ∃ w : List (Equiv.Perm (Fin n)),
          (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧ w.length ≤ n ^ d ∧ w.prod = g) :=
  BabaiDiameter.verified_signed_words

/-- Babai's bound in terms of the order of the group, with the natural logarithm. -/
theorem diameter_in_group_order :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      (∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤
          (Real.log (Nat.card (alternatingGroup (Fin n)) : ℝ)) ^ C) ∧
      (∀ S : Set (Equiv.Perm (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤
          (Real.log (Nat.card (Equiv.Perm (Fin n)) : ℝ)) ^ C) :=
  BabaiDiameter.PolyDiam.order_diameter

end Babai
