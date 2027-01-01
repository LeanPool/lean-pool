/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.QuotientMultisetObstructions
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open QuotientWords Subgroup Set

public theorem exercise_problem5_5 :
    ∀ {G : Type*} [Group G] [Finite G],
      (∃ g x : G, g * x ≠ x * g) →
        ∃ A : Multiset G, A.card = Nat.card G ∧ ProductOne A ∧ ¬ Realizable A :=
  QuotientWords.problem5_5

public theorem exercise_problem5_6 :
    ∀ {G : Type*} [Group G] [Finite G],
      (∃ (g h : G) (m : ℕ), m ≤ Nat.card G ∧ ProductOne (A g h m) ∧
        ¬ orderOf (g⁻¹ * h) ∣ m) ↔
      ∃ (g d : G) (t : ℕ), d ^ t ∈ ⁅closure ({g, d} : Set G), closure ({g, d} : Set G)⁆ ∧
        d ^ t ≠ 1 :=
  QuotientWords.problem5_6

public theorem exercise_support_two_iff :
    ∀ {G : Type*} [Group G] [Finite G], Minimum G 2 ↔ Criterion G :=
  QuotientWords.support_two_iff

public theorem exercise_support_upper :
    ∀ {G : Type*} [Group G] [Finite G],
      (∃ g x : G, g * x ≠ x * g) →
        ∃ s : Multiset G, Obstruction s ∧ supportSize s ≤ 3 :=
  QuotientWords.support_upper

public theorem exercise_support_squarefree :
    ∀ {G : Type*} [Group G] [Finite G],
      (∃ g x : G, g * x ≠ x * g) → (∀ a : G, Squarefree (orderOf a)) →
        (Minimum G 2 ↔ ¬ Group.IsNilpotent G) ∧ (Minimum G 3 ↔ Group.IsNilpotent G) :=
  QuotientWords.support_squarefree

public theorem exercise_support_prime_exponent :
    ∀ {G : Type*} [Group G] [Finite G],
      (∃ g x : G, g * x ≠ x * g) → {p : ℕ} → p.Prime → (∀ x : G, x ^ p = 1) → Minimum G 3 :=
  QuotientWords.support_prime_exponent

public theorem exercise_local_classification :
    ∀ {G : Type*} [Group G] [Finite G],
      Minimum G 2 ↔ ¬ Group.IsNilpotent G ∨
        ∃ (p : ℕ) (_ : p.Prime) (P : Sylow p G), Minimum P 2 :=
  QuotientWords.local_classification
