/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.InfiniteConnesRigidity.FactorAndRigidity
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open ConnesRigidity

public theorem
  problem_exists_infinite_pairwise_nonisomorphic_propertyT_icc_groups_with_isomorphic_factors :
    ∃ (Λ : ConnesRigidity.CountableDiscreteGroup.{0}) (Γ :
      ℕ → ConnesRigidity.CountableDiscreteGroup.{0}),
      Group.FG Λ.Carrier ∧
        (∀ (n : ℕ), Group.FG (Γ n).Carrier) ∧
          ConnesRigidity.IsICC Λ ∧
            (∀ (n : ℕ), ConnesRigidity.IsICC (Γ n)) ∧
              ConnesRigidity.HasKazhdanPropertyT Λ ∧
                (∀ (n : ℕ), ConnesRigidity.HasKazhdanPropertyT (Γ n)) ∧
                  (∀ (n : ℕ), ConnesRigidity.TracialGroupFactorsIsomorphic (Γ n) Λ) ∧
                    (∀ (m n : ℕ),
                        ConnesRigidity.TracialGroupFactorsIsomorphic (Γ m) (Γ n)) ∧
                      (∀ ⦃m n : ℕ⦄, m ≠ n → ¬ConnesRigidity.GroupsIsomorphic (Γ m) (Γ n)) ∧
                        ∀ (n : ℕ), ¬ConnesRigidity.GroupsIsomorphic Λ (Γ n) :=
  exists_infinite_pairwise_nonisomorphic_propertyT_icc_groups_with_isomorphic_factors
