/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.OrthogonalitySpaces.Commensurable
public import LeanPool.OrthogonalitySpaces.Examples
public import LeanPool.OrthogonalitySpaces.Representation
public import LeanPool.OrthogonalitySpaces.Transposes
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open LeanPool.OrthogonalitySpaces CompleteOrtholattice OrthogonalitySpace

public theorem problem_exists_orderIso_closedSet.{u} :
    ∀ (α : Type u) [CompleteLattice α] [CompleteOrtholattice α],
      ∃ (E : Type u) (S : OrthogonalitySpace E) (Φ : α ≃o S.ClosedSet),
        ∀ x, Φ (orth x) = orth (Φ x) :=
  _root_.LeanPool.OrthogonalitySpaces.exists_orderIso_closedSet

public theorem problem_exists_orderIso_iff.{u, v} :
    ∀ {E : Type u} {α : Type v} [CompleteLattice α] [CompleteOrtholattice α]
      {S : OrthogonalitySpace E} {f : E → α},
      (∃ Φ : S.ClosedSet ≃o α,
          (∀ A, Φ (orth A) = orth (Φ A)) ∧
            ∀ x, Φ (S.principal x) = f x) ↔
        IsOrthEmbedding S f ∧ IsJoinDense f :=
  _root_.LeanPool.OrthogonalitySpaces.exists_orderIso_iff

public theorem problem_generatesBoolean_pair_tfae.{u} :
    ∀ {α : Type u} [CompleteLattice α] [CompleteOrtholattice α] {b c : α} [Nontrivial α],
      b ≤ c →
        List.TFAE [GeneratesBoolean ({b, c} : Set α),
          {x | Generated {b, c} x}.Finite ∧ GeneratesBoolean ({b, c} : Set α) ∧
            ∃ n ∈ ({1, 2, 3} : Finset ℕ), {x | Generated {b, c} x}.ncard = 2 ^ n,
          b ⊔ (orth b ⊓ c) = c ∧ orth c ⊔ (orth (orth c) ⊓ orth b) = orth b,
          orth (b ⊔ c ⊓ orth b) = orth c ∧ orth (c ⊓ orth b ⊔ orth c) = b ∧
            orth (orth c ⊔ b) = c ⊓ orth b] :=
  _root_.LeanPool.OrthogonalitySpaces.generatesBoolean_pair_tfae

public theorem problem_isOrthomodular_tfae.{u} :
    ∀ {α : Type u} [CompleteLattice α] [CompleteOrtholattice α],
      List.TFAE [IsOrthomodular α,
        ∀ b c : α, b ≤ c → GeneratesBoolean ({b, c} : Set α),
        ∀ a b : α, a ≤ orth b → GeneratesBoolean ({a, b} : Set α),
        ∀ (n : ℕ) (a : Fin n → α), (∀ i j, i ≠ j → a i ≤ orth (a j)) →
          GeneratesBoolean (Set.range a)] :=
  _root_.LeanPool.OrthogonalitySpaces.isOrthomodular_tfae

public theorem problem_commensurable_range_iff.{u, v} :
    ∀ {α : Type u} [CompleteLattice α] [CompleteOrtholattice α] {ι : Type v} {e : ι → α},
      (∀ i j, i ≠ j → e i ≤ orth (e j)) → ⨆ i, e i = ⊤ →
        (Commensurable (Set.range e) ↔ ∀ J, orth (partialSup e J) = partialSup e Jᶜ) :=
  _root_.LeanPool.OrthogonalitySpaces.commensurable_range_iff

public theorem problem_exists_transposes_tfae.{u, v} :
    ∀ {E : Type u} {E' : Type v} {S : OrthogonalitySpace E} {S' : OrthogonalitySpace E'}
      (f : E → Set E'),
      List.TFAE [∃ g, Transposes S S' f g,
        ∀ A, S'.closure (relImage f (S.closure A)) = S'.closure (relImage f A),
        ∀ C, S'.closure C = C → S.closure {x | f x ⊆ C} = {x | f x ⊆ C},
        ∀ x', S.closure (orthPreimage S' f x') = orthPreimage S' f x',
        (∀ F : Set S.ClosedSet, closedMap S' f (sSup F) = sSup (closedMap S' f '' F)) ∧
          ∀ x, (closedMap S' f (S.principal x)).val = S'.closure (f x)] :=
  _root_.LeanPool.OrthogonalitySpaces.OrthogonalitySpace.exists_transposes_tfae

public theorem problem_not_isOrthomodular_pathSpace :
    ¬ IsOrthomodular pathSpace.ClosedSet :=
  _root_.LeanPool.OrthogonalitySpaces.OrthogonalitySpace.not_isOrthomodular_pathSpace

public theorem problem_isOrthomodular_pairsSpace : IsOrthomodular pairsSpace.ClosedSet :=
  _root_.LeanPool.OrthogonalitySpaces.OrthogonalitySpace.isOrthomodular_pairsSpace

public theorem problem_not_distrib_pairsSpace :
    ¬ ∀ x y z : pairsSpace.ClosedSet, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z :=
  _root_.LeanPool.OrthogonalitySpaces.OrthogonalitySpace.not_distrib_pairsSpace
