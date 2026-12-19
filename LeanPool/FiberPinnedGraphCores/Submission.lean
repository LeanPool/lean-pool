/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FiberPinnedGraphCores.Solution
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open OkrasaRzazewski1906

public theorem problem_productCoreConjecture_false : ¬ ProductCoreConjecture :=
  _root_.OkrasaRzazewski1906.productCoreConjecture_false

public theorem problem_theorem_fiberPinned_counterexample :
    ∀ {V : Type} [Finite V] (M : SimpleGraph V) (_ : V),
      M.Connected →
      ¬ Nonempty ((⊤ : SimpleGraph (Fin 3)) →g M) →
      ¬ Nonempty (M →g (⊤ : SimpleGraph (Fin 3))) →
      ∃ (W : Type) (_ : Finite W) (B : SimpleGraph W),
        Nat.card W ≤ 3 * Nat.card V + 1 ∧
        (⊤ : SimpleGraph (Fin 3)).Connected ∧ B.Connected ∧
        IsCore (⊤ : SimpleGraph (Fin 3)) ∧ IsCore B ∧
        Indecomposable (⊤ : SimpleGraph (Fin 3)) ∧ Indecomposable B ∧
        Incomparable (⊤ : SimpleGraph (Fin 3)) B ∧
        ¬ IsCore (directProd (⊤ : SimpleGraph (Fin 3)) B) :=
  _root_.OkrasaRzazewski1906.theorem_fiberPinned_counterexample

public theorem problem_corollary_grotzsch_counterexample :
    ∃ (W : Type) (_ : Finite W) (B : SimpleGraph W),
      Nat.card (Fin 3) = 3 ∧
      Nat.card W ≤ 34 ∧
      (⊤ : SimpleGraph (Fin 3)).Connected ∧ B.Connected ∧
      IsCore (⊤ : SimpleGraph (Fin 3)) ∧ IsCore B ∧
      Indecomposable (⊤ : SimpleGraph (Fin 3)) ∧ Indecomposable B ∧
      Incomparable (⊤ : SimpleGraph (Fin 3)) B ∧
      ¬ IsCore (directProd (⊤ : SimpleGraph (Fin 3)) B) :=
  _root_.OkrasaRzazewski1906.corollary_grotzsch_counterexample

public theorem problem_indecomposable_of_core_deg_le_three :
    ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      G.Connected →
      ¬ Nonempty (G →g (⊤ : SimpleGraph (Fin 2))) →
      IsCore G →
      ∀ z : V, (G.neighborSet z).ncard ≤ 3 → Indecomposable G :=
  _root_.OkrasaRzazewski1906.indecomposable_of_core_deg_le_three
