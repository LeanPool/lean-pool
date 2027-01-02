/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.JorgensenInequality.Criterion
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open LeanPool.JorgensenInequality
open scoped MatrixGroups Pointwise OnePoint

public theorem problem_one_le_defect :
    ∀ (K : Subgroup SL(2, ℂ)) [DiscreteTopology K] {A B : SL(2, ℂ)}, A ∈ K → B ∈ K →
      (∀ s : Set (OnePoint ℂ), s.Nonempty → s.encard ≤ 2 →
        (A : GL (Fin 2) ℂ) • s = s → (B : GL (Fin 2) ℂ) • s ≠ s) → 1 ≤ defect A B :=
  one_le_defect

public theorem problem_shimizu :
    ∀ (K : Subgroup SL(2, ℂ)) [DiscreteTopology K] {A B : SL(2, ℂ)}, A ∈ K → B ∈ K →
      (A : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 1; 0, 1] → B 1 0 ≠ 0 → 1 ≤ ‖B 1 0‖ :=
  shimizu

public theorem problem_defect_modular :
    ∀ {A B : SL(2, ℂ)}, (A : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 1; 0, 1] →
      (B : Matrix (Fin 2) (Fin 2) ℂ) = !![0, -1; 1, 0] → defect A B = 1 :=
  defect_modular

public theorem problem_discreteTopology_iff_closure_pair :
    ∀ (Γ : Subgroup SL(2, ℂ)),
      (∀ s : Set (OnePoint ℂ), s.Nonempty → s.encard ≤ 2 →
        ∃ g ∈ Γ, (g : GL (Fin 2) ℂ) • s ≠ s) →
      (DiscreteTopology Γ ↔
        ∀ f ∈ Γ, ∀ g ∈ Γ, DiscreteTopology (Subgroup.closure ({f, g} : Set SL(2, ℂ)))) :=
  discreteTopology_iff_closure_pair
