/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
/- Modified for Lean Pool.
The port adapts the upstream source to the pinned dependencies and repository layout.
-/

module

public import LeanPool.OQP34.Results
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open QuantumCorrelations

public theorem problem_theorem_A :
    ∀ (C : Set (Table (fun _ : Fin 2 => Fin 3) (fun _ : Fin 2 => Fin 3)))
      (_ : Cq _ _ ⊆ C) (_ : C ⊆ Cqc _ _), ¬IsSemialgebraicTables C :=
  QuantumCorrelations.theorem_A

public theorem problem_theorem_A_closure :
    ¬IsSemialgebraicTables (Cqa (fun _ : Fin 2 => Fin 3) (fun _ : Fin 2 => Fin 3)) :=
  QuantumCorrelations.theorem_A_closure

public theorem problem_theorem_B :
    ∀ {m : ℕ} {X A : Fin (m + 2) → Type*}
      [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)]
      {i j : Fin (m + 2)} (_ : i ≠ j)
      (_ : 3 ≤ Fintype.card (X i)) (_ : 3 ≤ Fintype.card (X j))
      (_ : 3 ≤ Fintype.card (A i)) (_ : 3 ≤ Fintype.card (A j))
      (C : Set (Table X A)) (_ : Cq X A ⊆ C) (_ : C ⊆ Cqc X A), ¬IsSemialgebraicTables C :=
  QuantumCorrelations.theorem_B

public theorem problem_theorem_B_closure :
    ∀ {m : ℕ} {X A : Fin (m + 2) → Type}
      [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)]
      {i j : Fin (m + 2)} (_ : i ≠ j)
      (_ : 3 ≤ Fintype.card (X i)) (_ : 3 ≤ Fintype.card (X j))
      (_ : 3 ≤ Fintype.card (A i)) (_ : 3 ≤ Fintype.card (A j)), ¬IsSemialgebraicTables (Cqa X A) :=
  QuantumCorrelations.theorem_B_closure
