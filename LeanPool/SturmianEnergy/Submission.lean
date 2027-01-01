/-
Copyright (c) 2026 Christian Rolando. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Rolando
-/
/- Modified for Lean Pool. The upstream source is MIT-licensed.
The original MIT copyright and permission notice is reproduced in LeanPool/SturmianEnergy.lean.
-/
module

public import LeanPool.SturmianEnergy.SanderConjecture
public import LeanPool.SturmianEnergy.Threshold
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open SturmianEnergy

public theorem problem_classification :
    ∀ {s r : ℕ} {p : ℝ} {A : Finset ℕ},
      2 ≤ r → r ≤ s → 2 ≤ p → Admissible s r A →
        ((∀ B, Admissible s r B → H p A ≤ H p B) ↔ A = AStar s r ∨ A = R s (AStar s r)) :=
  SturmianEnergy.theorem_T1

public theorem problem_sharpness :
    ∀ {p : ℝ}, 1 < p → p < 2 → ∀ K : ℕ,
      ∃ k ≥ max 2 K,
        let s := 3 * k
        let r := 3 * k - 2
        let A := Finset.range s \ {k - 1, 2 * k - 1}
        let B := Finset.range s \ {k, 2 * k - 1}
        A = AStar s r ∧ Admissible s r B ∧ H p B < H p A :=
  SturmianEnergy.theorem_T3

public theorem problem_sander_sander_6_1 :
    ∀ {s r : ℕ} (_ : 3 ≤ r) (_ : r < s) {p : ℝ} (_ : 2 ≤ p)
      {A : Finset ℕ} (_ : Admissible s r A)
      (_ : ∀ B : Finset ℕ, Admissible s r B → H p A ≤ H p B)
      {j : ℕ} {vj : List ℕ} (_ : lambdaIter j (deltaVec A) = some vj)
      (_ : ¬ isFramed vj),
      ∀ i < j, ∃ vi, lambdaIter i (deltaVec A) = some vi ∧ isFramed vi :=
  SturmianEnergy.sander_sander_conjecture_6_1
