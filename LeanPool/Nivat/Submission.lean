/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Nivat.Main
public import LeanPool.Nivat.Statement
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_nivat.{u_1} :
    ∀ {A : Type u_1} [Finite A] (c : Nivat.Configuration A) (m n : ℕ),
      0 < m →
        0 < n →
          Nivat.complexity c (Nivat.rectangle m n) ≤ m * n →
            ∃ (h : Nivat.Lattice), h ≠ 0 ∧ ∀ (z : Nivat.Lattice), c (z + h) = c z :=
  _root_.Nivat.nivat

public theorem problem_nivat_2.{u} :
    ∀ {A : Type u} [Finite A] (c : ℤ × ℤ → A),
      (∃ (m : ℕ) (n : ℕ),
          0 < m ∧
            0 < n ∧
              Set.ncard.{u} (α :=
                  ↥((Finset.Ico 0 (↑m : ℤ)).product (Finset.Ico 0 (↑n : ℤ))) → A)
                  (Set.range
                    fun (t : ℤ × ℤ)
                      (z : ↥((Finset.Ico 0 (↑m : ℤ)).product (Finset.Ico 0 (↑n : ℤ)))) ↦
                    c ((↑z : ℤ × ℤ) + t)) ≤
                m * n) →
        ∃ (h : ℤ × ℤ), h ≠ (0, 0) ∧ ∀ (z : ℤ × ℤ), c (z + h) = c z :=
  _root_.NivatSubmission.nivat
