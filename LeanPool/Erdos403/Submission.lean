/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Erdos403.Sharp
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_erdos_403_sharp :
    ∀ {S : Finset ℕ} {m : ℕ}, Erdos403.factSum S = 2 ^ m → m ≤ 7 :=
  _root_.Erdos403.erdos_403_sharp

public theorem problem_erdos_403_finite :
    Set.Finite (α := Finset ℕ) {S | ∃ m, Erdos403.factSum S = 2 ^ m} :=
  _root_.Erdos403.erdos_403_finite
