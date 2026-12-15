/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FiniteRamsey.RamseyLowerBound
public import LeanPool.FiniteRamsey.RamseyNumber
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_arrow.{u, v} :
    ∀ {ι : Type u} {W : ι → Type v} [Finite ι] [∀ (c : ι), Finite.{v + 1} (W c)]
      (H : (c : ι) → SimpleGraph (W c)), ∃ (N : ℕ), SimpleGraph.Arrow (V := Fin N) ⊤ (W := W) H :=
  _root_.SimpleGraph.exists_arrow

public theorem problem_lt_ramseyNumber_of_choose_lt :
    ∀ {n k : ℕ}, k ≤ n → n.choose k * 2 < 2 ^ k.choose 2 → n < SimpleGraph.ramseyNumber ![k, k] :=
  _root_.SimpleGraph.lt_ramseyNumber_of_choose_lt
