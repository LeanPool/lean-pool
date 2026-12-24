/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.RainbowTournaments.Main
meta import LeanPoolLinters.Challenge

/-! # Counterexamples to the rainbow-connectivity conjecture for tournaments -/

challenge_pair

open RainbowTournaments

public theorem problem_counterexample :
    ∀ (n : ℕ), 7 ≤ n →
      ∃ T : Fin n → Fin n → Fin n → Prop,
        (∀ i : Fin n, IsTournament (T i)) ∧
        IsStronglyRainbowConnected T ∧ ¬ HasRainbowHamiltonCycle T :=
  counterexample

public theorem problem_not_conjecture :
    ¬ StronglyRainbowConnectedConjecture :=
  not_conjecture
