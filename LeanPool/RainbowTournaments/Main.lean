/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Lean Pool port: adapted the endpoints from Lane4LadderDisproof.lean and Solution.lean.
module

public import LeanPool.RainbowTournaments.Connectivity
public import LeanPool.RainbowTournaments.Obstruction

/-! # Counterexamples to the rainbow-connectivity conjecture -/

@[expose] public section

namespace RainbowTournaments

/-- A strongly rainbow-connected tournament family without a Hamilton transversal exists at
every order at least seven. -/
theorem counterexample (n : ℕ) (hn : 7 ≤ n) :
    ∃ T : Fin n → Fin n → Fin n → Prop,
      (∀ i : Fin n, IsTournament (T i)) ∧
      IsStronglyRainbowConnected T ∧ ¬ HasRainbowHamiltonCycle T :=
  ⟨ladderRel, ladderRel_isTournament, ladderRel_src hn, ladderRel_not_rhc hn⟩

/-- The eventual Hamilton-transversal conjecture of Chakraborti, Kim, Lee, and Seo is false. -/
theorem not_conjecture : ¬ StronglyRainbowConnectedConjecture :=
  not_stronglyRainbowConnectedConjecture_of_ge 7 counterexample

end RainbowTournaments

end
