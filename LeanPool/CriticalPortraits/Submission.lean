/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CriticalPortraits.Census
public import LeanPool.CriticalPortraits.CycleLemma
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_card_portraits :
    ∀ {d m : ℕ},
      0 < d →
        0 < m →
          Fintype.card
              { P : Finset (Finset (ZMod (d * m))) // CriticalPortraits.Portrait d m P } =
            (d * m).choose (d - 1) / d :=
  _root_.CriticalPortraits.card_portraits

public theorem problem_cycle_lemma :
    ∀ {n : ℕ} (a : ℕ → ℤ),
      0 < n →
        (∀ (k : ℕ), a (k + n) = a k) →
          CriticalPortraits.Cycle.Q a n = 1 → ∃! i : ℕ, i < n ∧ CriticalPortraits.Cycle.Good
            n a i :=
  _root_.CriticalPortraits.Cycle.cycle_lemma
