/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PumpingCfg.Pumping
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_pumping :
    ∀ {T : Type} {L : Language T},
      L.IsContextFree →
        ∃ (p : ℕ),
          ∀ w ∈ L,
            w.length ≥ p →
              ∃ (u : List T) (v : List T) (x : List T) (y : List T) (z : List T),
                w = u ++ v ++ x ++ y ++ z ∧
                  (v ++ y).length > 0 ∧
                    (v ++ x ++ y).length ≤ p ∧
                      ∀ (i : ℕ), u ++ v ^+^ i ++ x ++ y ^+^ i ++ z ∈ L :=
  _root_.Language.IsContextFree.pumping

public theorem problem_pumping_2.{uT, u_1} :
    ∀ {T : Type uT} {g : ChomskyNormalFormGrammar.{uT, u_1} T} [DecidableEq g.NT]
      {w : List T},
      w ∈ g.language →
        w.length ≥ 2 ^ g.generators.card →
          ∃ (u : List T) (v : List T) (x : List T) (y : List T) (z : List T),
            w = u ++ v ++ x ++ y ++ z ∧
              (v ++ y).length > 0 ∧
                (v ++ x ++ y).length ≤ 2 ^ g.generators.card ∧
                  ∀ (i : ℕ), u ++ v ^+^ i ++ x ++ y ^+^ i ++ z ∈ g.language :=
  _root_.ChomskyNormalFormGrammar.pumping
