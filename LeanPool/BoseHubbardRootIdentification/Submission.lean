/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.BoseHubbardRootIdentification.Solution
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_rooted_isomorphism_of_readout_equality.{u} :
    ∀ {V : Type u} [Fintype V] (G G' : SimpleGraph (Option V)),
      G.Connected →
        G'.Connected →
          ∀ (J U : ℝ),
            0 < J →
              0 < U →
                C143Palomar.GlobalReadoutEquality G G' J U →
                  Nonempty.{u + 1} (C143Palomar.RootedIso G G') :=
  _root_.C143Palomar.rooted_isomorphism_of_readout_equality
