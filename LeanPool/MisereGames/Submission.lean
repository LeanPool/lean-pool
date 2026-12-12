/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.MisereGames.Misere.Comparison
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_of_universe.{u} :
    ∀ {G : Type (u + 1)} [MisereGames.Form G] {IsAmbient A : G → Prop}
      [MisereGames.Form.Ambient IsAmbient] [MisereGames.Universe IsAmbient A],
      ∀ (g h : G), IsAmbient g → IsAmbient h →
        (g ≥m A h ↔ MisereGames.Form.Promain.Test A g h) :=
  _root_.MisereGames.Form.Promain.of_universe
