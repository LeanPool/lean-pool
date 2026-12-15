/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CircularArcChoosability.ChromaticNumber
public import LeanPool.CircularArcChoosability.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_isKChoosable_of_colorable.{u_1} :
    ∀ {V : Type u_1} [Finite V] (G : SimpleGraph V),
      CircularArcChoosability.IsCircularArcGraph G →
        ∀ (k : ℕ), G.Colorable k → CircularArcChoosability.IsKChoosable G k :=
  _root_.CircularArcChoosability.isKChoosable_of_colorable

public theorem problem_tao_theorem_1_1.{u_1} :
    ∀ {V : Type u_1} [Finite V] (G : SimpleGraph V),
      CircularArcChoosability.IsCAGraph G →
        G.chromaticNumber = (↑(CircularArcChoosability.chiL G) : ℕ∞) :=
  _root_.CircularArcChoosability.tao_theorem_1_1
