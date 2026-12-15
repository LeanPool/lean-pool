/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.InfinitaryLogic.Scott.RefinementCount
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_scottSentence_characterizes.{u, v, w} :
    ∀ {L : FirstOrder.Language.{u, v}} [L.IsRelational]
      [Countable.{v + 1} ((l : ℕ) × L.Relations l)] (M : Type w)
      [L.Structure M] [Countable M] (N : Type w) [L.Structure N]
      [Countable N],
      FirstOrder.Language.Formulaω.realizeAsSentence.{u, v, w} (L := L)
          (FirstOrder.Language.scottSentence M) N ↔
        Nonempty.{w + 1} (L.Equiv M N) :=
  _root_.FirstOrder.Language.scottSentence_characterizes
