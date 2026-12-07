/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.DemazureOperatorsLean.StrongExchange
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_strongExchangeProperty :
    ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (l : List B)
      (t : cs.Reflection),
      cs.IsLeftInversion (cs.wordProd l) (↑t : W) →
        Exists fun (k : Fin l.length) ↦
          Eq (HMul.hMul (↑t : W) (cs.wordProd l)) (cs.wordProd (l.eraseIdx (↑k : Nat))) :=
  _root_.CoxeterSystem.strongExchangeProperty
