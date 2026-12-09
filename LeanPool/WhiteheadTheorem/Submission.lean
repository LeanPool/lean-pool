/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.WhiteheadTheorem.Basic
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_WhiteheadTheorem.{u} :
    ∀ (X Y : CWComplex.{u}) (f : X.toTopCat ⟶ Y.toTopCat),
      IsWeakHomotopyEquiv (TopCat.Hom.hom f) → IsHomotopyEquiv (TopCat.Hom.hom f) :=
  _root_.WhiteheadTheorem
