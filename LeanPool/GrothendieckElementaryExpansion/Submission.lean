/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.GrothendieckElementaryExpansion.ElementaryExpansion
meta import LeanPoolLinters.Challenge

/-! # Main theorem statement -/

challenge_pair

open CategoryTheory CategoryTheory.Limits _root_.OAI.Grothendieck

public theorem problem_elementary_expansion.{v} :
    ∀ (C : GlobularTheory.{v}) (hC : C.IsCoherator)
      (X : C.Model) (_ : X.IsCellular) (n : ℕ)
      (a : GlobularTheory.Model.disk C n ⟶ X)
      (Y : C.Model) (i : X ⟶ Y)
      (b : GlobularTheory.Model.disk C (n + 1) ⟶ Y),
      IsPushout a (GlobularTheory.Model.J C n) i b →
      GlobularTheory.Model.WeakEquivalence hC i :=
  _root_.OAI.Grothendieck.elementary_expansion
