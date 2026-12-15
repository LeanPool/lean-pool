/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.IrisAlgebra.Algebra.IProp
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_fold_unfold.{u} :
    ∀ (GF : Iris.BundledGFunctors.{u, u, u}) (P : Iris.IProp GF),
      (Iris.IProp.fold GF).f ((Iris.IProp.unfold GF).f P) = P :=
  _root_.Iris.IProp.fold_unfold

public theorem problem_unfold_fold.{u} :
    ∀ (GF : Iris.BundledGFunctors.{u, u, u}) (P : Iris.IPre GF),
      (Iris.IProp.unfold GF).f ((Iris.IProp.fold GF).f P) = P :=
  _root_.Iris.IProp.unfold_fold
