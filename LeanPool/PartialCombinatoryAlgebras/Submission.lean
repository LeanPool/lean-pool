/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PartialCombinatoryAlgebras.PartialCombinatoryAlgebra
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_eval_abstr_app.{u, v} :
    ∀ {Γ : Type u} [DecidableEq Γ] {A : Type v}
      [LeanPool.PartialCombinatoryAlgebras.PCA A] (η : Γ → A) (x : Γ)
      (e : LeanPool.PartialCombinatoryAlgebras.PCA.Expr Γ A) (u : Part A) (hu : u ⇓),
      LeanPool.PartialCombinatoryAlgebras.PCA.eval η
            (LeanPool.PartialCombinatoryAlgebras.PCA.abstr x e) ⬝
          u =
        LeanPool.PartialCombinatoryAlgebras.PCA.eval
          (LeanPool.PartialCombinatoryAlgebras.PCA.override x (u.get hu) η) e :=
  _root_.LeanPool.PartialCombinatoryAlgebras.PCA.eval_abstr_app
