/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Brouwer.Brouwer
public import LeanPool.Brouwer.BrouwerProduct
public import LeanPool.Brouwer.Nash
public import LeanPool.Brouwer.Scarf
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_ExistsNashEq.{u_1} :
    ∀ (G : FinGame.{u_1}), ∃ (σ : G.mixedS), FinGame.mixedNashEquilibrium σ :=
  _root_.ExistsNashEq

public theorem problem_Brouwer :
    ∀ {n : ℕ+}
      (f :
        (↑(Brouwer.standardSimplex ℝ (Fin (↑n : ℕ))) : Type) →
          (↑(Brouwer.standardSimplex ℝ (Fin (↑n : ℕ))) : Type)),
      Continuous f → ∃ (x : (↑(Brouwer.standardSimplex ℝ (Fin (↑n : ℕ))) : Type)), f x = x :=
  _root_.Brouwer

public theorem problem_Brouwer_Product.{u_1} :
    ∀ {I : Type u_1} [Inhabited I] [LinearOrder I] (card : I → ℕ+) [Finite I]
      (f : ProductSimplices card → ProductSimplices card),
      Continuous f → ∃ (x : ProductSimplices card), f x = x :=
  _root_.Brouwer_Product

public theorem problem_Scarf.{u_1, u_2} :
    ∀ {T : Type u_1} [Inhabited T] {I : Type u_2} [_IST : IndexedLOrder I T] [DecidableEq I]
      (c : T → I) [Fintype T] [Fintype I] [Inhabited I],
      (IndexedLOrder.colorful c).Nonempty :=
  _root_.IndexedLOrder.Scarf
