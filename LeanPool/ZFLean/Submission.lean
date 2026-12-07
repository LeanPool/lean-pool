/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ZFLean.Integers
public import LeanPool.ZFLean.Isomorphisms
public import LeanPool.ZFLean.Naturals
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_isIso_of_biembedding.{u_1} :
    ∀ {E F f g : ZFSet.{u_1}} {hf : E.IsFunc F f},
      f.IsInjective hf → ∀ {hg : F.IsFunc E g}, g.IsInjective hg → E ≅ᶻ F :=
  _root_.ZFSet.isIso_of_biembedding

public theorem problem_induction.{u_1} :
    ∀ {P : ZFSet.ZFNat.{u_1} → Prop} (n : ZFSet.ZFNat.{u_1}),
      P 0 → (∀ (n : ZFSet.ZFNat.{u_1}), P n → P n.succ) → P n :=
  _root_.ZFSet.ZFNat.induction

public theorem problem_induction_2.{u_1} :
    ∀ {P : ZFSet.ZFInt.{u_1} → Prop} (n : ZFSet.ZFInt.{u_1}),
      P 0 →
        (∀ (k : ZFSet.ZFInt.{u_1}), P k → P (k + 1)) →
          (∀ (k : ZFSet.ZFInt.{u_1}), P k → P (k - 1)) → P n :=
  _root_.ZFSet.ZFInt.induction
