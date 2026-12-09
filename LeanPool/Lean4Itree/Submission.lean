/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Lean4Itree.ITree.Basic
public import LeanPool.Lean4Itree.Paco.PacoDefs
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_ieq_iff_eq.{u1, v, u2} :
    ∀ {ε : Type u1 → Type v} {ρ : Type u2} (t1 t2 : Lean4Itree.ITree ε ρ),
      t1.IEq t2 ↔ t1 = t2 :=
  _root_.Lean4Itree.ITree.ieq_iff_eq

public theorem problem_plfp_acc.{u_1} :
    ∀ {α : Type u_1} [Lean.Order.CompleteLattice α] {f : α → α}
      (hm : Lean.Order.monotone f) (l r : α),
      (∀ (φ : α),
          Lean.Order.PartialOrder.rel φ r →
            Lean.Order.PartialOrder.rel φ l →
              Lean.Order.PartialOrder.rel (Lean4Itree.plfp f (hm := hm) φ) l) →
        Lean.Order.PartialOrder.rel (Lean4Itree.plfp f (hm := hm) r) l :=
  _root_.Lean4Itree.plfp_acc
