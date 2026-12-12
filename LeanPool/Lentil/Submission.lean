/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Lentil.Rules.Basic
public import LeanPool.Lentil.Rules.WF
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_always_induction.{u} :
    ∀ {σ : Type u} (p : TLA.pred σ), (□p) =tla= (p ∧ □(p → ◯p)) :=
  _root_.TLA.always_induction

public theorem problem_wf1.{u} :
    ∀ {σ : Type u} (p q : TLA.pred σ) (next a : TLA.action σ),
      ((p ∧ ⟨ next ⟩ ⇒ ◯p ∨ ◯q) ∧
            (p ∧ ⟨ next ⟩ ∧ ⟨ a ⟩ ⇒ ◯q) ∧ (p ⇒ Enabled a ∨ q) ∧ □⟨ next ⟩ ∧ 𝒲ℱ a) |-tla-
        (p ↝ q) :=
  _root_.TLA.wf1
