/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Order.WellFounded

/-!
# Recursive choices with history-dependent invariants

A stage may depend on every earlier choice. If a valid history can always be
extended, well-founded recursion makes all choices together while retaining
that same history at every later stage. This form keeps the earlier Nyikos
separation sets fixed rather than choosing replacement sets at a limit stage.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

namespace TopologyByExample

/-- Well-founded recursive choice with an invariant depending on the entire earlier history. -/
theorem exists_wellFounded_recursive_choice {α : Type*} [Preorder α] [WellFoundedLT α]
    {β : α → Type*} [∀ a, Nonempty (β a)]
    (P : ∀ a, (∀ b, b < a → β b) → β a → Prop)
    (step : ∀ a h, (∀ b (hb : b < a), P b (fun c hc ↦ h c (hc.trans hb)) (h b hb)) →
      ∃ d, P a h d) : ∃ f : ∀ a, β a, ∀ a, P a (fun b _ ↦ f b) (f a) := by
  classical
  let next (a : α) (h : ∀ b, b < a → β b) : β a :=
    if hd : ∃ d, P a h d then hd.choose else Classical.choice inferInstance
  let f : ∀ a, β a := WellFounded.fix wellFounded_lt next
  have hf (a : α) : f a = next a (fun b _ ↦ f b) := WellFounded.fix_eq _ _ _
  refine ⟨f, ?_⟩
  intro a
  induction a using (wellFounded_lt : WellFounded ((· < ·) : α → α → Prop)).induction with
  | h a ih =>
    have hd : ∃ d, P a (fun b _ ↦ f b) d := step a (fun b _ ↦ f b) ih
    rw [hf a]
    change P a (fun b _ ↦ f b) (if h : ∃ d, P a (fun b _ ↦ f b) d then h.choose else _)
    rw [dite_eq_left hd]
    exact hd.choose_spec

end TopologyByExample
