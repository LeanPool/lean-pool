/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.List.Basic

/-! # Associativity from the right-letter case and finite collection

The carrier and operation are parameters. No algebraic instance is assumed.
-/

@[expose] public section

namespace ART

/-- Moving a left multiplier through a finite letter fold uses only the
right-letter associativity law. -/
theorem mul_letter_fold {α β : Type*} (op : α → α → α) (letter : β → α)
    (hletter : ∀ a b x, op (op a b) (letter x) = op a (op b (letter x)))
    (a b : α) (w : List β) :
    w.foldl (fun c x => op c (letter x)) (op a b) =
      op a (w.foldl (fun c x => op c (letter x)) b) := by
  induction w generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [hletter]
    exact ih _

/-- Finite generation by collected letters extends the right-letter law to
all right factors. The proof does not obtain associativity from an instance. -/
theorem associative_of_collected_letters {α β : Type*} (op : α → α → α)
    (one : α) (letter : β → α) (hone : ∀ a, op a one = a)
    (hletter : ∀ a b x, op (op a b) (letter x) = op a (op b (letter x)))
    (hgenerate : ∀ c, ∃ w : List β, w.foldl (fun a x => op a (letter x)) one = c) :
    ∀ a b c, op (op a b) c = op a (op b c) := by
  intro a b c
  obtain ⟨w, rfl⟩ := hgenerate c
  have ha := mul_letter_fold op letter hletter a b w
  have hab := mul_letter_fold op letter hletter (op a b) one w
  have hb := mul_letter_fold op letter hletter b one w
  rw [hone] at hab hb
  rw [← hab, ha, hb]

end ART
