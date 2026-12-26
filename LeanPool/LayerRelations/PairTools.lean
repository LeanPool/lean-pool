/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Basic

/-!
# Counting binary output profiles

Evaluate binary outputs after words of a fixed length. A strict refinement increases the
number of distinct profiles.
-/

/- Reused parts of the MIT-licensed EdgeRows and Counting modules from
   the author's T18 development. No special-edge hypothesis is used. -/

@[expose] public section

namespace LengthRows
variable {Q A : Type}

/-- Read a word from an arbitrary state of a deterministic binary-output machine. -/
def eval (step : Q → A → Q) (o : Q → Bool) (x : Q) (w : List A) : Bool :=
  o (w.foldl step x)

/-- Equality for every suffix of length exactly n. -/
def Same (step : Q → A → Q) (o : Q → Bool) (n : ℕ) (x y : Q) : Prop :=
  ∀ w : List A, w.length = n → eval step o x w = eval step o y w

variable {X Y Z : Type} [Fintype X]

/-- The number of distinct values on a fixed finite domain. -/
noncomputable def count (f : X → Y) : ℕ := by
  classical
  exact (Finset.univ.image f).card

theorem count_le (f : X → Y) : count f ≤ Fintype.card X := by
  classical
  exact Finset.card_image_le

theorem count_pos [Nonempty X] (f : X → Y) : 0 < count f := by
  classical
  exact Finset.card_pos.mpr (Finset.univ_nonempty.image f)

/-- Splitting even one class adds a value, provided old distinctions persist. -/
theorem count_split (f : X → Y) (g : X → Z)
    (fine : ∀ x y, g x = g y → f x = f y)
    (split : ∃ x y, f x = f y ∧ g x ≠ g y) : count f < count g := by
  classical
  obtain ⟨a, b, eq, ne⟩ := split
  let p : Z → Y := fun z => if h : ∃ x, g x = z then f h.choose else f a
  have hp (x : X) : p (g x) = f x := by
    have h : ∃ y, g y = g x := ⟨x, rfl⟩
    simp only [p, dite_eq_left h]
    exact fine _ _ h.choose_spec
  have hfg : p ∘ g = f := funext hp
  have lt : ((Finset.univ.image g).image p).card < (Finset.univ.image g).card := by
    apply lt_of_le_of_ne Finset.card_image_le
    intro heq
    apply ne
    exact Finset.card_image_iff.mp heq
      (Finset.mem_image_of_mem g (Finset.mem_univ a))
      (Finset.mem_image_of_mem g (Finset.mem_univ b)) (by rw [hp, hp, eq])
  rw [Finset.image_image, hfg] at lt
  exact lt

/-- Once splitting stops it cannot resume. With at most m-1 classes,
    the first stationary step has index at most m - 2. -/
theorem stationary {m : ℕ} (p : ℕ → Prop) (rank : ℕ → ℕ)
    (pos : 0 < rank 0) (less : ∀ n, rank n < m)
    (inc : ∀ n, ¬ p n → rank n < rank (n + 1))
    (persists : ∀ i j, p i → i ≤ j → p j) : p (m - 2) := by
  by_contra bad
  have low (n : ℕ) (hn : n ≤ m - 2 + 1) : n < rank n := by
    induction n with
    | zero => exact pos
    | succ i ih =>
      have h := inc i (fun a => bad (persists _ _ a (by omega)))
      have u := ih (by omega)
      omega
  have := low _ (le_refl _)
  have := less (m - 2 + 1)
  omega

end LengthRows
