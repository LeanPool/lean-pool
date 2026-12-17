/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Paths.Design

/-! # Reachability by walks of bounded length -/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} {T : α → α → ℝ} {S : Finset α} {x y : α} {n : ℕ}

/-- The vertex can be reached in at most n steps along positive entries of T. -/
def Reaches (T : α → α → ℝ) (S : Finset α) : ℕ → α → Prop
  | 0, x => x ∈ S
  | n + 1, x => Reaches T S n x ∨ ∃ y, Reaches T S n y ∧ 0 < T y x

theorem Reaches.more (h : Reaches T S n x) : Reaches T S (n + 1) x := Or.inl h

theorem Reaches.step (h : Reaches T S n x) (he : 0 < T x y) :
    Reaches T S (n + 1) y := Or.inr ⟨x, h, he⟩

theorem Reaches.start (T : α → α → ℝ) (hx : x ∈ S) : Reaches T S 0 x := hx

theorem Reaches.mono (h : Reaches T S n x) {m : ℕ} (hn : n ≤ m) :
    Reaches T S m x := by
  induction hn with
  | refl => exact h
  | step _ ih => exact ih.more

end Chowla.Paths
