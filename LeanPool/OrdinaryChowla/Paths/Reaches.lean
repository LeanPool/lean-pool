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

/-- Propagate a stage-dependent property by either staying at a vertex or traversing an edge. -/
theorem Reaches.propagate (h : Reaches T S n x) {P : ℕ → α → Prop}
    (start : ∀ y ∈ S, P 0 y)
    (stay : ∀ i < n, ∀ y, P i y → P (i + 1) y)
    (step : ∀ i < n, ∀ y z, 0 < T y z → P i y → P (i + 1) z) : P n x := by
  have propagateAt (i : ℕ) (hi : i ≤ n) (y : α) (hy : Reaches T S i y) : P i y := by
    induction i generalizing y with
    | zero => exact start y hy
    | succ i ih =>
      have hi' := Nat.lt_of_succ_le hi
      rcases hy with hy | ⟨z, hz, hzy⟩
      · exact stay i hi' y (ih hi'.le y hy)
      · exact step i hi' z y hzy (ih hi'.le z hz)
  exact propagateAt n le_rfl x h

/-- Join two routes by applying the second propagation rule from the first route's endpoint. -/
theorem Reaches.propagate_join {U : α → α → ℝ} {m : ℕ} {P Q : α → Prop}
    (h : ∃ y, Reaches T S n y ∧ Reaches U {y} m x)
    (first : ∀ y, Reaches T S n y → P y)
    (second : ∀ y, (∀ z ∈ ({y} : Finset α), P z) → Reaches U {y} m x → Q x) : Q x := by
  obtain ⟨y, hy, hx⟩ := h
  exact second y (fun z hz => (mem_singleton.mp hz).symm ▸ first y hy) hx

end Chowla.Paths
