/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! An elementary finite Ramsey bound for symmetric colorings. No
inhabitant of the color type and no condition on diagonal values
are required. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh
open Finset

/-- Finite bound for the symmetric coloring argument with at most k colors. -/
def paletteBound (k n : ℕ) : ℕ := (k + 1) ^ (k * n + 1)

theorem paletteBound_mono {k l : ℕ} (h : k ≤ l) (n : ℕ) :
    paletteBound k n ≤ paletteBound l n := by
  unfold paletteBound
  exact (Nat.pow_le_pow_left (Nat.succ_le_succ h) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_le_succ (Nat.mul_le_mul_right n h)))

theorem paletteBound_mono_size (k : ℕ) {m n : ℕ} (h : m ≤ n) :
    paletteBound k m ≤ paletteBound k n :=
  Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_le_succ (Nat.mul_le_mul_left k h))

variable {α β : Type*}

section
variable [Fintype β]

open Classical in
private theorem palette_fiber (S : Finset α) (f : α → β) (n : ℕ)
    (h : Fintype.card β * n < S.card) :
    ∃ b : β, n < (S.filter fun x => f x = b).card := by
  by_contra! no
  have e := sum_le_sum (s := (univ : Finset β)) (fun b _ => no b)
  rw [sum_card_fiberwise_eq_card_filter S univ f, sum_const, card_univ, Nat.nsmul_eq_mul] at e
  simp only [mem_univ, filter_true] at e
  exact h.not_ge e

private theorem palette_mark (c : α → α → β) (cs : ∀ x y, c x y = c y x)
    (m : ℕ) (S : Finset α) (large : (Fintype.card β + 1) ^ m ≤ S.card) :
    ∃ T ⊆ S, T.card = m ∧ ∃ f : α → β,
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c x y = f x ∨ c x y = f y := by
  classical
  induction m generalizing S with
  | zero => exact ⟨∅, empty_subset _, card_empty, fun x => c x x, by simp⟩
  | succ m ih =>
    have pos : 0 < (Fintype.card β + 1) ^ m := Nat.pow_pos (Nat.succ_pos _)
    rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm _ (Fintype.card β)] at large
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
    have cp : 0 < Fintype.card β := Fintype.card_pos_iff.mpr ⟨c x x⟩
    let r := (Fintype.card β + 1) ^ m
    have rem : Fintype.card β * r ≤ (S.erase x).card := by
      rw [card_erase_of_mem hx]
      unfold r
      omega
    have low : Fintype.card β * (r - 1) < (S.erase x).card :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt pos (Nat.succ_pos 0)) cp) rem
    obtain ⟨b, hb⟩ := palette_fiber (S.erase x) (c x) (r - 1) low
    let L := (S.erase x).filter fun y => c x y = b
    have enough : r ≤ L.card := by unfold L; omega
    obtain ⟨T, sub, count, f, mark⟩ := ih L enough
    have prop (z : α) (hz : z ∈ T) : z ≠ x ∧ z ∈ S ∧ c x z = b := by
      obtain ⟨e, q⟩ := mem_filter.mp (sub hz)
      exact ⟨(mem_erase.mp e).1, (mem_erase.mp e).2, q⟩
    have out : x ∉ T := fun t => (prop x t).1 rfl
    refine ⟨insert x T, insert_subset hx (fun z hz => (prop z hz).2.1), ?_,
      fun z => if z = x then b else f z, ?_⟩
    · rw [card_insert_of_notMem out, count]
    intro u hu v hv ne
    change c u v = (if u = x then b else f u) ∨ c u v = (if v = x then b else f v)
    by_cases e : u = x
    · subst u
      left
      rw [ite_eq_left rfl]
      exact (prop v ((mem_insert.mp hv).resolve_left ne.symm)).2.2
    have tu := (mem_insert.mp hu).resolve_left e
    by_cases g : v = x
    · subst v
      right
      rw [ite_eq_left rfl, cs u x]
      exact (prop u tu).2.2
    rw [ite_eq_right e, ite_eq_right g]
    exact mark u tu v ((mem_insert.mp hv).resolve_left g) ne

end

variable [Fintype α] [Fintype β]

theorem palette_clique (n : ℕ) (c : α → α → β) (cs : ∀ x y, c x y = c y x)
    (h : paletteBound (Fintype.card β) n ≤ Fintype.card α) :
    ∃ b : β, ∃ T : Finset α, T.card = n ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c x y = b := by
  classical
  obtain ⟨T, _, count, f, mark⟩ := palette_mark c cs (Fintype.card β * n + 1) univ
    (by rw [card_univ]; exact h)
  obtain ⟨b, hb⟩ := palette_fiber T f n (by omega)
  obtain ⟨U, sub, size⟩ := exists_subset_card_eq hb.le
  refine ⟨b, U, size, ?_⟩
  intro x hx y hy ne
  obtain ⟨tx, fx⟩ := mem_filter.mp (sub hx)
  obtain ⟨ty, fy⟩ := mem_filter.mp (sub hy)
  exact (mark x tx y ty ne).elim (fun r => r.trans fx) (fun r => r.trans fy)

theorem palette_clique_of_card_le (n k : ℕ) (c : α → α → β)
    (cs : ∀ x y, c x y = c y x) (colors : Fintype.card β ≤ k)
    (h : paletteBound k n ≤ Fintype.card α) :
    ∃ b : β, ∃ T : Finset α, T.card = n ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c x y = b :=
  palette_clique n c cs ((paletteBound_mono colors n).trans h)

end ThreeWeight.General.IntegralWalsh
