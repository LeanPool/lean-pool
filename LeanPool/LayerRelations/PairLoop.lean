/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.PairRank

/-!
# Repeated pairs in a distinguishing word

The two trajectories of a distinguishing word stay apart at every prefix. Repeating an
unordered pair gives a nonempty return word.
-/

@[expose] public section

namespace LayerCount
open LengthRows

variable {Q A : Type} {step : Q → A → Q} {x y : Q} {q : ℕ}

theorem pair_swap [DecidableEq Q] {a b : Q} (ne : x ≠ y)
    (h : ({x, y} : Finset Q) = {a, b}) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  have hx : x = a ∨ x = b := by
    have : x ∈ ({a, b} : Finset Q) := h ▸ (show x ∈ ({x, y} : Finset Q) by simp)
    simpa using this
  have hy : y = a ∨ y = b := by
    have : y ∈ ({a, b} : Finset Q) := h ▸ (show y ∈ ({x, y} : Finset Q) by simp)
    simpa using this
  rcases hx with l | l <;> rcases hy with r | r
  · exact (ne (l.trans r.symm)).elim
  · exact Or.inl ⟨l.symm, r.symm⟩
  · exact Or.inr ⟨r.symm, l.symm⟩
  · exact (ne (l.trans r.symm)).elim

/-- Number of unordered pairs of distinct letters. -/
def slots (Q : Type) [Fintype Q] : ℕ := (Fintype.card Q).choose 2

/-- This lemma applies to any distinguishing word, without minimizing its length. -/
theorem crossing [Fintype Q] {w : List A} (long : slots Q ≤ w.length)
    (ne : w.foldl step x ≠ w.foldl step y) :
    ∃ i r : ℕ, 0 < r ∧ i + r ≤ slots Q ∧
     let a := (w.take i).foldl step x
     let b := (w.take i).foldl step y
     a ≠ b ∧ Return step a b r := by
  classical
  let f := fun (i : ℕ) (z : Q) => (w.take i).foldl step z
  have off (i : ℕ) : f i x ≠ f i y := by
    intro he
    apply ne
    have eq := congrArg (fun a => (w.drop i).foldl step a) he
    simpa only [f, ← List.foldl_append, List.take_append_drop] using eq
  let t i := ({f i x, f i y} : Finset Q)
  let src := Finset.range (slots Q + 1)
  let dst := Finset.univ.powersetCard 2 (α := Q)
  have more : dst.card < src.card := by
    simp [src, dst, slots]
  have maps : Set.MapsTo t (↑src) (↑dst) :=
    fun i _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (off i)⟩
  obtain ⟨i, hi, j, hj, diff, eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to more maps
  obtain ⟨i, j, lt, bnd, eq⟩ : ∃ i j, i < j ∧ j ≤ slots Q ∧ t i = t j := by
    rcases lt_or_gt_of_ne diff with h | h
    · exact ⟨i, j, h, Nat.le_of_lt_succ (Finset.mem_range.mp hj), eq⟩
    · exact ⟨j, i, h, Nat.le_of_lt_succ (Finset.mem_range.mp hi), eq.symm⟩
  have hlen : i + (j - i) = j := by omega
  refine ⟨i, j - i, by omega, by omega, off i, (w.drop i).take (j - i), ?_, ?_⟩
  · rw [List.length_take, List.length_drop, min_eq_left (by omega)]
  · have h := pair_swap (off i) (a := f j x) (b := f j y) eq
    have split (z : Q) : f j z = ((w.drop i).take (j - i)).foldl step (f i z) := by
      unfold f
      rw [← List.foldl_append, ← List.take_add, hlen]
    rw [split x, split y] at h
    exact h

end LayerCount
