/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149PolynomialSignTableInsertionOrder
public import LeanPool.C149.C149PolynomialSignTableExistence

/-! Refinement of polynomial sign tables by inserting an ordered root. -/

@[expose] public section

namespace C149.PolynomialSignTable

open Polynomial

lemma cell_left_iff {k : ℕ} {r : Fin k → ℝ} {j : Fin (k + 1)} {t : ℝ}
    (ht : Cell r j t) (i : Fin k) : r i < t ↔ i.val < j.val := by
  constructor
  · intro hi
    by_contra hij
    exact (ht.2 i (Nat.le_of_not_gt hij)).not_gt hi
  · exact ht.1 i

lemma cell_right_iff {k : ℕ} {r : Fin k → ℝ} {j : Fin (k + 1)} {t : ℝ}
    (ht : Cell r j t) (i : Fin k) : t < r i ↔ j.val ≤ i.val := by
  constructor
  · intro hi
    by_contra hij
    exact (ht.1 i (Nat.lt_of_not_ge hij)).not_gt hi
  · exact ht.2 i

lemma cell_index_eq_of_left_iff {k : ℕ} {r s : Fin k → ℝ}
    {j j' : Fin (k + 1)} {t u : ℝ} (ht : Cell r j t) (hu : Cell s j' u)
    (hleft : ∀ i, r i < t ↔ s i < u) : j = j' := by
  apply Fin.ext
  apply Nat.le_antisymm
  · by_contra h
    have hj : j'.val < j.val := Nat.lt_of_not_ge h
    let i : Fin k := ⟨j'.val, by have := j.isLt; omega⟩
    have hit : r i < t := ht.1 i hj
    have hui : u < s i := hu.2 i (by rfl)
    exact hui.not_gt ((hleft i).mp hit)
  · by_contra h
    have hj : j.val < j'.val := Nat.lt_of_not_ge h
    let i : Fin k := ⟨j.val, by have := j'.isLt; omega⟩
    have hit : t < r i := ht.2 i (by rfl)
    have hui : s i < u := hu.1 i hj
    exact hit.not_gt ((hleft i).mpr hui)

/-- Concrete insertion of paired actual roots, at most one in each base cell.
The cell rule supplies only sign correspondence in the three ordered positions
relative to the possible new root. The finite ordered table is constructed here. -/
theorem paired_insert {k : ℕ} {P Q : List ℝ[X]}
    {r s : Fin k → ℝ} {active : Fin (k + 1) → Prop} {a b : Fin (k + 1) → ℝ}
    (hr : StrictMono r) (hs : StrictMono s)
    (ha : ∀ j, active j → Cell r j (a j))
    (hb : ∀ j, active j → Cell s j (b j))
    (hrootP : ∀ t, HasRoot P t ↔ (∃ i, r i = t) ∨ ∃ j, active j ∧ a j = t)
    (hrootQ : ∀ t, HasRoot Q t ↔ (∃ i, s i = t) ∨ ∃ j, active j ∧ b j = t)
    (hpoint : ∀ i, row P (r i) = row Q (s i))
    (hcell : ∀ j t u, Cell r j t → Cell s j u →
      (active j → ((t < a j ↔ u < b j) ∧ (a j < t ↔ b j < u))) →
      row P t = row Q u) : SameTable P Q := by
  classical
  obtain ⟨n, R, S, hR, hS, hcoverR, hcoverS, hold, hnew⟩ :=
    paired_interleaving hr hs ha hb
  have hPR : ∀ t, HasRoot P t ↔ ∃ i, R i = t :=
    fun t => (hrootP t).trans (hcoverR t).symm
  have hQS : ∀ t, HasRoot Q t ↔ ∃ i, S i = t :=
    fun t => (hrootQ t).trans (hcoverS t).symm
  have hpoints (i : Fin n) : row P (R i) = row Q (S i) := by
    rcases (hcoverR (R i)).mp ⟨i, rfl⟩ with ⟨j, hj⟩ | ⟨j, hj, hjval⟩
    · obtain ⟨l, hlr, hls⟩ := hold j
      have hli : l = i := hR.injective (hlr.trans hj)
      subst l
      rw [hlr, hls]
      exact hpoint j
    · obtain ⟨l, hlr, hls⟩ := hnew j hj
      have hli : l = i := hR.injective (hlr.trans hjval)
      subst l
      rw [hlr, hls]
      exact hcell j (a j) (b j) (ha j hj) (hb j hj) (by intro _; simp)
  have hcells (m : Fin (n + 1)) (t u : ℝ) (ht : Cell R m t) (hu : Cell S m u) :
      row P t = row Q u := by
    have hnrt : ¬ ∃ i, r i = t := by
      rintro ⟨i, hi⟩
      obtain ⟨l, hl, _⟩ := hold i
      exact cell_no_root ht ⟨l, hl.trans hi⟩
    have hnsu : ¬ ∃ i, s i = u := by
      rintro ⟨i, hi⟩
      obtain ⟨l, _, hl⟩ := hold i
      exact cell_no_root hu ⟨l, hl.trans hi⟩
    obtain ⟨j, hj⟩ := (point_or_cell hr t).resolve_left hnrt
    obtain ⟨j', hj'⟩ := (point_or_cell hs u).resolve_left hnsu
    have hleft (i : Fin k) : r i < t ↔ s i < u := by
      obtain ⟨l, hlr, hls⟩ := hold i
      rw [← hlr, ← hls, cell_left_iff ht l, cell_left_iff hu l]
    have hjj' := cell_index_eq_of_left_iff hj hj' hleft
    subst j'
    apply hcell j t u hj hj'
    intro haj
    obtain ⟨l, hla, hlb⟩ := hnew j haj
    constructor
    · rw [← hla, ← hlb, cell_right_iff ht l, cell_right_iff hu l]
    · rw [← hla, ← hlb, cell_left_iff ht l, cell_left_iff hu l]
  let sample (j : Fin (n + 1)) : ℝ := Classical.choose (cell_nonempty hR j)
  have hsample (j : Fin (n + 1)) : Cell R j (sample j) :=
    Classical.choose_spec (cell_nonempty hR j)
  let T : Table := ⟨n, fun i => row P (R i), fun j => row P (sample j)⟩
  refine ⟨T, ⟨R, hR, hPR, fun _ => rfl, ?_⟩, ⟨S, hS, hQS, ?_, ?_⟩⟩
  · intro j t ht
    exact row_eq_on_cell hPR ht (hsample j)
  · intro i
    exact (hpoints i).symm
  · intro j u hu
    exact (hcells j (sample j) u (hsample j) hu).symm


end C149.PolynomialSignTable
