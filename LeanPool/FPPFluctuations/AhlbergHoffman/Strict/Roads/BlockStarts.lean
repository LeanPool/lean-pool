/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Interpolation
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.Order.Int.ConditionallyCompleteOrder
import Mathlib.Order.Monotone.Basic

/-! # Occurrence labels of a two-sided concatenation

Each block has a positive integer length. Its first occurrence is the signed
sum of all block lengths between zero and its index. No artificial edges
are inserted to make the lengths equal.
-/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.Roads

/-- Signed cumulative block length up to block `k`, counted from block zero. -/
def blockStart (l : ℤ → ℕ+) (k : ℤ) : ℤ :=
  if 0 ≤ k then ∑ j ∈ Finset.Ico 0 k, (l j : ℤ)
  else -∑ j ∈ Finset.Ico k 0, (l j : ℤ)

@[simp] theorem blockStart_zero (l : ℤ → ℕ+) : blockStart l 0 = 0 := by
  simp only [blockStart, le_refl, ite_eq_left, Finset.Ico_self, Finset.sum_empty]

theorem blockStart_add_one (l : ℤ → ℕ+) (k : ℤ) :
    blockStart l (k + 1) = blockStart l k + (l k : ℤ) := by
  classical
  by_cases hk : 0 ≤ k
  · simp only [blockStart, ite_eq_left hk, ite_eq_left (show 0 ≤ k + 1 by omega)]
    have he : Finset.Ico 0 (k + 1) = insert k (Finset.Ico 0 k) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [he, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
    omega
  · have hk' : k < 0 := lt_of_not_ge hk
    have he : Finset.Ico k 0 = insert k (Finset.Ico (k + 1) 0) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : k ∉ Finset.Ico (k + 1) 0 := by simp only [Finset.mem_Ico]; omega
    by_cases hk1 : k + 1 = 0
    · rw [hk1, blockStart_zero, blockStart, ite_eq_right hk, he, Finset.sum_insert hnot, hk1]
      simp only [Finset.Ico_self, Finset.sum_empty]
      omega
    · simp only [blockStart, ite_eq_right hk, ite_eq_right (show ¬0 ≤ k + 1 by omega)]
      rw [he, Finset.sum_insert hnot]
      omega

theorem blockStart_strictMono (l : ℤ → ℕ+) : StrictMono (blockStart l) := by
  apply strictMono_int_of_lt_succ
  intro k
  rw [blockStart_add_one]
  have hh : (0 : ℤ) < l k := by exact_mod_cast (l k).pos
  omega

theorem le_blockStart_of_nonneg (l : ℤ → ℕ+) {k : ℤ} (hk : 0 ≤ k) : k ≤ blockStart l k := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  induction n with
  | zero => simp only [Nat.cast_zero, blockStart_zero, le_refl]
  | succ n ih =>
    rw [Nat.cast_succ, blockStart_add_one]
    have hp : (1 : ℤ) ≤ l (n : ℤ) := by exact_mod_cast (l (n : ℤ)).pos
    omega

theorem blockStart_le_of_nonpos (l : ℤ → ℕ+) {k : ℤ} (hk : k ≤ 0) : blockStart l k ≤ k := by
  have hp : ∀ n : ℕ, blockStart l (-(n : ℤ)) ≤ -(n : ℤ) := by
    intro n
    induction n with
    | zero => simp only [Nat.cast_zero, neg_zero, blockStart_zero, le_refl]
    | succ n ih =>
      have he := blockStart_add_one l (-(n + 1 : ℕ))
      have hlen : (1 : ℤ) ≤ l (-(n + 1 : ℕ)) := by exact_mod_cast (l (-(n + 1 : ℕ))).pos
      have hi : (-(n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; omega
      rw [hi] at he
      push_cast at he hlen ⊢
      omega
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hk)
  have he : k = -(n : ℤ) := by omega
  simpa only [he] using hp n

theorem exists_blockStart_le (l : ℤ → ℕ+) (i : ℤ) : ∃ k, blockStart l k ≤ i := by
  refine ⟨min i 0, (blockStart_le_of_nonpos l (min_le_right _ _)).trans (min_le_left _ _)⟩

theorem bddAbove_blockStart_le (l : ℤ → ℕ+) (i : ℤ) : BddAbove {k | blockStart l k ≤ i} := by
  refine ⟨max i 0, fun k hk => ?_⟩
  by_cases hk0 : 0 ≤ k
  · exact ((le_blockStart_of_nonneg l hk0).trans hk).trans (le_max_left _ _)
  · exact (le_of_not_ge hk0).trans (le_max_right _ _)

/-- Index of the last block whose start is at or before the given position. -/
def blockIndex (l : ℤ → ℕ+) (i : ℤ) : ℤ := sSup {k | blockStart l k ≤ i}

theorem blockStart_blockIndex_le (l : ℤ → ℕ+) (i : ℤ) :
    blockStart l (blockIndex l i) ≤ i := by
  change sSup {k : ℤ | blockStart l k ≤ i} ∈ {k : ℤ | blockStart l k ≤ i}
  exact Int.csSup_mem (s := {k : ℤ | blockStart l k ≤ i})
    (exists_blockStart_le l i) (bddAbove_blockStart_le l i)

theorem lt_blockStart_blockIndex_add_one (l : ℤ → ℕ+) (i : ℤ) :
    i < blockStart l (blockIndex l i + 1) := by
  by_contra hh
  have he := le_csSup (bddAbove_blockStart_le l i) (le_of_not_gt hh)
  change blockIndex l i + 1 ≤ blockIndex l i at he
  omega

theorem blockIndex_eq_iff (l : ℤ → ℕ+) (i k : ℤ) :
    blockIndex l i = k ↔ blockStart l k ≤ i ∧ i < blockStart l (k + 1) := by
  constructor
  · rintro rfl
    exact ⟨blockStart_blockIndex_le l i, lt_blockStart_blockIndex_add_one l i⟩
  · rintro ⟨hl, hr⟩
    apply le_antisymm
    · have hh := lt_of_le_of_lt (blockStart_blockIndex_le l i) hr
      have hk := (blockStart_strictMono l).lt_iff_lt.mp hh
      omega
    · exact le_csSup (bddAbove_blockStart_le l i) hl

@[simp] theorem blockIndex_start (l : ℤ → ℕ+) (k : ℤ) : blockIndex l (blockStart l k) = k :=
  (blockIndex_eq_iff l _ _).2 ⟨le_rfl, blockStart_strictMono l (by omega)⟩

theorem blockOffset_bounds (l : ℤ → ℕ+) (i : ℤ) :
    0 ≤ i - blockStart l (blockIndex l i) ∧
      i - blockStart l (blockIndex l i) < (l (blockIndex l i) : ℤ) := by
  have hl := blockStart_blockIndex_le l i
  have hr := lt_blockStart_blockIndex_add_one l i
  rw [blockStart_add_one] at hr
  omega

theorem blockStart_reindex {l l' : ℤ → ℕ+} (k : ℤ)
    (hl : ∀ j, l (j + k) = l' j) (j : ℤ) :
    blockStart l (j + k) = blockStart l' j + blockStart l k := by
  induction j using Int.induction_on with
  | zero => simp only [zero_add, blockStart_zero]
  | succ j ih =>
    rw [show j + 1 + k = (j + k) + 1 by omega, blockStart_add_one,
      blockStart_add_one, ih, hl]
    omega
  | pred j ih =>
    have h1 := blockStart_add_one l (-(j : ℤ) - 1 + k)
    have h2 := blockStart_add_one l' (-(j : ℤ) - 1)
    rw [show -(j : ℤ) - 1 + k + 1 = -(j : ℤ) + k by omega, hl] at h1
    rw [show -(j : ℤ) - 1 + 1 = -(j : ℤ) by omega] at h2
    omega

theorem blockIndex_reindex {l l' : ℤ → ℕ+} (k : ℤ)
    (hl : ∀ j, l (j + k) = l' j) (i : ℤ) :
    blockIndex l (i + blockStart l k) = blockIndex l' i + k := by
  apply (blockIndex_eq_iff l _ _).2
  rw [blockStart_reindex k hl,
    show blockIndex l' i + k + 1 = (blockIndex l' i + 1) + k by omega,
    blockStart_reindex k hl]
  constructor
  · exact add_le_add (blockStart_blockIndex_le l' i) le_rfl
  · exact add_lt_add_of_lt_of_le (lt_blockStart_blockIndex_add_one l' i) le_rfl

end AhlbergHoffman.Strict.Roads
