/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Defs
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtrema

/-!
# The min-plus recursion for Brownian last passage (packet PK4d, step T2)

`rbmPosition W X0 s (n + 1)` obeys the reflection recursion driven by the rows `−W (n + 1)`:
displacement at most the row increment, ordering, and the decomposition of an optimal path at its
last jump. These are deterministic statements about continuous rows.
-/

public section

open Set

namespace KPZIdentification.RBM.TasepToRbm

open KPZIdentification.RBM.TasepLimit PathLaws.DL

private abbrev rowsFrom (W : ℤ → C(ℝ, ℝ)) (ℓ k : ℕ) : RowProfiles k := fun j => W ((ℓ : ℤ) + j)

private theorem rbmLastPassage_le_of_mem (W : ℤ → C(ℝ, ℝ)) {s : ℝ} (hs : 0 ≤ s) (ℓ k : ℕ)
    {u : Fin k → ℝ} (hu : u ∈ jumpSimplex k ⟨(0, s), hs⟩) :
    W ((ℓ : ℤ) + k) s - W ℓ 0 -
        ∑ j : Fin k, (W ((ℓ : ℤ) + (j + 1 : ℕ)) (u j) - W ((ℓ : ℤ) + (j : ℕ)) (u j)) ≤
      lastPassage (rowsFrom W ℓ k) ⟨(0, s), hs⟩ := by
  obtain ⟨hne, hc, hba, hbb⟩ := gapSum_range_compact_bounded_ordinary (rowsFrom W ℓ k) ⟨(0, s), hs⟩
  rw [lastPassage_eq_endpoints_sub_sInf_gapSum_ordinary]
  have h := csInf_le hbb (mem_range_self (⟨u, hu⟩ : jumpSimplex k ⟨(0, s), hs⟩))
  have h' : gapSum (rowsFrom W ℓ k) (⟨u, hu⟩ : jumpSimplex k ⟨(0, s), hs⟩) =
      ∑ j : Fin k, (W ((ℓ : ℤ) + (j + 1 : ℕ)) (u j) - W ((ℓ : ℤ) + (j : ℕ)) (u j)) := by
    simp [gapSum, gap, rowsFrom]
  rw [h'] at h
  simp only [rowsFrom, Fin.val_last, Fin.val_zero, Nat.cast_zero, add_zero]
  linarith

private theorem exists_mem_rbmLastPassage_eq (W : ℤ → C(ℝ, ℝ)) {s : ℝ} (hs : 0 ≤ s) (ℓ k : ℕ) :
    ∃ u ∈ jumpSimplex k ⟨(0, s), hs⟩,
      lastPassage (rowsFrom W ℓ k) ⟨(0, s), hs⟩ = W ((ℓ : ℤ) + k) s - W ℓ 0 -
        ∑ j : Fin k, (W ((ℓ : ℤ) + (j + 1 : ℕ)) (u j) - W ((ℓ : ℤ) + (j : ℕ)) (u j)) := by
  obtain ⟨hne, hc, hba, hbb⟩ := gapSum_range_compact_bounded_ordinary (rowsFrom W ℓ k) ⟨(0, s), hs⟩
  obtain ⟨⟨u, hu⟩, h⟩ := hc.sInf_mem hne
  refine ⟨u, hu, ?_⟩
  rw [lastPassage_eq_endpoints_sub_sInf_gapSum_ordinary, ← h]
  simp [gapSum, gap, rowsFrom]

private theorem rbmLastPassage_eq_rows (W : ℤ → C(ℝ, ℝ)) {s : ℝ} (hs : 0 ≤ s) {ℓ n k : ℕ}
    (h : n - ℓ = k) :
    rbmLastPassage W hs ℓ n = lastPassage (rowsFrom W ℓ k) ⟨(0, s), hs⟩ := by
  subst h
  rfl

private theorem lastPassage_extend (W : ℤ → C(ℝ, ℝ)) {s s' : ℝ} (hs : 0 ≤ s) (hss : s ≤ s')
    (ℓ k : ℕ) :
    lastPassage (rowsFrom W ℓ k) ⟨(0, s), hs⟩ + (W ((ℓ : ℤ) + k) s' - W ((ℓ : ℤ) + k) s) ≤
      lastPassage (rowsFrom W ℓ k) ⟨(0, s'), hs.trans hss⟩ := by
  obtain ⟨u, hu, h⟩ := exists_mem_rbmLastPassage_eq W hs ℓ k
  have h' := rbmLastPassage_le_of_mem W (hs.trans hss) ℓ k (u := u)
    ⟨⟨hu.1.1, fun i => (hu.1.2 i).trans hss⟩, hu.2⟩
  linarith

private theorem lastPassage_jump (W : ℤ → C(ℝ, ℝ)) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s)
    (ℓ k : ℕ) :
    lastPassage (rowsFrom W ℓ k) ⟨(0, r), hr⟩ +
        (W ((ℓ : ℤ) + (k + 1 : ℕ)) s - W ((ℓ : ℤ) + (k + 1 : ℕ)) r) ≤
      lastPassage (rowsFrom W ℓ (k + 1)) ⟨(0, s), hr.trans hrs⟩ := by
  obtain ⟨u, hu, h⟩ := exists_mem_rbmLastPassage_eq W hr ℓ k
  have hmem : (Fin.snoc u r : Fin (k + 1) → ℝ) ∈ jumpSimplex (k + 1) ⟨(0, s), hr.trans hrs⟩ := by
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun i j hij => ?_⟩
    · induction i using Fin.lastCases with
      | last => simpa using hr
      | cast i => simpa using hu.1.1 i
    · induction i using Fin.lastCases with
      | last => simpa using hrs
      | cast i => simpa using (hu.1.2 i).trans hrs
    · induction j using Fin.lastCases with
      | last =>
        induction i using Fin.lastCases with
        | last => exact le_rfl
        | cast i => simpa using hu.1.2 i
      | cast j =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (not_le.mpr (Fin.castSucc_lt_last j))
        | cast i => simpa using hu.2 (Fin.castSucc_le_castSucc_iff.mp hij)
  have h' := rbmLastPassage_le_of_mem W (hr.trans hrs) ℓ (k + 1) hmem
  rw [Fin.sum_univ_castSucc] at h'
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last] at h'
  linarith

private theorem exists_lastPassage_jump (W : ℤ → C(ℝ, ℝ)) {s : ℝ} (hs : 0 ≤ s) (ℓ k : ℕ) :
    ∃ (r : ℝ) (hr : 0 ≤ r), r ≤ s ∧
      lastPassage (rowsFrom W ℓ (k + 1)) ⟨(0, s), hs⟩ ≤
        lastPassage (rowsFrom W ℓ k) ⟨(0, r), hr⟩ +
          (W ((ℓ : ℤ) + (k + 1 : ℕ)) s - W ((ℓ : ℤ) + (k + 1 : ℕ)) r) := by
  obtain ⟨u, hu, h⟩ := exists_mem_rbmLastPassage_eq W hs ℓ (k + 1)
  refine ⟨u (Fin.last k), hu.1.1 _, hu.1.2 _, ?_⟩
  have h' := rbmLastPassage_le_of_mem W (hu.1.1 (Fin.last k)) ℓ k
    (u := fun i => u i.castSucc)
    ⟨⟨fun i => hu.1.1 _, fun i => hu.2 (Fin.le_last _)⟩,
      fun i j hij => hu.2 (Fin.castSucc_le_castSucc_iff.mpr hij)⟩
  rw [Fin.sum_univ_castSucc] at h
  simp only [Fin.val_castSucc, Fin.val_last] at h
  linarith

private theorem lastPassage_single (W : ℤ → C(ℝ, ℝ)) {s : ℝ} (hs : 0 ≤ s) (ℓ : ℕ) :
    lastPassage (rowsFrom W ℓ 0) ⟨(0, s), hs⟩ = W ℓ s - W ℓ 0 := by
  obtain ⟨u, hu, h⟩ := exists_mem_rbmLastPassage_eq W hs ℓ 0
  simpa using h

private theorem rbmPosition_le (W : ℤ → C(ℝ, ℝ)) (X0 : ℕ → ℝ) {s : ℝ} (hs : 0 ≤ s) {i k : ℕ} :
    rbmPosition W X0 hs (i + k + 1) ≤
      X0 (i + 1) - lastPassage (rowsFrom W (i + 1) k) ⟨(0, s), hs⟩ := by
  have h := ciInf_le (Set.finite_range fun j : Fin (i + k + 1) =>
    X0 (j + 1) - rbmLastPassage W hs (j + 1) (i + k + 1)).bddBelow ⟨i, by omega⟩
  rwa [rbmLastPassage_eq_rows W hs (k := k) (by simp only; omega)] at h

private theorem exists_rbmPosition_eq (W : ℤ → C(ℝ, ℝ)) (X0 : ℕ → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (n : ℕ) : ∃ i k : ℕ, n = i + k ∧ rbmPosition W X0 hs (n + 1) =
      X0 (i + 1) - lastPassage (rowsFrom W (i + 1) k) ⟨(0, s), hs⟩ := by
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun j : Fin (n + 1) =>
    X0 (j + 1) - rbmLastPassage W hs (j + 1) (n + 1))
  refine ⟨i, n - i, by omega, ?_⟩
  rw [rbmPosition, ← hi, rbmLastPassage_eq_rows W hs (k := n - i) (by omega)]

/-- Reflected particles move at most by the increment of their own row. -/
theorem rbmPosition_le_add_increment (W : ℤ → C(ℝ, ℝ)) (X0 : ℕ → ℝ) {s s' : ℝ} (hs : 0 ≤ s)
    (hss : s ≤ s') (n : ℕ) :
    rbmPosition W X0 (hs.trans hss) (n + 1) ≤
      rbmPosition W X0 hs (n + 1) + (W (n + 1 : ℕ) s - W (n + 1 : ℕ) s') := by
  obtain ⟨i, k, rfl, h⟩ := exists_rbmPosition_eq W X0 hs n
  have h1 := rbmPosition_le W X0 (hs.trans hss) (i := i) (k := k)
  have h2 := lastPassage_extend W hs hss (i + 1) k
  rw [show (((i + 1 : ℕ) : ℤ) + k) = ((i + k + 1 : ℕ) : ℤ) by push_cast; ring] at h2
  linarith

/-- Reflected particles stay ordered. -/
theorem rbmPosition_succ_le (W : ℤ → C(ℝ, ℝ)) (X0 : ℕ → ℝ) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    rbmPosition W X0 hs (n + 2) ≤ rbmPosition W X0 hs (n + 1) := by
  obtain ⟨i, k, rfl, h⟩ := exists_rbmPosition_eq W X0 hs n
  have h1 := rbmPosition_le W X0 hs (i := i) (k := k + 1)
  have h2 := lastPassage_jump W hs le_rfl (i + 1) k
  rw [show i + (k + 1) + 1 = i + k + 2 by ring] at h1
  linarith

/-- An optimal path for particle `n + 1` either stays in row `n + 1`, or enters it at some time
`r` from the row above. -/
theorem rbmPosition_decompose (W : ℤ → C(ℝ, ℝ)) (X0 : ℕ → ℝ) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    X0 (n + 1) + (W (n + 1 : ℕ) 0 - W (n + 1 : ℕ) s) ≤ rbmPosition W X0 hs (n + 1) ∨
      ∃ n', n = n' + 1 ∧ ∃ (r : ℝ) (hr : 0 ≤ r), r ≤ s ∧
        rbmPosition W X0 hr (n' + 1) + (W (n + 1 : ℕ) r - W (n + 1 : ℕ) s) ≤
          rbmPosition W X0 hs (n + 1) := by
  obtain ⟨i, k, rfl, h⟩ := exists_rbmPosition_eq W X0 hs n
  cases k with
  | zero =>
    left
    rw [lastPassage_single] at h
    rw [h]
    simp only [add_zero]
    linarith
  | succ k =>
    right
    refine ⟨i + k, by ring, ?_⟩
    obtain ⟨r, hr, hrs, h2⟩ := exists_lastPassage_jump W hs (i + 1) k
    refine ⟨r, hr, hrs, ?_⟩
    have h1 := rbmPosition_le W X0 hr (i := i) (k := k)
    rw [show (((i + 1 : ℕ) : ℤ) + (k + 1 : ℕ)) = ((i + (k + 1) + 1 : ℕ) : ℤ) by
      push_cast; ring] at h2
    linarith

/-- At time zero the particles sit at their (ordered) initial data. -/
theorem rbmPosition_zero (W : ℤ → C(ℝ, ℝ)) {X0 : ℕ → ℝ}
    (hX0 : ∀ i j, 1 ≤ i → i ≤ j → X0 j ≤ X0 i) (n : ℕ) :
    rbmPosition W X0 le_rfl (n + 1) = X0 (n + 1) := by
  have hzero (ℓ k : ℕ) : 0 ≤ lastPassage (rowsFrom W ℓ k) ⟨(0, 0), le_rfl⟩ ∧
      lastPassage (rowsFrom W ℓ k) ⟨(0, 0), le_rfl⟩ ≤ 0 := by
    induction k with
    | zero => rw [lastPassage_single]; simp
    | succ k ih =>
      obtain ⟨r, hr, hr0, h⟩ := exists_lastPassage_jump W le_rfl ℓ k
      have h' := lastPassage_jump W le_rfl le_rfl ℓ k
      obtain rfl : r = 0 := le_antisymm hr0 hr
      constructor <;> linarith [ih.1, ih.2]
  apply le_antisymm
  · have h := rbmPosition_le W X0 le_rfl (s := 0) (i := n) (k := 0)
    linarith [(hzero (n + 1) 0).1]
  · obtain ⟨i, k, rfl, h⟩ := exists_rbmPosition_eq W X0 le_rfl n
    linarith [(hzero (i + 1) k).2, hX0 (i + 1) (i + k + 1) (by omega) (by omega)]

end KPZIdentification.RBM.TasepToRbm

end
