/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.ChiGeometry
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Shell Coefficients -/

@[expose] public section

namespace U1.Chi
open Finset Filter
open scoped Topology
noncomputable section

variable {A I : Type*} [AddCommMonoid A] [Fintype I] [DecidableEq I]

/-- Counts the distinct subsets with precisely the requested size and ambient label sum. -/
def relationCount (v : I → A) (b : A) (k : ℕ) : ℕ := by
  classical
    exact ((univ : Finset (Finset I)).filter fun s => s.card = k ∧ (∑ i ∈ s, v i) = b).card

omit [DecidableEq I] in
theorem relationCount_eq_zero_of_large (v : I → A) (b : A) {k : ℕ} (hk : Fintype.card I < k) :
    relationCount v b k = 0 := by
  classical
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro s hs
  have h : s.card ≤ Fintype.card I := card_le_univ s
  have e := (mem_filter.mp hs).2.1
  omega

/-- The positive-size coefficient sequence of the actual subset enumerator. -/
def weightedCount (v : I → A) (b : A) (u : ℝ) (j : ℕ) : ℝ :=
  (relationCount v b (j + 1) : ℝ) * u ^ (j + 1)

omit [DecidableEq I] in
theorem weightedCount_nonneg (v : I → A) (b : A) {u : ℝ} (hu : 0 ≤ u) (j : ℕ) :
    0 ≤ weightedCount v b u j := by
  unfold weightedCount
  positivity

variable {D : Type*} [AddCommGroup D] [Module (ZMod 2) D]

omit [Module (ZMod 2) D] in
theorem ambientW_eq_sum_weightedCount (v : I → D) (b : D) (u : ℝ) :
    ambientW v b u = ∑ j ∈ range (Fintype.card I), weightedCount v b u j := by
  classical
  let S : Finset (Finset I) := (univ.erase ∅).filter fun s => (∑ i ∈ s, v i) = b
  have fiber (j : ℕ) :
    S.filter (fun s => s.card - 1 = j) =
      (univ : Finset (Finset I)).filter (fun s => s.card = j + 1 ∧ (∑ i ∈ s, v i) = b) :=
    by
    ext s
    simp only [S, mem_filter, mem_erase, mem_univ, and_true, true_and]
    have hf : s ≠ ∅ ↔ 0 < s.card := nonempty_iff_ne_empty.symm.trans card_pos.symm
    rw [hf]
    have hh : (0 < s.card ∧ s.card - 1 = j) ↔ s.card = j + 1 := by omega
    tauto
  have maps : ∀ s ∈ S, s.card - 1 ∈ range (Fintype.card I) :=
    by
    intro s hs
    have hn : 0 < s.card :=
      card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp (mem_filter.mp hs).1).1)
    have hl := card_le_univ s
    rw [mem_range]
    omega
  unfold ambientW
  rw [← sum_filter]
  change (∑ s ∈ S, u ^ s.card) = _
  rw [← sum_fiberwise_of_maps_to maps (fun s => u ^ s.card)]
  apply sum_congr rfl
  intro j _
  rw [fiber]
  unfold weightedCount relationCount
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro s hs
  rw [(mem_filter.mp hs).2.1]

omit [DecidableEq I] in
theorem weightedCount_summable (v : I → A) (b : A) (u : ℝ) : Summable (weightedCount v b u) :=
  by
  apply summable_of_ne_finset_zero (s := range (Fintype.card I))
  intro j hj
  unfold weightedCount
  rw [relationCount_eq_zero_of_large v b (by rw [mem_range] at hj; omega)]
  simp

omit [Module (ZMod 2) D] in
theorem ambientW_eq_tsum_weightedCount (v : I → D) (b : D) (u : ℝ) :
    ambientW v b u = ∑' j, weightedCount v b u j :=
  by
  rw [ambientW_eq_sum_weightedCount, tsum_eq_sum (s := range (Fintype.card I))]
  intro j hj
  unfold weightedCount
  rw [relationCount_eq_zero_of_large v b (by rw [mem_range] at hj; omega)]
  simp

end
end U1.Chi
