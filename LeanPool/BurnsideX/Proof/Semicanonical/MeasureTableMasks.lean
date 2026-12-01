/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.MeasureTableData
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.Logic.Function.Basic

/-! # Exact finite masks and their numerical measure rows -/

@[expose] public section

namespace BurnsideX.Proof

/-- Read an arbitrary actual mask using its own and immediate-neighbour
bits. Bits at missing neighbours remain immaterial. -/
theorem rank_certification_row_measure_of_mask {m N : ℕ}
    {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureRows m N lengths signedOcc cost)
    (T : Finset (Fin N)) (j : Fin N) (l own q : Bool)
    (hown : j ∈ T ↔ own = true)
    (hleft : ∀ i, i ⋖ j → (i ∈ T ↔ l = true))
    (hright : ∀ i, j ⋖ i → (i ∈ T ↔ q = true)) :
    ((signedOcc T j).2.1.length : ℚ) / (lengths j : ℚ) = cost j l own q := by
  have hcorner : (if own then insert j (T.erase j) else T.erase j) = T := by
    cases hbit : own with
    | false =>
      have hnot : j ∉ T := fun hj => Bool.false_ne_true (hbit.symm.trans (hown.mp hj))
      simp only [Bool.false_eq_true, ite_false, Finset.erase_eq_of_notMem hnot]
    | true =>
      have hj : j ∈ T := hown.mpr hbit
      simp only [ite_true, Finset.insert_erase hj]
  have hsub : T.erase j ⊆ Finset.univ.erase j := by
    intro i hi
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1, Finset.mem_univ i⟩
  have hleft' : ∀ i, i ⋖ j → (i ∈ T.erase j ↔ l = true) := by
    intro i hi
    rw [Finset.mem_erase, and_iff_right (ne_of_lt hi.lt)]
    exact hleft i hi
  have hright' : ∀ i, j ⋖ i → (i ∈ T.erase j ↔ q = true) := by
    intro i hi
    rw [Finset.mem_erase, and_iff_right (ne_of_gt hi.lt)]
    exact hright i hi
  simpa only [hcorner] using hTables.represents j own (T.erase j) l q hsub hleft' hright'

/-- Read an actual mask from the complete certification measure tables. -/
theorem rank_certification_measure_of_mask {m n N : ℕ}
    {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (T : Finset (Fin N)) (j : Fin N) (l own q : Bool)
    (hown : j ∈ T ↔ own = true)
    (hleft : ∀ i, i ⋖ j → (i ∈ T ↔ l = true))
    (hright : ∀ i, j ⋖ i → (i ∈ T ↔ q = true)) :
    ((signedOcc T j).2.1.length : ℚ) / (lengths j : ℚ) = cost j l own q :=
  rank_certification_row_measure_of_mask hTables.toRankCertificationMeasureRows T j l own q hown
      hleft hright

/-- A complete choice history determines an actual marked side in its
finite-family word. Its measure is exactly the corresponding local cost,
including the two boundary cases where an outside bit is irrelevant. -/
theorem rank_certification_measure_of_choice {m n N : ℕ}
    {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (choice : ℕ → Bool) (j : Fin N) :
    ((signedOcc (Finset.univ.filter (fun i : Fin N => choice i.val = true)) j).2.1.length : ℚ) /
        (lengths j : ℚ) = cost j (choice (j.val - 1)) (choice j.val) (choice (j.val + 1)) := by
  classical
  let mask := Finset.univ.filter (fun i : Fin N => choice i.val = true)
  have hmem (i : Fin N) : i ∈ mask ↔ choice i.val = true := by
    simp only [mask, Finset.mem_filter, Finset.mem_univ, true_and]
  have hdomain : mask.erase j ⊆ Finset.univ.erase j := by
    intro i hi
    exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hi, Finset.mem_univ i⟩
  have hleft : ∀ i : Fin N, i ⋖ j → (i ∈ mask.erase j ↔ choice (j.val - 1) = true) := by
    intro i hij
    have hvalues : i.val + 1 = j.val := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hij)
    have hindex : i.val = j.val - 1 := hvalues ▸ (Nat.add_sub_cancel i.val 1).symm
    constructor
    · intro hi
      simpa only [hindex] using (hmem i).mp (Finset.mem_of_mem_erase hi)
    · intro hbit
      exact Finset.mem_erase.mpr ⟨ne_of_lt hij.lt,
        (hmem i).mpr (by simpa only [hindex] using hbit)⟩
  have hright : ∀ i : Fin N, j ⋖ i → (i ∈ mask.erase j ↔ choice (j.val + 1) = true) := by
    intro i hji
    have hvalues : j.val + 1 = i.val := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hji)
    constructor
    · intro hi
      simpa only [← hvalues] using (hmem i).mp (Finset.mem_of_mem_erase hi)
    · intro hbit
      exact Finset.mem_erase.mpr ⟨ne_of_gt hji.lt,
        (hmem i).mpr (by simpa only [← hvalues] using hbit)⟩
  have hcorner : (if choice j.val then insert j (mask.erase j) else mask.erase j) = mask := by
    cases hbit : choice j.val with
    | false =>
      have hjNot : j ∉ mask := fun hj => Bool.false_ne_true (hbit.symm.trans ((hmem j).mp hj))
      simp only [Bool.false_eq_true, ite_false, Finset.erase_eq_of_notMem hjNot]
    | true =>
      have hj : j ∈ mask := (hmem j).mpr hbit
      simp only [ite_true, Finset.insert_erase hj]
  simpa only [hcorner] using hTables.represents j (choice j.val) (mask.erase j)
    (choice (j.val - 1)) (choice (j.val + 1)) hdomain hleft hright

/-- Toggling one history entry toggles exactly its label in the finite
mask. Injectivity of Fin values prevents any other label from changing. -/
theorem choice_mask_update_toggle {N : ℕ} (choice : ℕ → Bool) (i : Fin N) :
    Finset.univ.filter (fun k : Fin N =>
        Function.update choice i.val (!(choice i.val)) k.val = true) =
      if i ∈ Finset.univ.filter (fun k : Fin N => choice k.val = true) then
        (Finset.univ.filter (fun k : Fin N => choice k.val = true)).erase i else
        insert i (Finset.univ.filter (fun k : Fin N => choice k.val = true)) := by
  classical
  let mask := Finset.univ.filter (fun k : Fin N => choice k.val = true)
  change Finset.univ.filter (fun k : Fin N =>
    Function.update choice i.val (!(choice i.val)) k.val = true) =
      if i ∈ mask then mask.erase i else insert i mask
  by_cases hi : i ∈ mask
  · rw [ite_eq_left hi]
    have hbit : choice i.val = true := (Finset.mem_filter.mp hi).2
    ext k
    by_cases hki : k = i
    · subst k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self,
        hbit, Bool.not_true, Bool.false_eq_true]
      exact ⟨False.elim, fun hmem => Finset.notMem_erase i mask hmem⟩
    · have hvalue : k.val ≠ i.val := fun heq => hki (Fin.ext heq)
      simp only [mask, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.update_of_ne hvalue, Finset.mem_erase]
      exact ⟨fun hmem => ⟨hki, hmem⟩, fun hmem => hmem.2⟩
  · rw [ite_eq_right hi]
    have hbit : choice i.val = false := by
      cases h : choice i.val with
      | false => rfl
      | true => exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
    ext k
    by_cases hki : k = i
    · subst k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self,
        hbit, Bool.not_false, Finset.mem_insert, true_or]
    · have hvalue : k.val ≠ i.val := fun heq => hki (Fin.ext heq)
      simp only [mask, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.update_of_ne hvalue, Finset.mem_insert, hki, false_or]

end BurnsideX.Proof
