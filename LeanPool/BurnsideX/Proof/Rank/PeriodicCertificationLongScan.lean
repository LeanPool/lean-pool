/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.PeriodicSignedSourceCuts
public import LeanPool.BurnsideX.Proof.Semicanonical.PeriodicPhysicalRightColumn
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationPartialWindow

/-! # A physical period of at least two labels contradicts the actual scan -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Consecutive translated original labels supply their own eight signed
measure corners. The actual scan then forces a forbidden repeated threshold
window. Only physical original cuts are supplied, before any turns. -/
theorem rank_certification_scan_false_of_long_physical_label_period
    {m n r J : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} {E : Fin J → Fin J → Prop} [DecidableRel E]
    {lengths : Fin J → ℕ} {cores : Fin J → List (Fin m × Bool)}
    {coreRoots : Fin J → FreeGroup (Fin m)}
    {words : Finset (Fin J) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin J) → Fin J →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin J) → Fin J → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin J) → Fin J → List (Fin m × Bool)}
    {sideCores : Fin J → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin J → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n r J A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hNarrow : ∀ p : Fin J, (familyOcc ∅ p).2.1.length ≤ (n - 123) * lengths p)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r J E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    {cost : Fin J → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n J lengths signedOcc cost)
    {start t : ℕ} {hstart : start + 1 < J} {own : Bool}
    {g : ℕ → Bool} {mask : Finset (Fin J)} {T : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r J lengths words signedOcc signedRoots
      start t hstart own
      (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31 else 0) g mask T)
    (a : FreeGroup (Fin m)) (P Q : List (Fin m × Bool)) (N : ℕ)
    (hword : A.toWord = P ++ (List.replicate N a.toWord).flatten ++ Q)
    (base period : ℕ) (hperiod : 2 ≤ period) (hbase : start < base)
    (hinside : base + 3 * period < start + t)
    (hInside : ∀ q (_hqlo : base ≤ q) (hqhi : q ≤ base + 3 * period),
      P.length < (familyOcc ∅ ⟨q, by have := hScan.end_bound; omega⟩).1.length ∧
        (familyOcc ∅ ⟨q, by have := hScan.end_bound; omega⟩).1.length +
          (familyOcc ∅ ⟨q, by have := hScan.end_bound; omega⟩).2.1.length <
            P.length + N * a.toWord.length)
    (hMove : ∀ q (hqlo : base ≤ q) (hqhi : q ≤ base + 2 * period),
      (familyOcc ∅ ⟨q, by have := hScan.end_bound; omega⟩).2.1 =
          (familyOcc ∅ ⟨q + period, by have := hScan.end_bound; omega⟩).2.1 ∧
        familyRoots ∅ ⟨q, by have := hScan.end_bound; omega⟩ =
          familyRoots ∅ ⟨q + period, by have := hScan.end_bound; omega⟩ ∧
        lengths ⟨q, by have := hScan.end_bound; omega⟩ =
          lengths ⟨q + period, by have := hScan.end_bound; omega⟩ ∧
        (familyOcc ∅ ⟨q + period, by have := hScan.end_bound; omega⟩).1.length =
          (familyOcc ∅ ⟨q, by have := hScan.end_bound; omega⟩).1.length + a.toWord.length) :
    False := by
  have hBound := hScan.end_bound
  apply integral_scan_false_of_absolute_full_or_partial_rows hSigned hTables hScan
    ((Nat.le_add_right 30 461).trans hbound) base period hperiod hbase hinside
  · intro _ _
    let j : Bool → Fin J := fun t => ⟨if t then base + period else base, by
        cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega⟩
    let k : Bool → Fin J := fun t => ⟨if t then base + 1 + period else base + 1, by
        cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega⟩
    have hm₀ := hMove base le_rfl (by omega)
    have hm₁ := hMove (base + 1) (by omega) (by omega)
    exact rank_certification_right_column_of_physical_translates hm hn hbound hr hprev
      hFamily hNarrow hSigned hTables a P Q N hword j k
      (by intro t; apply Fin.covBy_iff.mpr; apply Nat.covBy_iff_add_one_eq.mpr
          cases t
          · rfl
          · change base + period + 1 = base + 1 + period
            omega)
      (familyRoots ∅ (j false)) (familyRoots ∅ (k false)) (familyOcc ∅ (j false)).2.1
      (by
      intro t
      cases t
      · rfl
      · exact hm₀.2.1.symm)
      (by
      intro t
      cases t
      · rfl
      · exact hm₁.2.1.symm)
      (by
      intro t
      cases t
      · rfl
      · exact hm₀.1.symm)
      (by intro t; cases t
          · exact (hInside base le_rfl (by omega)).1
          · exact (hInside (base + period) (by omega) (by omega)).1)
      (by intro t; cases t
          · exact (hInside base le_rfl (by omega)).2
          · rw [show (familyOcc ∅ (j false)).2.1 = (familyOcc ∅ (j true)).2.1 from hm₀.1]
            exact (hInside (base + period) (by omega) (by omega)).2)
      (by intro t; cases t
          · have hh := (hInside (base + 1) (by omega) (by omega)).2
            change (familyOcc ∅ ⟨base + 1, _⟩).1.length ≤ _; omega
          · have hh := (hInside (base + 1 + period) (by omega) (by omega)).2
            change (familyOcc ∅ ⟨base + 1 + period, _⟩).1.length ≤ _; omega)
      hm₀.2.2.2 hm₁.2.2.2
  · intro q hqlo hqhi _ _
    have hNextMove : q + 1 ≤ base + 2 * period := by
      by_cases hP : 3 ≤ period
      · rw [ite_eq_left hP] at hqhi
        have hTop : q ≤ base + period + 2 := by
          simpa only [Nat.add_assoc] using hqhi
        exact (shifted_full_row_window_room hP hTop).1
      · rw [ite_eq_right hP, Nat.add_zero] at hqhi
        have hspan : period + 2 ≤ 2 * period := by
          rw [Nat.two_mul]
          exact Nat.add_le_add_left hperiod _
        exact (Nat.add_le_add_right hqhi 1).trans
          (by simpa only [Nat.add_assoc] using Nat.add_le_add_left hspan base)
    let i : Bool → Fin J := fun b => ⟨if b then q - 1 + period else q - 1, by
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega⟩
    let j : Bool → Fin J := fun b => ⟨if b then q + period else q, by
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega⟩
    let k : Bool → Fin J := fun b => ⟨if b then q + 1 + period else q + 1, by
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega⟩
    have hLeft : ∀ b, i b ⋖ j b := by
      intro b
      rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
      cases b <;> simp only [i, j, Bool.false_eq_true, ite_false, ite_true] <;> omega
    have hRight : ∀ b, j b ⋖ k b := by
      intro b
      rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
      cases b with
      | false => simp only [j, k, Bool.false_eq_true, ite_false]
      | true =>
        simp only [j, k, ite_true]
        omega
    have hMI := hMove (q - 1) (by omega) (by omega)
    have hMJ := hMove q (by omega) (by omega)
    have hMK := hMove (q + 1)
      ((Nat.le_add_right base 1).trans (hqlo.trans (Nat.le_succ q))) hNextMove
    have hRi : ∀ b, familyRoots ∅ (i b) = familyRoots ∅ (i false) := by
      intro b
      cases b with
      | false => rfl
      | true => exact hMI.2.1.symm
    have hRj : ∀ b, familyRoots ∅ (j b) = familyRoots ∅ (j false) := by
      intro b
      cases b with
      | false => rfl
      | true => exact hMJ.2.1.symm
    have hRk : ∀ b, familyRoots ∅ (k b) = familyRoots ∅ (k false) := by
      intro b
      cases b with
      | false => rfl
      | true => exact hMK.2.1.symm
    have hBi : ∀ b, (familyOcc ∅ (i b)).2.1 = (familyOcc ∅ (i false)).2.1 := by
      intro b
      cases b with
      | false => rfl
      | true => exact hMI.1.symm
    have hBj : ∀ b, (familyOcc ∅ (j b)).2.1 = (familyOcc ∅ (j false)).2.1 := by
      intro b
      cases b with
      | false => rfl
      | true => exact hMJ.1.symm
    have hIL : ∀ b, P.length < (familyOcc ∅ (i b)).1.length := by
      intro b
      cases b with
      | false => exact (hInside (q - 1) (by omega) (by omega)).1
      | true => exact (hInside (q - 1 + period) (by omega) (by omega)).1
    have hJR : ∀ b, (familyOcc ∅ (j b)).1.length + (familyOcc ∅ (j false)).2.1.length <
        P.length + N * a.toWord.length := by
      intro b
      rw [← hBj b]
      cases b with
      | false => exact (hInside q (by omega) (by omega)).2
      | true => exact (hInside (q + period) (by omega) (by omega)).2
    have hKR : ∀ b, (familyOcc ∅ (k b)).1.length ≤ P.length + N * a.toWord.length := by
      intro b
      cases b with
      | false =>
        have h := (hInside (q + 1) (by omega) (by omega)).2
        change (familyOcc ∅ ⟨q + 1, by omega⟩).1.length ≤ _
        omega
      | true =>
        have h := (hInside (q + 1 + period) (by omega) (by omega)).2
        change (familyOcc ∅ ⟨q + 1 + period, by omega⟩).1.length ≤ _
        omega
    exact rank_certification_eight_corners_of_physical_translates hm hn hbound hr hprev
      hFamily hNarrow hSigned hTables a P Q N hword i j k hLeft hRight
      (familyRoots ∅ (i false)) (familyRoots ∅ (j false)) (familyRoots ∅ (k false))
      (familyOcc ∅ (i false)).2.1 (familyOcc ∅ (j false)).2.1
      hRi hRj hRk hBi hBj hIL hJR hKR hMI.2.2.2 hMJ.2.2.2 hMK.2.2.2

end BurnsideX.Proof
