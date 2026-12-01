/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanWords
public import LeanPool.BurnsideX.ART.Semicanonical.CertificationHistoryUnique

/-! # Uniqueness of the actual word and mask determined by the finite scan -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n r N : ℕ} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}

/-- The actual word comparisons recover the scalar history conditions.
At the last finite label, the missing next label is handled by the proved
boundary law for its actual measure row. -/
theorem rank_certification_scan_word_history_conditions
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    {a t : ℕ} {ha : a + 1 < N} {b₁ : Bool} {threshold : ℕ → ℚ}
    {g : ℕ → Bool} {mask : Finset (Fin N)} {W : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      a t ha b₁ threshold g mask W)
    (c : ℕ → Bool → Bool → Bool → ℚ)
    (hcost : ∀ q (hq : a + q < N) l own right,
      c q l own right = cost ⟨a + q, hq⟩ l own right) :
    (∀ q, 1 ≤ q → q < t →
      c q (g (a + (q - 1))) (g (a + q)) (g (a + (q + 1))) ≤ threshold q ∧
      threshold q < c q (g (a + (q - 1))) (g (a + q)) (!(g (a + (q + 1))))) ∧
    (c t (g (a + (t - 1))) (g (a + t)) false ≤ threshold t ↔
      c t (g (a + (t - 1))) (g (a + t)) true ≤ threshold t) ∧
    c 1 (g a) b₁ (g (a + 2)) ≤ c 1 (!(g a)) b₁ (g (a + 2)) ∧
    (c 1 (g a) b₁ (g (a + 2)) = c 1 (!(g a)) b₁ (g (a + 2)) → g a = false) := by
  have hmeasure (q : ℕ) (hq : 1 ≤ q) (hbound : a + q < N) :
      ((signedOcc mask ⟨a + q, hbound⟩).2.1.length : ℚ) / (lengths ⟨a + q, hbound⟩ : ℚ) =
        c q (g (a + (q - 1))) (g (a + q)) (g (a + (q + 1))) := by
    have h := rank_certification_measure_of_choice hTables g ⟨a + q, hbound⟩
    have hpred : a + q - 1 = a + (q - 1) := by omega
    have hnext : a + q + 1 = a + (q + 1) := by omega
    simpa only [← hScan.mask_eq, hpred, hnext, ← hcost q hbound] using h
  have hnextMeasure (q : ℕ) (hq : 1 ≤ q) (hbound : a + q < N) (hnextBound : a + q + 1 < N) :
      let j : Fin N := ⟨a + q, hbound⟩
      let k : Fin N := ⟨a + q + 1, hnextBound⟩
      ((signedOcc (if k ∈ mask then mask.erase k else insert k mask) j).2.1.length : ℚ) /
        (lengths j : ℚ) = c q (g (a + (q - 1))) (g (a + q)) (!(g (a + (q + 1)))) := by
    have h := rank_certification_measure_after_next_choice_toggle hTables g
      ⟨a + q, hbound⟩ ⟨a + q + 1, hnextBound⟩ rfl
    have hpred : a + q - 1 = a + (q - 1) := by omega
    have hnext : a + q + 1 = a + (q + 1) := by omega
    simpa only [← hScan.mask_eq, hpred, hnext, ← hcost q hbound] using h
  refine ⟨?_, ?_, ?_⟩
  · intro q hq hqt
    have h := hScan.rows q hq hqt
    dsimp only at h
    rw [hmeasure q hq (by have := hScan.end_bound; omega),
      hnextMeasure q hq (by have := hScan.end_bound; omega) (by have := hScan.end_bound; omega)]
          at h
    exact h
  · by_cases hnext : a + t + 1 < N
    · have h := hScan.terminal hnext
      dsimp only at h
      rw [hmeasure t hScan.end_pos hScan.end_bound,
        hnextMeasure t hScan.end_pos hScan.end_bound hnext] at h
      have htail : g (a + (t + 1)) = false := hScan.after _ (by omega)
      simpa only [htail, Bool.not_false] using h
    · have hnone : ∀ i : Fin N, ¬(⟨a + t, hScan.end_bound⟩ : Fin N) ⋖ i := by
        intro i hi
        have hsucc := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hi)
        have hiBound := i.isLt
        dsimp only at hsucc
        omega
      rw [hcost t hScan.end_bound _ _ false, hcost t hScan.end_bound _ _ true,
        hTables.right_boundary ⟨a + t, hScan.end_bound⟩ hnone]
  · have h := hScan.initial
    dsimp only at h
    have hcurrent :
        ((signedOcc mask ⟨a + 1, ha⟩).2.1.length : ℚ) / (lengths ⟨a + 1, ha⟩ : ℚ) =
          c 1 (g a) b₁ (g (a + 2)) := by
      simpa only [show (1 : ℕ) - 1 = 0 by omega, show (1 : ℕ) + 1 = 2 by omega,
        Nat.add_zero, hScan.first] using hmeasure 1 (by omega) ha
    have hturned := rank_certification_measure_after_previous_choice_toggle hTables g
      ⟨a, by omega⟩ ⟨a + 1, ha⟩ rfl
    have hturned' :
        ((signedOcc (if (⟨a, by omega⟩ : Fin N) ∈ mask then mask.erase ⟨a, by omega⟩
          else insert ⟨a, by omega⟩ mask) ⟨a + 1, ha⟩).2.1.length : ℚ) /
          (lengths ⟨a + 1, ha⟩ : ℚ) = c 1 (!(g a)) b₁ (g (a + 2)) := by
      simpa only [← hScan.mask_eq, hScan.first, show a + 1 + 1 = a + 2 by omega,
        ← hcost 1 ha] using hturned
    rwa [hcurrent, hturned'] at h

/-- Two actual scan words with the same source data, starting own bit and
thresholds have the same endpoint, complete normalized history, mask and
literal whole word. No uniqueness of arbitrary outside extensions or of
paper certificates is asserted. -/
theorem rank_certification_scan_word_unique
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    {a t u : ℕ} {ha : a + 1 < N} {b₁ : Bool} {threshold : ℕ → ℚ}
    {g h : ℕ → Bool} {mask mask' : Finset (Fin N)} {W W' : FreeGroup (Fin m)}
    (hG : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      a t ha b₁ threshold g mask W)
    (hH : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      a u ha b₁ threshold h mask' W') :
    t = u ∧ g = h ∧ mask = mask' ∧ W = W' := by
  obtain ⟨c, hcost, hrectangle, _⟩ := exists_tail_rank_certification_measure_rows hTables a ha
  obtain ⟨hrowsG, hterminalG, hinitialG⟩ :=
    rank_certification_scan_word_history_conditions hTables hG c hcost
  obtain ⟨hrowsH, hterminalH, hinitialH⟩ :=
    rank_certification_scan_word_history_conditions hTables hH c hcost
  obtain ⟨b₀, horientation, _⟩ :=
    exists_unique_orientation_of_rational_rectangle (fun l right => c 1 l b₁ right)
      (hrectangle 1 ha b₁)
  have hzeroG : g a = b₀ := by
    obtain ⟨_, _, huniq⟩ := exists_unique_nondecreasing_toggle_choice (fun l => c 1 l b₁ (g (a +
        2)))
    exact (huniq (g a) hinitialG).trans (huniq b₀ (horientation (g (a + 2)))).symm
  have hzeroH : h a = b₀ := by
    obtain ⟨_, _, huniq⟩ := exists_unique_nondecreasing_toggle_choice (fun l => c 1 l b₁ (h (a +
        2)))
    exact (huniq (h a) hinitialH).trans (huniq b₀ (horientation (h (a + 2)))).symm
  have hhistory := threshold_scan_history_unique c threshold
    (fun q => g (a + q)) (fun q => h (a + q)) t u hG.end_pos hH.end_pos
    (by simpa only [Nat.add_zero] using hzeroG.trans hzeroH.symm)
    (hG.first.trans hH.first.symm) hrowsG hrowsH hterminalG hterminalH
    (fun q hq => hG.after _ (by omega)) (fun q hq => hH.after _ (by omega))
  have hgh : g = h := by
    funext p
    by_cases hp : a ≤ p
    · simpa only [Nat.add_sub_of_le hp] using congrFun hhistory.2 (p - a)
    · exact (hG.before p (by omega)).trans (hH.before p (by omega)).symm
  have hmasks : mask = mask' := by rw [hG.mask_eq, hH.mask_eq, hgh]
  exact ⟨hhistory.1, hgh, hmasks, hG.word_eq.trans ((congrArg words hmasks).trans hH.word_eq.symm)⟩

end

end BurnsideX.Proof
