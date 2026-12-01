/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationMeasureScan
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationWordMasks

/-! # Interpreting the finite measure scan in its actual canonical word -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Turning the next label changes exactly the right bit of the current
label's actual measure row. -/
theorem rank_certification_measure_after_next_choice_toggle {m n N : ℕ}
    {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (g : ℕ → Bool) (j k : Fin N) (hk : k.val = j.val + 1) :
    let mask := Finset.univ.filter (fun i : Fin N => g i.val = true)
    ((signedOcc (if k ∈ mask then mask.erase k else insert k mask) j).2.1.length : ℚ) /
      (lengths j : ℚ) = cost j (g (j.val - 1)) (g j.val) (!(g (j.val + 1))) := by
  have h := rank_certification_measure_of_choice hTables (Function.update g k.val (!(g k.val))) j
  rw [choice_mask_update_toggle g k] at h
  simpa only [hk, Function.update_of_ne (by omega : j.val - 1 ≠ j.val + 1),
    Function.update_of_ne (by omega : j.val ≠ j.val + 1), Function.update_self] using h

/-- Turning the preceding label changes exactly the left bit of the
current label's actual measure row. -/
theorem rank_certification_measure_after_previous_choice_toggle {m n N : ℕ}
    {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (g : ℕ → Bool) (i j : Fin N) (hi : i.val + 1 = j.val) :
    let mask := Finset.univ.filter (fun k : Fin N => g k.val = true)
    ((signedOcc (if i ∈ mask then mask.erase i else insert i mask) j).2.1.length : ℚ) /
      (lengths j : ℚ) = cost j (!(g i.val)) (g j.val) (g (j.val + 1)) := by
  have h := rank_certification_measure_of_choice hTables (Function.update g i.val (!(g i.val))) j
  rw [choice_mask_update_toggle g i] at h
  have hindex : j.val - 1 = i.val := by omega
  simpa only [hindex, Function.update_self,
    Function.update_of_ne (by omega : j.val ≠ i.val),
    Function.update_of_ne (by omega : j.val + 1 ≠ i.val)] using h

/-- The terminating measure scan is realized by an actual complete word
mask. All prior threshold crossings and the terminal comparison are measures
of prescribed signed sides before and after their actual turns. -/
theorem exists_rank_certification_scan_word {m n r N : ℕ}
    {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (a : ℕ) (ha : a + 1 < N) (b₁ : Bool) (threshold : ℕ → ℚ) :
    ∃ t : ℕ, ∃ g : ℕ → Bool, ∃ mask : Finset (Fin N), ∃ W : FreeGroup (Fin m),
      RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
        a t ha b₁ threshold g mask W := by
  classical
  obtain ⟨c, last, _, _, hcost, b₀, horientation, _, finish, hfinish, _⟩ :=
    exists_rank_certification_measure_scan hTables a ha b₁ threshold
  obtain ⟨hfinishLast, hfinishBound, hterminal, _, choice, hc₀, hc₁, hfinishPos,
    hprev, hown, hrows, htail⟩ := hfinish
  let g := fun p => if a ≤ p then choice (p - a) else false
  let mask := Finset.univ.filter (fun i : Fin N => g i.val = true)
  have hshift (q : ℕ) : g (a + q) = choice q := by
    simp only [g, ite_eq_left (Nat.le_add_right a q), Nat.add_sub_cancel_left]
  have hmeasure (q : ℕ) (hq : 1 ≤ q) (hbound : a + q < N) :
      ((signedOcc mask ⟨a + q, hbound⟩).2.1.length : ℚ) / (lengths ⟨a + q, hbound⟩ : ℚ) =
        c q (choice (q - 1)) (choice q) (choice (q + 1)) := by
    have h := rank_certification_measure_of_choice hTables g ⟨a + q, hbound⟩
    have hpred : a + q - 1 = a + (q - 1) := by omega
    have hnext : a + q + 1 = a + (q + 1) := by omega
    simpa only [mask, hpred, hnext, hshift, ← hcost q hbound] using h
  have hnextMeasure (q : ℕ) (hq : 1 ≤ q) (hbound : a + q < N) (hnextBound : a + q + 1 < N) :
      let j : Fin N := ⟨a + q, hbound⟩
      let k : Fin N := ⟨a + q + 1, hnextBound⟩
      ((signedOcc (if k ∈ mask then mask.erase k else insert k mask) j).2.1.length : ℚ) /
        (lengths j : ℚ) = c q (choice (q - 1)) (choice q) (!(choice (q + 1))) := by
    have h := rank_certification_measure_after_next_choice_toggle hTables g
      ⟨a + q, hbound⟩ ⟨a + q + 1, hnextBound⟩ rfl
    have hpred : a + q - 1 = a + (q - 1) := by omega
    have hnext : a + q + 1 = a + (q + 1) := by omega
    simpa only [mask, hpred, hnext, hshift, ← hcost q hbound] using h
  refine ⟨finish.1, g, mask, words mask, {
    end_pos := hfinishPos
    end_bound := hfinishBound
    first := (hshift 1).trans hc₁
    before := ?_
    after := ?_
    mask_eq := rfl
    word_eq := rfl
    canonical := (hSigned.side mask ⟨a + 1, ha⟩).canonical
    ordered := hSigned.ordered mask
    toggle := ?_
    initial := ?_
    rows := ?_
    terminal := ?_ }⟩
  · intro p hp
    simp only [g, ite_eq_right (by omega : ¬a ≤ p)]
  · intro p hp
    simp only [g, ite_eq_left (by omega : a ≤ p)]
    exact htail (p - a) (by omega)
  · intro i
    have h := rank_certification_choice_update_is_turn hSigned g i
    dsimp only at h
    rw [choice_mask_update_toggle g i] at h
    exact h
  · dsimp only
    have hbase : g a = b₀ := by simpa only [Nat.add_zero] using (hshift 0).trans hc₀
    have hcurrent := hmeasure 1 (by omega) ha
    have hturned := rank_certification_measure_after_previous_choice_toggle hTables g
      ⟨a, by omega⟩ ⟨a + 1, ha⟩ rfl
    have hright : g (a + 1 + 1) = choice 2 := by
      simpa only [show a + 1 + 1 = a + 2 by omega] using hshift 2
    have hturned' :
        ((signedOcc (if (⟨a, by omega⟩ : Fin N) ∈ mask then mask.erase ⟨a, by omega⟩
          else insert ⟨a, by omega⟩ mask) ⟨a + 1, ha⟩).2.1.length : ℚ) /
          (lengths ⟨a + 1, ha⟩ : ℚ) = c 1 (!b₀) b₁ (choice 2) := by
      simpa only [mask, hbase, hshift, hc₁, hright, ← hcost 1 ha] using hturned
    rw [hcurrent, hturned']
    simpa only [hc₀, hc₁, show (1 : ℕ) - 1 = 0 by omega, show (1 : ℕ) + 1 = 2 by omega, hbase]
      using horientation (choice 2)
  · intro q hq hqt
    dsimp only
    rw [hmeasure q hq (by omega), hnextMeasure q hq (by omega) (by omega)]
    exact hrows q hq hqt
  · intro hnext
    dsimp only
    rw [hmeasure finish.1 hfinishPos hfinishBound,
      hnextMeasure finish.1 hfinishPos hfinishBound hnext]
    have hlastBit : choice (finish.1 + 1) = false := htail _ (by omega)
    simpa only [hprev, hown, hlastBit, Bool.not_false] using hterminal

end BurnsideX.Proof
