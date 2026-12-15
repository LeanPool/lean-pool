/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationCoupledReserve
public import LeanPool.BurnsideX.Proof.Semicanonical.BoundaryFamily

/-! # How boundary bounds determine the winner's decision -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- In the run on a boundary-bounded word, every realized winner chooses
the original orientation. Only bulk labels use the two-neighbour reserve. -/
theorem rank_winner_run_choice_false_of_boundary_bounds
    {m n r N : ℕ} {A : FreeGroup (Fin m)}
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
    {coreRoots : Fin N → FreeGroup (Fin m)} {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ} {interacts : Fin N → Fin N → Prop}
    {allowedLeft allowedRight : Fin N → Bool → Prop}
    {minimum : Fin N → Bool → Bool × Bool} {corners : Fin N → Bool → Finset (Fin N)}
    {choice : ℕ → Bool} (hn : 483 ≤ n) (hr : 0 < r)
    (hBounds : RankPowerBoundaryBounds n r (rankImmediateThreshold n) A)
    (hRun : RankWinnerRunHypotheses m n r N A lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice) :
    ∀ j : Fin N, choice j.val = false := by
  classical
  intro j
  let k := rankImmediateThreshold n
  have hnPos : 0 < n := (Nat.succ_pos 482).trans_le hn
  obtain ⟨h180, hInterior⟩ :=
    rank_certification_source_lengths_of_boundary_bounds hnPos hr hRun.family hBounds j
  have hmark := ((hRun.signed.side ∅ j).unprocessed (Finset.notMem_empty j)).1
  have hrow := rank_certification_measure_of_choice hRun.tables (fun _ => false) j
  simp only [Bool.false_eq_true, Finset.filter_false, hmark] at hrow
  have hpos : (0 : ℚ) < lengths j := Nat.cast_pos.mpr (hRun.tables.period_pos j)
  have hCost (b : ℕ) (h : (familyOcc ∅ j).2.1.length ≤ b * lengths j) :
      cost j false false false ≤ (b : ℚ) := by
    rw [← hrow]
    apply (div_le_iff₀ hpos).mpr
    simpa only [Nat.cast_mul] using (Nat.cast_le (α := ℚ)).mpr h
  have hsmall : cost j false false false ≤ (k : ℚ) ∨
      ((∀ i, ¬ i ⋖ j) ∨ (∀ i, ¬ j ⋖ i)) ∧ cost j false false false ≤ 180 := by
    by_cases hL : ∃ i, i ⋖ j
    · by_cases hR : ∃ i, j ⋖ i
      · exact Or.inl (hCost k (hInterior hL hR))
      · exact Or.inr ⟨Or.inr (fun i hi => hR ⟨i, hi⟩), hCost 180 h180⟩
    · exact Or.inr ⟨Or.inl (fun i hi => hL ⟨i, hi⟩), hCost 180 h180⟩
  have h150 : 150 ≤ k := (Nat.le_div_iff_mul_le (Nat.succ_pos 1)).mpr
    (Nat.le_sub_of_add_le ((Nat.le_add_right 453 30).trans hn))
  have hEdge : (180 : ℚ) + 31 ≤ (k : ℚ) + 61 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using (Nat.cast_le (α := ℚ)).mpr
      (show 180 + 31 ≤ k + 61 from Nat.add_le_add_right h150 61)
  have hBudget := rankImmediateThreshold_complement_budget n ((Nat.le_add_right 153 330).trans hn)
  have hStrict := rank_certification_original_profile_lt_of_boundary_budget hRun.signed hRun.tables
    k hEdge hBudget j hsmall (minimum j false).1 (minimum j false).2
      (minimum j true).1 (minimum j true).2
  cases hc : choice j.val with
  | false => rfl
  | true =>
    have hwinner := hRun.winner j
    rw [hc] at hwinner
    exact False.elim ((not_lt_of_ge hwinner) hStrict)

end BurnsideX.Proof
