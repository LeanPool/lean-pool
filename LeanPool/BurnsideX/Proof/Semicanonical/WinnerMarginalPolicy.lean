/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationHighScan
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerPolicyInversion
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationInversionTables

/-! # Only the original side of a marginal neighbour can be certified -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n s N : ℕ} {lengths : Fin N → ℕ} {sequence : ℕ → Bool}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {interacts : Fin N → Fin N → Prop}
    {allowedLeft allowedRight : Fin N → Bool → Prop}

/-- A marginal right neighbour has no certified opposite orientation. -/
theorem rank_winner_right_policy_false_of_marginal_neighbor
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n s N sequence
      lengths words signedOcc signedRoots signedLeft signedRight interacts allowedLeft allowedRight)
    (hbound : 491 ≤ n) (j i : Fin N) (hji : j ⋖ i)
    (l q : Bool) (hsmall : cost i l false q < 78)
    (own : Bool) (hallowed : allowedRight j own) : own = false := by
  cases own with
  | false => rfl
  | true =>
    exfalso
    rcases (hPolicy.right j true).mp hallowed with hnone | ⟨hfalse, _⟩ |
        ⟨ha, t, g, mask, W, hscan, _hedges, hlow⟩
    · exact hnone i hji
    · contradiction
    · have hi : (⟨j.val + 1, ha⟩ : Fin N) = i :=
        Fin.ext (Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hji))
      have hsmall' : cost ⟨j.val + 1, ha⟩ l (!true) q < 78 := by
        simpa only [hi, Bool.not_true] using hsmall
      obtain ⟨ht, hhigh⟩ := rank_certification_marginal_opposite_scan_word_end_eq_one_high
        hTables hscan l q hsmall'
        (rank_certification_marginal_threshold_band hbound (sequence 1)).1
        (rank_certification_marginal_threshold_band hbound (sequence 1)).2
      have hlow' : ((signedOcc mask ⟨j.val + 1, ha⟩).2.1.length : ℚ) /
          (lengths ⟨j.val + 1, ha⟩ : ℚ) ≤
            ((n / 2 : ℕ) : ℚ) + 46 + if sequence 1 then 31 else 0 := by
        simpa only [ht] using hlow
      exact (not_le_of_gt hhigh) hlow'

end

end BurnsideX.Proof
