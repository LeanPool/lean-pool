/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerProfileMinima
public import LeanPool.BurnsideX.Proof.Semicanonical.MeasureTableMasks
public import Mathlib.Data.Fintype.Prod

/-! # Certified neighbour choices make the actual winner mask admissible -/

@[expose] public section

namespace BurnsideX.Proof

/-- If every locally favorable orientation is allowed by its neighbouring
target's certification rule, the actual winner choices are admissible at each
target. Missing neighbours have no effect and permit either boundary bit. -/
theorem rank_winner_neighbour_choices_admissible {N : ℕ}
    (cost : Fin N → Bool → Bool → Bool → ℚ)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (hleft : ∀ j i, i ⋖ j → ∀ own,
      (∃ l q l' q', cost i l own q ≤ cost i l' (!own) q') → allowedLeft j own)
    (hright : ∀ j i, j ⋖ i → ∀ own,
      (∃ l q l' q', cost i l own q ≤ cost i l' (!own) q') → allowedRight j own)
    (hleftBoundary : ∀ j, (∀ i, ¬i ⋖ j) → ∀ own, allowedLeft j own)
    (hrightBoundary : ∀ j, (∀ i, ¬j ⋖ i) → ∀ own, allowedRight j own)
    (choice : ℕ → Bool)
    (hfavorable : ∀ i : Fin N, ∃ l q l' q',
      cost i l (choice i.val) q ≤ cost i l' (!(choice i.val)) q') :
    ∀ j : Fin N, allowedLeft j (choice (j.val - 1)) ∧ allowedRight j (choice (j.val + 1)) := by
  intro j
  constructor
  · by_cases hneighbour : ∃ i : Fin N, i ⋖ j
    · obtain ⟨i, hij⟩ := hneighbour
      have hindex := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hij)
      have hpred : j.val - 1 = i.val := hindex ▸ Nat.add_sub_cancel i.val 1
      rw [hpred]
      exact hleft j i hij (choice i.val) (hfavorable i)
    · exact hleftBoundary j (fun i hi => hneighbour ⟨i, hi⟩) _
  · by_cases hneighbour : ∃ i : Fin N, j ⋖ i
    · obtain ⟨i, hji⟩ := hneighbour
      have hindex := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hji)
      rw [hindex]
      exact hright j i hji (choice i.val) (hfavorable i)
    · exact hrightBoundary j (fun i hi => hneighbour ⟨i, hi⟩) _

/-- Every tracked side in the actual winner-mask word lies strictly below
the natural-half cap `floor(n/2)+46`.
Admissibility of the final complementary configuration is PROVED from the
certified-neighbour rules; it is not an additional candidate inequality.
Coverage of other maximal occurrences is a separate geometric obligation. -/
theorem rank_winner_mask_tracked_measure_lt_natural_half
    {m n N : ℕ} {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hn : 30 ≤ n)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (hleft : ∀ j i, i ⋖ j → ∀ own,
      (∃ l q l' q', cost i l own q ≤ cost i l' (!own) q') → allowedLeft j own)
    (hright : ∀ j i, j ⋖ i → ∀ own,
      (∃ l q l' q', cost i l own q ≤ cost i l' (!own) q') → allowedRight j own)
    (hleftBoundary : ∀ j, (∀ i, ¬i ⋖ j) → ∀ own, allowedLeft j own)
    (hrightBoundary : ∀ j, (∀ i, ¬j ⋖ i) → ∀ own, allowedRight j own)
    (minimum : Fin N → Bool → Bool × Bool)
    (hmin : ∀ j own (p : Bool × Bool), allowedLeft j p.1 ∧ allowedRight j p.2 →
      cost j (minimum j own).1 own (minimum j own).2 ≤ cost j p.1 own p.2)
    (choice : ℕ → Bool)
    (hwinner : ∀ j : Fin N,
      cost j (minimum j (choice j.val)).1 (choice j.val) (minimum j (choice j.val)).2 ≤
        cost j (minimum j (!(choice j.val))).1 (!(choice j.val)) (minimum j (!(choice j.val))).2) :
    ∀ j : Fin N,
      ((signedOcc (Finset.univ.filter (fun i : Fin N => choice i.val = true)) j).2.1.length : ℚ) /
        (lengths j : ℚ) < ((n / 2 : ℕ) : ℚ) + 46 := by
  classical
  have hfavorable (i : Fin N) : ∃ l q l' q',
      cost i l (choice i.val) q ≤ cost i l' (!(choice i.val)) q' :=
    ⟨(minimum i (choice i.val)).1, (minimum i (choice i.val)).2,
      (minimum i (!(choice i.val))).1, (minimum i (!(choice i.val))).2, hwinner i⟩
  have hadmissible := rank_winner_neighbour_choices_admissible cost allowedLeft allowedRight
    hleft hright hleftBoundary hrightBoundary choice hfavorable
  intro j
  let admissible := Finset.univ.filter
    (fun p : Bool × Bool => allowedLeft j p.1 ∧ allowedRight j p.2)
  have hmin' : ∀ own, ∀ p ∈ admissible,
      cost j (minimum j own).1 own (minimum j own).2 ≤ cost j p.1 own p.2 := by
    intro own p hp
    exact hmin j own p (Finset.mem_filter.mp hp).2
  have hactual : (choice (j.val - 1), choice (j.val + 1)) ∈ admissible :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadmissible j⟩
  rw [rank_certification_measure_of_choice hTables choice j]
  exact rank_winner_profile_measure_lt_natural_half hTables hn j admissible (minimum j) hmin'
    (choice j.val) (hwinner j) (choice (j.val - 1), choice (j.val + 1)) hactual

end BurnsideX.Proof
