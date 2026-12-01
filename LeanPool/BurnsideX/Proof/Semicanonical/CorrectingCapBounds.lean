/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.BoundedFragments
public import LeanPool.BurnsideX.Proof.Semicanonical.BandLaws
public import LeanPool.BurnsideX.ART.Word.OccurrenceIntersection
public import Mathlib.Tactic.Linarith

/-! # One and two old correcting caps

An aligned fractional trace in an old free cap loses less than fifteen
periods. The actual middle trace is bounded in the original word. These
estimates are shared by prefix, subword and periodic endpoint normalization.
They require only the preceding Core laws.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A literal old free cap adds at most fifteen to a fractional-power bound. -/
theorem not_hasLargeRankPower_append_powerFreeModulo_cap (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (P E B : FreeGroup (Fin m))
    (hword : B.toWord = P.toWord ++ E.toWord)
    (hP : ¬HasLargeRankPower n s κ P)
    (hE : IsPowerFreeModulo n (s - 1) 15 E) :
    ¬HasLargeRankPower n s (κ + 15) B := by
  intro hlarge
  obtain ⟨a, _, _, ha, K, u, hperiod, hu, hlong⟩ :=
    (hasLargeRankPower_iff n s (κ + 15) B).mp hlarge
  obtain ⟨L, R, hLR⟩ := hu
  have hocc : B.toWord = L ++ u ++ R := hLR.symm
  have htotal := congrArg List.length hocc
  have htotal' := congrArg List.length hword
  simp only [List.length_append] at htotal htotal'
  by_cases hbefore : L.length + u.length < P.toWord.length
  · have huP : u <:+: P.toWord := isInfix_of_literal_interval_containment
      B.toWord L u R [] P.toWord E.toWord hocc
      (by simpa only [List.nil_append] using hword)
      (by simp only [List.length_nil]; omega) (by simp only [List.length_nil]; omega)
    have hsmall := rank_fractional_infix_length_le_of_bounded n s (by omega) hs κ P a
      hP ha K u huP hperiod
    have hnonneg : (0 : ℚ) ≤ 15 * (a.toWord.length : ℚ) :=
      mul_nonneg (by norm_num) (Nat.cast_nonneg _)
    rw [add_mul] at hlong
    linarith only [hsmall, hlong, hnonneg]
  · obtain ⟨x, y, z, hpieces, hx, hy, hz, _, _⟩ :=
      exists_positioned_three_intersection B.toWord L u R P.toWord E.toWord [] hocc
        (by simpa only [List.append_nil] using hword) (by omega) (by omega)
    have hz0 : z = [] := List.length_eq_zero_iff.mp (by
      have hlen := hz.length_le
      simp only [List.length_nil] at hlen
      omega)
    have hxU : x <:+: u := by
      rw [hpieces]
      exact List.infix_append_left.trans List.infix_append_left
    have hyU : y <:+: u := by
      rw [hpieces]
      exact List.infix_append_right.trans List.infix_append_left
    have hxb := rank_fractional_infix_length_le_of_bounded n s (by omega) hs κ P a
      hP ha K x hx (hxU.trans hperiod)
    have hyb := rank_fractional_infix_length_lt_of_powerFreeModulo m n hm hn hbound s hs
      hprev a E ha 15 K hE y hy (hyU.trans hperiod)
    have hyQ : (y.length : ℚ) < 15 * (a.toWord.length : ℚ) := by exact_mod_cast hyb
    have hlen := congrArg List.length hpieces
    simp only [hz0, List.length_append, List.length_nil, Nat.add_zero] at hlen
    have hlenQ : (u.length : ℚ) = (x.length : ℚ) + y.length := by exact_mod_cast hlen
    rw [add_mul] at hlong
    linarith only [hlong, hxb, hyQ, hlenQ]

/-- The same estimate at the left end, retaining the reversed rank phase. -/
theorem not_hasLargeRankPower_powerFreeModulo_cap_append (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (E P B : FreeGroup (Fin m))
    (hword : B.toWord = E.toWord ++ P.toWord)
    (hP : ¬HasLargeRankPower n s κ P)
    (hE : IsPowerFreeModulo n (s - 1) 15 E) :
    ¬HasLargeRankPower n s (κ + 15) B := by
  have hPinv : ¬HasLargeRankPower n s κ P⁻¹ := by
    intro h
    have h' := h.inv_of_core n s (by omega) hs hprev
    rw [inv_inv] at h'
    exact hP h'
  have hEinv := IsPowerFreeModulo.inv_upto hprev hE
  have hBinv := not_hasLargeRankPower_append_powerFreeModulo_cap m n hm hn hbound s hs
    hprev κ P⁻¹ E⁻¹ B⁻¹ (by
      simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append] using
        congrArg FreeGroup.invRev hword) hPinv hEinv
  intro h
  exact hBinv (h.inv_of_core n s (by omega) hs hprev)

/-- Two actual old free caps add at most thirty. This is a literal bound,
and does not assume the enclosed word or either cap is a new canonical word. -/
theorem not_hasLargeRankPower_of_powerFreeModulo_caps (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (D P E B : FreeGroup (Fin m))
    (hword : B.toWord = D.toWord ++ P.toWord ++ E.toWord)
    (hP : ¬HasLargeRankPower n s κ P)
    (hD : IsPowerFreeModulo n (s - 1) 15 D)
    (hE : IsPowerFreeModulo n (s - 1) 15 E) :
    ¬HasLargeRankPower n s (κ + 30) B := by
  have hred : FreeGroup.IsReduced (D.toWord ++ P.toWord) := by
    have h := FreeGroup.isReduced_toWord (x := B)
    rw [hword] at h
    exact h.left_of_append
  have hDP : (D * P).toWord = D.toWord ++ P.toWord := by
    rw [FreeGroup.toWord_mul, hred.reduce_eq]
  have hfirst := not_hasLargeRankPower_powerFreeModulo_cap_append m n hm hn hbound s hs
    hprev κ D P (D * P) hDP hP hD
  have hsecond := not_hasLargeRankPower_append_powerFreeModulo_cap m n hm hn hbound s hs
    hprev (κ + 15) (D * P) E B (by rw [hDP]; exact hword) hfirst hE
  simpa only [show κ + 15 + 15 = κ + 30 by ring] using hsecond

end BurnsideX.Proof
