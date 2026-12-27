/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.LogisticFixedPointInterface.Basic
public import LeanPool.LogisticFixedPointInterface.Interval
import LeanPool.ColdFrontMeasured.Attenuation

/-! # Logistic fixed-point interface: degeneracy and kills

No single fixed-point, multiplier, or effective
parameter readout across systems returns width, by
explicit witness pairs with equal readouts and
different widths. Kill criteria are exact: a fixed
point above sharp or at or above one, a multiplier
below sharp or at or above two, an effective
parameter above sharp or at or below zero, a
fixed-point-multiplier pair off the consistency
relation, and disjoint recovered intervals each exclude the corresponding
candidate. A fixed-point readout excludes a supplied candidate width when
its recovered width differs. The single-readout obstruction is derived
from `LeanPool.ColdFrontMeasured.attenuation_not_identifiable`.
-/

namespace LeanPool.LogisticFixedPointInterface

public section

theorem witness_effR_left : effR 4 1 0 = 4 :=
  effR_zero (by decide)

theorem witness_effR_right : effR 8 1 1 = 4 := by unfold effR; grind

theorem witness_xStar_left : xStar 4 1 0 = 3 / 4 := by
  rw [xStar_eq, witness_effR_left]
  grind

theorem witness_xStar_right : xStar 8 1 1 = 3 / 4 := by
  rw [xStar_eq, witness_effR_right]
  grind

theorem witness_mult_left : multOf 4 1 0 = -2 := by
  unfold multOf
  rw [witness_effR_left]
  grind

theorem witness_mult_right : multOf 8 1 1 = -2 := by
  unfold multOf
  rw [witness_effR_right]
  grind

private theorem no_effR_width_inverse :
    ¬ ∃ f : Rat → Rat, ∀ R H sigma : Rat,
      0 < R → 0 < H → 0 ≤ sigma → f (effR R H sigma) = sigma := by
  rintro ⟨recover, hrecover⟩
  have hleft : effR (ColdFrontMeasured.bounceOf 2) 1 (1 / 3) =
      ColdFrontMeasured.rEff 2 (1 / 3) := by
    unfold effR ColdFrontMeasured.rEff ColdFrontMeasured.atten ColdFrontMeasured.bounceOf
    grind
  have hright : effR (ColdFrontMeasured.bounceOf 3) 1 1 =
      ColdFrontMeasured.rEff 3 1 := by
    unfold effR ColdFrontMeasured.rEff ColdFrontMeasured.atten ColdFrontMeasured.bounceOf
    grind
  obtain ⟨hleftRead, hrightRead, _, hWidth⟩ := ColdFrontMeasured.attenuation_not_identifiable
  have hleftRecover := hrecover _ 1 (1 / 3) (by unfold ColdFrontMeasured.bounceOf; grind : 0 < ColdFrontMeasured.bounceOf 2)
    (by decide) (by grind)
  have hrightRecover := hrecover _ 1 1 (by unfold ColdFrontMeasured.bounceOf; grind : 0 < ColdFrontMeasured.bounceOf 3)
    (by decide) (by grind)
  rw [hleft, hleftRead] at hleftRecover
  rw [hright, hrightRead] at hrightRecover
  exact hWidth (hleftRecover.symm.trans hrightRecover)

theorem degeneracy_obstruction :
    (¬ ∃ f : Rat → Rat, ∀ R H sigma : Rat,
        0 < R → 0 < H → 0 ≤ sigma →
        f (xStar R H sigma) = sigma)
      ∧ (¬ ∃ f : Rat → Rat, ∀ R H sigma : Rat,
          0 < R → 0 < H → 0 ≤ sigma →
          f (multOf R H sigma) = sigma)
      ∧ (¬ ∃ f : Rat → Rat, ∀ R H sigma : Rat,
          0 < R → 0 < H → 0 ≤ sigma →
          f (effR R H sigma) = sigma) := by
  refine ⟨?_, ?_, no_effR_width_inverse⟩
  · rintro ⟨recover, hrecover⟩
    exact no_effR_width_inverse ⟨fun parameter => recover (fixedPt parameter), hrecover⟩
  · rintro ⟨recover, hrecover⟩
    exact no_effR_width_inverse ⟨fun parameter => recover (2 - parameter), hrecover⟩

theorem falsification_kill_criteria {R H sigma : Rat}
    (hR : 0 < R) (hH : 0 < H) (hs : 0 ≤ sigma) :
    (∀ x : Rat, sharpFixed R < x → ∀ b : Rat, 0 ≤ b →
        xStar R H b ≠ x)
      ∧ (∀ x : Rat, 1 ≤ x → ∀ b : Rat, 0 ≤ b →
          xStar R H b ≠ x)
      ∧ (∀ m : Rat, m < sharpMult R → ∀ b : Rat, 0 ≤ b →
          multOf R H b ≠ m)
      ∧ (∀ m : Rat, 2 ≤ m → ∀ b : Rat, 0 ≤ b →
          multOf R H b ≠ m)
      ∧ (∀ t : Rat, R < t → ∀ b : Rat, 0 ≤ b →
          effR R H b ≠ t)
      ∧ (∀ t : Rat, t ≤ 0 → ∀ b : Rat, 0 ≤ b →
          effR R H b ≠ t)
      ∧ (∀ x m : Rat, (1 - x) * (2 - m) ≠ 1 →
          ∀ b : Rat, 0 ≤ b →
            ¬ (xStar R H b = x ∧ multOf R H b = m))
      ∧ (∀ R2 H2 y : Rat, 0 < R2 → 0 < H2 →
          recSigmaX R2 H2 y ≠ sigma →
          xStar R2 H2 sigma ≠ y)
      ∧ (∀ R2 H2 lo1 hi1 lo2 hi2 : Rat,
          0 < R2 → 0 < H2 →
          recHi R H lo1 < recLo R2 H2 hi2 →
          ¬ (lo1 ≤ xStar R H sigma ∧ xStar R H sigma ≤ hi1
            ∧ lo2 ≤ xStar R2 H2 sigma
            ∧ xStar R2 H2 sigma ≤ hi2)) := by
  refine ⟨fun x hx b hb h => ?_, fun x hx b hb h => ?_,
    fun m hm b hb h => ?_, fun m hm b hb h => ?_,
    fun t ht b hb h => ?_, fun t ht b hb h => ?_,
    fun x m hm b hb h => ?_,
    fun R2 H2 y hR2 hH2 hy h => ?_,
    fun R2 H2 lo1 hi1 lo2 hi2 hR2 hH2 hdisj =>
      disjoint_falsifies hR hH hR2 hH2 hs hdisj⟩
  · have hle := xStar_le_sharp hR hH hb
    grind
  · have hlt := xStar_lt_one hR hH hb
    grind
  · have hge := multOf_ge_sharp hR hH hb
    grind
  · have hlt := multOf_lt_two hR hH hb
    grind
  · have hle := effR_le hR hH hb
    grind
  · have hpos := effR_pos hR hH hb
    grind
  · have hrel := xStar_mult_relation hR hH hb
    rw [h.1, h.2] at hrel
    exact hm hrel
  · apply hy
    rw [← h]
    exact recSigmaX_xStar hR2 hH2 hs

theorem capstone_logistic_fixed_point_interface
    {R H sigma : Rat}
    (hR : 3 < R) (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 < sigma3 R H ∧ sigma3 R H < sigma1 R H
      ∧ (sigma < sigma3 R H → 3 < effR R H sigma
          ∧ multOf R H sigma < -1)
      ∧ (sigma3 R H < sigma → sigma < sigma1 R H →
          1 < effR R H sigma ∧ effR R H sigma < 3
            ∧ Rat.abs (multOf R H sigma) < 1
            ∧ 0 < xStar R H sigma)
      ∧ (sigma1 R H < sigma → effR R H sigma < 1
          ∧ xStar R H sigma < 0 ∧ 1 < multOf R H sigma)
      ∧ recSigmaX R H (xStar R H sigma) = sigma
      ∧ (1 - xStar R H sigma) * (2 - multOf R H sigma) = 1
      ∧ (¬ ∃ f : Rat → Rat, ∀ R' H' sigma' : Rat,
          0 < R' → 0 < H' → 0 ≤ sigma' →
          f (xStar R' H' sigma') = sigma') := by
  have hR0 : (0 : Rat) < R := by grind
  refine ⟨sigma3_pos hH hR, sigma3_lt_sigma1 hH hR,
    fun h => ⟨(overstable_iff hH hs).mpr h,
      (multOf_lt_neg_one_iff hR0 hH hs).mpr h⟩,
    fun h3 h1 => by
      have hstable := (stable_iff hR0 hH hs).mpr ⟨h3, h1⟩
      exact ⟨hstable.1, hstable.2,
        (absMult_lt_one_iff hR0 hH hs).mpr ⟨h3, h1⟩,
        (xStar_pos_iff hR0 hH hs).mpr h1⟩,
    fun h => ⟨(extinction_iff hH hs).mpr h,
      (xStar_neg_iff hR0 hH hs).mpr h,
      (multOf_gt_one_iff hR0 hH hs).mpr h⟩,
    recSigmaX_xStar hR0 hH hs,
    xStar_mult_relation hR0 hH hs,
    degeneracy_obstruction.1⟩

end

end LeanPool.LogisticFixedPointInterface
