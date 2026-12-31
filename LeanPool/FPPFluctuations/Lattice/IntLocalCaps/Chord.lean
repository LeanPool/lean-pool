/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntPair
import LeanPool.FPPFluctuations.Lattice.Convex.Reduced
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Free-cost and physical-slope bounds for the long portion of a cap. -/

public section

namespace FPPLattice

open CurvatureVariance
open scoped NNReal ENNReal

theorem intCaps_abs_height_le {t w X : ℝ} {i j : ℤ} {m : ℕ}
    (ht : |t| ≤ 1) (hw : 0 < w) (hX : |((j : ℝ) - i - t * m) / w| ≤ X)
    (hfit : X * w ≤ m) :
    |(j : ℝ) - i| ≤ 2 * m := by
  rw [abs_div, abs_of_pos hw, div_le_iff₀ hw] at hX
  have ht' : |t * (m : ℝ)| ≤ m := by
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ m from Nat.cast_nonneg m)]
    exact mul_le_of_le_one_left (Nat.cast_nonneg m) ht
  have h := abs_add_le ((j : ℝ) - i - t * m) (t * m)
  rw [sub_add_cancel] at h
  linarith only [h, hX, hfit, ht']

theorem intCaps_chord_norm (μ : PtNorm 1) {n q w t : ℝ} (hn : 0 < n) (hq : 0 < q)
    (hw : 0 < w) (heq : n * secondDiff μ t (w / n) = q)
    (a i j : ℤ) (m : ℕ) (hm : 0 < (m : ℝ))
    (hX : |((j : ℝ) - i - t * m) / w| ≤ (m : ℝ) / n) :
    (m : ℝ) * slopeCost μ (((j : ℝ) - i) / m) ≤
      scLinear μ t (symmSecant μ t (w / n)) (vtx (a + m) j - vtx a i) + (m : ℝ) / n * q := by
  let r := (m : ℝ) / n
  let x := ((j : ℝ) - i - t * m) / w
  have hr : 0 < r := div_pos hm hn
  have hnr : n * r = m := mul_div_cancel₀ _ hn.ne'
  have hwx : w * x = (j : ℝ) - i - t * m := mul_div_cancel₀ _ hw.ne'
  have hpt : μ.val (pt2 (n * r) (t * (n * r) + w * x)) =
      (m : ℝ) * slopeCost μ (((j : ℝ) - i) / m) := by
    rw [hnr, hwx, show t * (m : ℝ) + ((j : ℝ) - i - t * m) = j - i by ring]
    have e : pt2 (m : ℝ) ((j : ℝ) - i) =
        (m : ℝ) • pt2 1 (((j : ℝ) - i) / m) := by
      rw [apGeom_pt2_smul, mul_one, mul_div_cancel₀ _ hm.ne']
    rw [e, map_smul_eq_mul, Real.norm_of_nonneg hm.le]
    rfl
  have hlin : n * r * slopeCost μ t + symmSecant μ t (w / n) * (w * x) =
      scLinear μ t (symmSecant μ t (w / n)) (vtx (a + m) j - vtx a i) := by
    rw [hnr, hwx]
    simp only [scLinear, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
      add_sub_cancel_left, Int.cast_natCast, Int.cast_sub]
  have hd : 0 < secondDiff μ t (w / n) := by
    rw [← mul_pos_iff_of_pos_left hn, heq]
    exact hq
  have hs : |x / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr, one_mul]
    exact hX
  have hb := (reducedSlopeCost_bounds μ (div_pos hw hn) hd).2.2.2.1 (x / r) hs
  have hh := (int_reduced_norm μ hn hq hw hr t x heq)
  rw [hpt, hlin] at hh
  have h := (abs_le.mp hb).2.trans hs
  have hbound := mul_le_mul_of_nonneg_left h hr.le
  rw [mul_one, ← hh] at hbound
  have ht := (div_le_iff₀ hq).mp hbound
  linarith only [ht]

theorem intCaps_chord_error {q A v r x : ℝ} (hq : 0 < q) (hA : 0 < A)
    (hr : 1 ≤ r) (hx : |x| ≤ r) :
    A * q * v ^ 2 * (intTimeFactor r + Real.sqrt |x|) ≤ 2 * A * v ^ 2 * r * q := by
  have ht : intTimeFactor r ≤ r := by
    rcases hr.eq_or_lt with he | h
    · simp [← he, intTimeFactor]
    · rw [intTimeFactor, ite_eq_right h.not_ge]
      exact Real.sqrt_le_self_iff.mpr (Or.inr hr)
  have hs := (Real.sqrt_le_sqrt hx).trans (Real.sqrt_le_self_iff.mpr (Or.inr hr))
  calc
    _ ≤ A * q * v ^ 2 * (r + r) :=
      mul_le_mul_of_nonneg_left (add_le_add ht hs) (by positivity)
    _ = _ := by ring

end FPPLattice

end
