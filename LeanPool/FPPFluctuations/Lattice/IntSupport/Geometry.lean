/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import Mathlib.Algebra.Order.Round
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPFluctuations.Lattice.Convex.Reduced
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Scale and rounding estimates for the correction to a concatenated crossing. -/

public section

open CurvatureVariance Filter

namespace FPPLattice

theorem int_support_scale_bounds (μ : PtNorm 1) (K : ℝ) (hK : 1 ≤ K)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hcmp : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j)) :
    Tendsto (fun j => scaleR μ (n j) (t j)) atTop atTop ∧
      ∃ U : ℝ, 0 < U ∧ ∀ᶠ j in atTop, scaleR μ (n j) (t j) ^ 2 ≤ U * n j := by
  obtain ⟨c, C, hc, hC, hbound⟩ :=
    envelopeB_bounds μ (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num)
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have h₁ := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hnR
  constructor
  · apply tendsto_atTop_mono' _ _ (h₁.const_mul_atTop (div_pos hc hK₀))
    filter_upwards [hcmp, hnR.eventually_ge_atTop 1] with j hj hjn
    have hl := (hbound (t j) ((ht j).trans (by norm_num)) 1 (n j) le_rfl hjn).1
    simp only [one_pow, mul_one] at hl
    change c / K * (n j : ℝ) ^ (1 / 10 : ℝ) ≤ scaleR μ (n j) (t j)
    rw [div_mul_eq_mul_div, div_le_iff₀ hK₀]
    exact (hl.trans hj).trans_eq (mul_comm ..)
  · refine ⟨C ^ 2, by positivity, ?_⟩
    filter_upwards [hnR.eventually_ge_atTop 1] with j hjn
    have hu := (hbound (t j) ((ht j).trans (by norm_num)) 1 (n j) le_rfl hjn).2
    simp only [one_pow, mul_one] at hu
    have hR : scaleR μ (n j) (t j) ≤ envelopeB μ (1 / 10) 1 (n j) (t j) := by
      simpa only [scaleRA_one] using
        scaleRA_le_envelopeB μ (by norm_num : (0 : ℝ) < 1 / 10) one_pos hjn (t j)
    calc
      _ ≤ (C * Real.sqrt (n j)) ^ 2 :=
        pow_le_pow_left₀ (scaleR_spec μ (zero_lt_one.trans_le hjn) _).1.le (hR.trans hu) 2
      _ = C ^ 2 * n j := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem int_support_duration_bounds {H : ℚ} (hH : 0 ≤ H) (n : ℕ) :
    (intDuration H n : ℝ) ≤ (H : ℝ) * n ∧
      (H : ℝ) * n - 1 < (intDuration H n : ℝ) := by
  have hf : 0 ≤ ⌊(H : ℝ) * n⌋ := Int.floor_nonneg.mpr (mul_nonneg (by exact_mod_cast hH)
    (Nat.cast_nonneg _))
  have hm : (intDuration H n : ℤ) = ⌊(H : ℝ) * n⌋ := Int.toNat_of_nonneg hf
  have hmr : (intDuration H n : ℝ) = (⌊(H : ℝ) * n⌋ : ℤ) := by exact_mod_cast hm
  rw [hmr]
  exact ⟨Int.floor_le _, by linarith only [Int.lt_floor_add_one ((H : ℝ) * n)]⟩

theorem int_support_reduced_chord_le (μ : PtNorm 1) {n q w t : ℝ}
    (hn : 0 < n) (hq : 0 < q) (hw : 0 < w) (heq : n * secondDiff μ t (w / n) = q)
    (m : ℕ) (hm : 0 < (m : ℝ)) (k : ℤ)
    (hd : |((k : ℝ) - t * m) / w| ≤ (m : ℝ) / n) :
    (m : ℝ) * slopeCost μ ((k : ℝ) / m) ≤
      scLinear μ t (symmSecant μ t (w / n)) (vtx m k) + q * ((m : ℝ) / n) := by
  let r : ℝ := (m : ℝ) / n
  let d : ℝ := ((k : ℝ) - t * m) / w
  have hr : 0 < r := div_pos hm hn
  have hnr : n * r = m := mul_div_cancel₀ _ hn.ne'
  have hwd : w * d = (k : ℝ) - t * m := mul_div_cancel₀ _ hw.ne'
  have hsec : 0 < secondDiff μ t (w / n) := by
    rw [← mul_pos_iff_of_pos_left hn, heq]
    exact hq
  have hred := int_reduced_norm μ hn hq hw hr t d heq
  rw [hnr, hwd, add_sub_cancel] at hred
  have hpt : μ.val (pt2 m (k : ℝ)) = (m : ℝ) * slopeCost μ ((k : ℝ) / m) := by
    have e : (m : ℝ) • pt2 1 ((k : ℝ) / m) = pt2 m (k : ℝ) := by
      rw [apGeom_pt2_smul, mul_one, mul_div_cancel₀ _ hm.ne']
    rw [← e, map_smul_eq_mul, Real.norm_of_nonneg hm.le]
    rfl
  rw [hpt] at hred
  have hdr : |d / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_one hr]
    exact hd
  have hbound := ((reducedSlopeCost_bounds μ (div_pos hw hn) hsec).2.2.2.1 _ hdr).trans hdr
  have h := (le_abs_self _).trans hbound
  have h' := mul_le_mul_of_nonneg_left h hr.le
  rw [mul_one, ← hred, div_le_iff₀ hq] at h'
  simp only [scLinear, vtx, Int.cast_natCast]
  change _ ≤ _ + q * r
  linarith only [h', mul_comm q r]

theorem int_support_timeFactor_le {r R : ℝ} (hr : 0 ≤ r) (hR : r ≤ R) :
    intTimeFactor r ≤ 1 + R := by
  rw [intTimeFactor]
  split_ifs with h
  · have hh := Real.rpow_le_rpow hr h (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [Real.one_rpow] at hh
    linarith only [hh, hr, hR]
  · have hrt : Real.sqrt r ≤ r := by
      have hsq : r ≤ r ^ 2 := by nlinarith only [sq_nonneg (r - 1), le_of_not_ge h]
      have hh := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hr] at hh
    linarith only [hrt, hR]

end FPPLattice

end
