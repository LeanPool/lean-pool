/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Radius
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Sizes
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Asymptotic
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Scale comparisons for the centre and window estimates. -/

public section

open MeasureTheory Filter
open scoped NNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Along the slope chart, the two types of cut height are eventually within the polynomial
ranges of the option and centre estimates. -/
theorem typA_sample_geometry (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (h₀ : ℝ) (hh₀ : h₀ < 1 / 10000) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ t : ℝ, |t| ≤ 1 →
      let n : ℝ := (k : ℝ) ^ 20
      (respShift μ k t : ℝ) ≤ n ^ 3 / 2 ∧
      n ^ (h₀ / 20000) * scaleW μ n t ≤ n ^ 3 ∧ 1 ≤ Real.log n := by
  obtain ⟨_, _, hg⟩ := scaleR_growth F hU P hP μ hμ 1 le_rfl
  obtain ⟨K, hK, hOne⟩ := profileCost_scaleR_one_upper μ
  obtain ⟨k₀, hSpan⟩ := repair_eventually_pow_nat (p := 20) (by decide)
    (eventually_ge_atTop (max (Real.exp 1) (4 * K ^ 2)))
  refine ⟨max 1 k₀, ?_⟩
  intro k hk t ht
  dsimp only
  let L : ℝ := (k : ℝ) ^ 19
  let n : ℝ := (k : ℝ) ^ 20
  have hk₁ : 1 ≤ k := (le_max_left ..).trans hk
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
  have hn : 1 ≤ n := one_le_pow₀ hkR
  have hL : 1 ≤ L := one_le_pow₀ hkR
  have hnL : L ≤ n := pow_le_pow_right₀ hkR (by decide)
  have hnK : 4 * K ^ 2 ≤ n := (le_max_right ..).trans (hSpan k ((le_max_right ..).trans hk))
  have hW (s : ℝ) (hs : 1 ≤ s) : scaleW μ s t ≤ K ^ 2 * s := by
    have H := (hg t ht 1 s le_rfl hs).2.1
    rw [div_one] at H
    exact repair_scaleW_upper_linear (zero_le_one.trans hs)
      (FPPLattice.Provider.scaleR_spec μ (zero_lt_one.trans_le hs) t).1.le
      (H.trans (mul_le_mul_of_nonneg_left (hOne t (ht.trans (by norm_num))) (Real.sqrt_nonneg _)))
  refine ⟨?_, ?_, (Real.le_log_iff_exp_le (zero_lt_one.trans_le hn)).mpr ?_⟩
  · calc
      _ ≤ scaleW μ L t := repair_respShift_le μ k t
      _ ≤ K ^ 2 * L := hW L hL
      _ ≤ (n / 4) * n :=
        mul_le_mul (by linarith only [hnK]) hnL (by positivity) (by positivity)
      _ ≤ n ^ 3 / 2 := by
        have hsq : n ^ 2 ≤ n ^ 3 := pow_le_pow_right₀ hn (by decide)
        nlinarith only [hsq, sq_nonneg n]
  · have hpow : n ^ (h₀ / 20000) ≤ n := by
      conv_rhs => rw [← Real.rpow_one n]
      exact Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hh₀])
    calc
      _ ≤ n * (K ^ 2 * n) :=
        mul_le_mul hpow (hW n hn) (scaleW_pos μ (zero_lt_one.trans_le hn) t).le (by positivity)
      _ ≤ n * (n * n) := by
        gcongr
        linarith only [hnK, sq_nonneg K]
      _ = _ := by ring
  · exact (le_max_left ..).trans (hSpan k ((le_max_right ..).trans hk))

/-- The lower growth estimate for the height scale, obtained by squaring the time-scale estimate. -/
theorem typA_scaleW_lower {μ : PtNorm 1} {t g L r : ℝ}
    (hg : 0 ≤ g) (hL : 0 < L) (hr : 0 ≤ r)
    (h : g * (r / L) ^ (1 / 10 : ℝ) * scaleR μ L t ≤ scaleR μ r t) :
    g ^ 2 * (r / L) ^ (1 / 5 : ℝ) * scaleW μ L t ≤ scaleW μ r t := by
  have hR := (FPPLattice.Provider.scaleR_spec μ hL t).1.le
  have hrL := div_nonneg hr hL.le
  have hsq := pow_le_pow_left₀ (mul_nonneg (mul_nonneg hg (Real.rpow_nonneg hrL _)) hR) h 2
  rw [scaleW, scaleW]
  have hpow : ((r / L) ^ (1 / 10 : ℝ)) ^ (2 : ℕ) = (r / L) ^ (1 / 5 : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hrL]
    norm_num
  simpa only [mul_pow, hpow] using hsq

end FPPCurvature
