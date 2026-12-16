/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Record.Trial
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Symm
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Scale separation at a failure and the ordinary lower tail when the width is macroscopic. -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice MeasureTheory ProbabilityTheory
  Filter Set
open scoped NNReal ENNReal Topology

theorem upperLower_failure_small {q C η : ℝ} (hq : 0 < q) (hC : 0 < C) (hη : 0 < η) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {n A x Q : ℝ}, 1 ≤ n → B ≤ A → 1 ≤ x →
      q * A * x ≤ Q → Q ≤ C * n →
      Q ≤ C * (Real.sqrt (n * Real.log (2 + n)) + Real.sqrt (n * x) + x) →
      x ≤ η * n ∧ Q ≤ η * n := by
  let d := min 1 (η / (4 * C))
  have hd : 0 < d := lt_min one_pos (by positivity)
  have hd₁ : d ≤ 1 := min_le_left _ _
  have hdη : 4 * C * d ≤ η := by
    have hh := (le_div_iff₀ (show 0 < 4 * C by positivity)).mp
      (min_le_right 1 (η / (4 * C)))
    linarith only [hh, show d * (4 * C) = 4 * C * d by ring]
  have hlog : (fun n : ℝ => Real.log (2 + n)) =o[atTop] (fun n => n) := by
    have hid : Real.log =o[atTop] (fun n : ℝ => n) := by
      simpa only [Real.rpow_one] using isLittleO_log_rpow_atTop (r := 1) one_pos
    have h := hid.comp_tendsto (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id)
    have ho : (fun n : ℝ => 2 + n) =O[atTop] (fun n => n) := by
      refine Asymptotics.IsBigO.of_bound 3 ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with n hn
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by
        positivity)]
      linarith
    exact h.trans_isBigO ho
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlog.bound (sq_pos_of_pos hd))
  let B := max 1 (max (C / (q * η)) (max (C / (q * d ^ 2)) (C * max 1 N / q)))
  refine ⟨B, le_max_left _ _, ?_⟩
  intro n A x Q hn hA hx hAx hQlin hQ
  have hn₀ := zero_lt_one.trans_le hn
  have hA₁ := (le_max_left 1 _).trans hA
  have hAη : C ≤ q * η * A := by
    have hh := (div_le_iff₀ (mul_pos hq hη)).mp ((le_max_left _ _).trans ((le_max_right _ _).trans
      hA))
    simpa only [mul_comm A] using hh
  have hAd : C ≤ q * d ^ 2 * A := by
    have hh := (div_le_iff₀ (mul_pos hq (sq_pos_of_pos hd))).mp
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hA)))
    simpa only [mul_comm A] using hh
  have hAx' (e : ℝ) (he : 0 < e) (h : C ≤ q * e * A) : x ≤ e * n := by
    have hh := mul_le_mul_of_nonneg_right h hn₀.le
    apply (le_of_mul_le_mul_left _ (mul_pos hq (zero_lt_one.trans_le hA₁)))
    nlinarith only [hAx, hQlin, hh, show q * e * A * n = (q * A) * (e * n) by ring]
  refine ⟨hAx' η hη hAη, hQ.trans ?_⟩
  have hnN : N ≤ n := by
    have hh := (div_le_iff₀ hq).mp ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hA)))
    have hh' := (le_mul_of_one_le_right (show 0 ≤ q * A by positivity) hx).trans hAx
    refine (le_max_right 1 N).trans ?_
    apply le_of_mul_le_mul_left _ hC
    linarith only [hh, hh', hQlin, show A * q = q * A by ring]
  have hlogn : Real.log (2 + n) ≤ d ^ 2 * n := by
    have hh := hN n hnN
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn₀.le] at hh
    exact (le_abs_self _).trans hh
  have hx' := hAx' (d ^ 2) (sq_pos_of_pos hd) hAd
  have hsqrt {r : ℝ} (hr : r ≤ d ^ 2 * n) : Real.sqrt (n * r) ≤ d * n := by
    rw [← Real.sqrt_sq (show 0 ≤ d * n by positivity)]
    exact Real.sqrt_le_sqrt (by nlinarith only [mul_le_mul_of_nonneg_left hr hn₀.le])
  have hx'' : x ≤ d * n := hx'.trans (mul_le_mul_of_nonneg_right
    (by nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hd₁)]) hn₀.le)
  have hsum : Real.sqrt (n * Real.log (2 + n)) + Real.sqrt (n * x) + x ≤ 4 * d * n := by
    linarith only [hsqrt hlogn, hsqrt hx', hx'', mul_nonneg hd.le hn₀.le]
  nlinarith only [mul_le_mul_of_nonneg_left hsum hC.le, mul_le_mul_of_nonneg_right hdη hn₀.le]

/-- At width at least `ε n`, the ordinary lower tail already controls the endpoint deviation. -/
theorem upperLower_measure_wide (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (n : ℕ) (y : ℤ) (A x Q w : ℝ), 1 ≤ n →
      |(y : ℝ)| ≤ n → B ≤ A → 1 ≤ x → 0 ≤ Q → ε * n ≤ w →
      (A * x) ^ 2 * w ≤ Q ^ 2 →
      P {ω | (passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n) < -(Q / 4)} ≤
        ENNReal.ofReal (Real.exp (-x) / 2) := by
  obtain ⟨C, hC, htail⟩ := measure_abs_passageTime_sub_integral_gt_le F hF.assumptionW
  obtain ⟨_, _, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F hF.assumptionW
  refine ⟨max 1 (32 * C / Real.sqrt ε), le_max_left _ _, ?_⟩
  intro n y A x Q w hn hy hA hx hQ hw hwidth
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp := zero_lt_one.trans_le hn₁
  have hx₀ := zero_lt_one.trans_le hx
  have hA₀ := zero_lt_one.trans_le ((le_max_left _ _).trans hA)
  have hAx : 0 ≤ A * x := by positivity
  have hε₀ := Real.sqrt_pos.2 hε
  have hAQ : 32 * C ≤ A * Real.sqrt ε := (div_le_iff₀ hε₀).mp ((le_max_right _ _).trans hA)
  have hQ' : A * Real.sqrt ε * (x * Real.sqrt n) ≤ Q := by
    have h := Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hw (sq_nonneg (A * x))).trans hwidth)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hAx, Real.sqrt_mul hε.le, Real.sqrt_sq hQ] at h
    convert h using 1
    ring
  have hQbound : 8 * C * (x * Real.sqrt n) ≤ Q / 4 := by
    nlinarith only [hQ', mul_le_mul_of_nonneg_right hAQ (show 0 ≤ x * Real.sqrt n by positivity)]
  have hnorm : ‖point (vtx n y) - point (0 : Vertex 1)‖ ≤ 2 * n := by
    have h := reg_vtx_norm_sub_le 0 (n : ℤ) 0 y
    simp only [show vtx 0 0 = (0 : Vertex 1) by rfl, Int.cast_zero, Int.cast_natCast, sub_zero,
      abs_of_nonneg hnp.le] at h
    linarith only [h, hy]
  have hroot : Real.sqrt (‖point (vtx n y) - point (0 : Vertex 1)‖ * (2 * x)) ≤
      2 * (x * Real.sqrt n) := by
    rw [← Real.sqrt_sq (show 0 ≤ 2 * (x * Real.sqrt n) by positivity)]
    apply Real.sqrt_le_sqrt
    have hh := mul_le_mul_of_nonneg_right hnorm (show 0 ≤ 2 * x by positivity)
    have hxx : x ≤ x ^ 2 := by nlinarith only [mul_nonneg hx₀.le (sub_nonneg.mpr hx)]
    have hh' := mul_le_mul_of_nonneg_left hxx hnp.le
    rw [mul_pow, mul_pow, Real.sq_sqrt hnp.le]
    nlinarith only [hh, hh']
  have hxN : 2 * x ≤ 2 * (x * Real.sqrt n) := by
    have hs := Real.one_le_sqrt.mpr hn₁
    nlinarith only [mul_le_mul_of_nonneg_left hs hx₀.le]
  have hdiff : (0 : Vertex 1) ≠ vtx n y := by
    intro h
    have hh := congrArg Prod.fst h
    change (0 : ℤ) = (n : ℤ) at hh
    omega
  have hcenter := (hmean P hP μ hμ 0 (vtx n y) hdiff).1
  have hpoint : point (vtx (n : ℤ) y) = pt2 (n : ℝ) (y : ℝ) := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · exact Int.cast_natCast n
    · ext i
      fin_cases i
      rfl
  rw [point_zero, sub_zero, hpoint, timeConstant_pt2_eq_mul_slopeCost μ hnp] at hcenter
  refine ((measure_mono ?_).trans (htail P hP 0 (vtx n y) hdiff (2 * x) (by linarith))).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · intro ω hω
    have hh := neg_le_abs ((passageTime ω 0 (vtx n y) : ℝ) - ∫ ω', (passageTime ω' 0 (vtx n y) : ℝ)
      ∂P)
    change (passageTime ω 0 (vtx n y) : ℝ) - _ < _ at hω
    change C * (Real.sqrt (_ * (2 * x)) + 2 * x) <
      |(passageTime ω 0 (vtx n y) : ℝ) - ∫ ω', (passageTime ω' 0 (vtx n y) : ℝ) ∂P|
    nlinarith only [hQbound, hcenter, hh, hω,
      mul_le_mul_of_nonneg_left (add_le_add hroot hxN) hC.le,
      mul_nonneg hC.le (show 0 ≤ x * Real.sqrt n by positivity)]
  · have he : 2 ≤ Real.exp x := by linarith only [Real.add_one_le_exp x, hx]
    have h := mul_le_mul_of_nonneg_right he (Real.exp_nonneg (-(2 * x)))
    rw [← Real.exp_add, show x + -(2 * x) = -x by ring] at h
    linarith only [h]

end FPPCurvature
