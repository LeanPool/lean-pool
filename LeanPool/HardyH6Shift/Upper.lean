/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yizhe Sun
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

public import Mathlib.Analysis.Complex.MeanValue
public import LeanPool.HardyH6Shift.Core
public import LeanPool.HardyH6Shift.HarmonicSOS
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Certified $H^6(\mathbb{D})$ and $H^4(\mathbb{D})$ Backward-Shift Upper Bounds (`Upper.lean`)

Integrates the pointwise harmonic-SOS certificates over circles `|z| = r < 1` via Cauchy's
mean-value theorem (`DiffContOnCl.circleAverage`) and takes the radial supremum to prove:

1. `h6_backwardShift_normPow_le`: `‖B f‖_{H^6}^6 ≤ (4088731 / 1000000) * ‖f‖_{H^6}^6`.
2. `h6_backwardShift_norm_le`: `‖B f‖_{H^6} ≤ (1264536656320 / 1000000000000) * ‖f‖_{H^6}`.
3. `h4_backwardShift_normPow_le`: `‖B f‖_{H^4}^4 ≤ ((1 + √5) / 2) * ‖f‖_{H^4}^4`.
-/

@[expose] public section

open Complex Metric Real Set MeasureTheory
open scoped Topology

namespace HardyH6Shift

section HarmonicMeanValueAndUpper

/-- Mean value vanishing of `Re((g z - 1)^k)` for holomorphic `g` with `g 0 = 1`. -/
lemma circleAverage_re_sub_one_pow_eq_zero {g : ℂ → ℂ} {r : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hg0 : g 0 = 1) :
    Real.circleAverage (fun z => ((g z - 1) ^ k).re) 0 r = 0 := by
  have hsub : closedBall (0 : ℂ) r ⊆ Metric.ball 0 1 := closedBall_subset_ball hr1
  have hd : DifferentiableOn ℂ (fun z => (g z - 1) ^ k) (Metric.ball 0 1) :=
    DifferentiableOn.fun_pow (hg.fun_sub (differentiableOn_const 1)) k
  have hdiff : DiffContOnCl ℂ (fun z => (g z - 1) ^ k) (Metric.ball 0 |r|) := by
    rw [abs_of_nonneg hr0]
    exact ⟨hd.mono (ball_subset_ball hr1.le),
      hd.continuousOn.mono (closure_ball_subset_closedBall.trans hsub)⟩
  have hint : CircleIntegrable (fun z => (g z - 1) ^ k) 0 r :=
    ContinuousOn.circleIntegrable hr0 (hd.continuousOn.mono (sphere_subset_closedBall.trans hsub))
  have hcomm := Complex.reCLM.circleAverage_comp_comm hint
  have hmean := hdiff.circleAverage
  have h0 : (g 0 - 1) ^ k = 0 := by rw [hg0, sub_self, zero_pow (by omega)]
  have hcomp : (Complex.reCLM ∘ fun z => (g z - 1) ^ k) = fun z => ((g z - 1) ^ k).re := rfl
  rw [hcomp] at hcomm
  rw [hcomm, hmean, h0]
  simp

private lemma circleIntegrable_and_circleAverage_h6HarmonicPoly {g : ℂ → ℂ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hg0 : g 0 = 1) :
    CircleIntegrable (fun z => h6HarmonicPoly (g z).re (g z).im) 0 r ∧
      Real.circleAverage (fun z => h6HarmonicPoly (g z).re (g z).im) 0 r = 0 := by
  have hsub : closedBall (0 : ℂ) r ⊆ Metric.ball 0 1 := closedBall_subset_ball hr1
  have hint_pow : ∀ k : ℕ, CircleIntegrable (fun z => ((g z - 1) ^ k).re) 0 r := fun k => by
    refine ContinuousOn.circleIntegrable hr0 ?_
    have hc : ContinuousOn (fun z => (g z - 1) ^ k) (Metric.sphere 0 r) :=
      (DifferentiableOn.fun_pow (hg.fun_sub (differentiableOn_const 1)) k).continuousOn.mono
        (sphere_subset_closedBall.trans hsub)
    exact Complex.continuous_re.comp_continuousOn hc
  have hzero : ∀ k : ℕ, 1 ≤ k →
      Real.circleAverage (fun z => ((g z - 1) ^ k).re) 0 r = 0 := fun k hk =>
    circleAverage_re_sub_one_pow_eq_zero hk hr0 hr1 hg hg0
  have hrew : (fun z => h6HarmonicPoly (g z).re (g z).im) =
      fun z =>
        ((((((33023438257 : ℝ) / 500000000) * ((g z - 1) ^ 1).re
          + ((-27462529119 : ℝ) / 1000000000) * ((g z - 1) ^ 2).re)
          + ((1315774881 : ℝ) / 200000000) * ((g z - 1) ^ 3).re)
          + ((-267562843 : ℝ) / 1000000000) * ((g z - 1) ^ 4).re)
          + ((-38021471 : ℝ) / 1000000000) * ((g z - 1) ^ 5).re)
          + ((-1297393 : ℝ) / 500000000) * ((g z - 1) ^ 6).re := by
    ext z; exact h6HarmonicPoly_eq_re_complex (g z)
  rw [hrew]
  have h1 := circleIntegrable_const_mul ((33023438257 : ℝ) / 500000000) (hint_pow 1)
  have h2 := circleIntegrable_const_mul ((-27462529119 : ℝ) / 1000000000) (hint_pow 2)
  have h3 := circleIntegrable_const_mul ((1315774881 : ℝ) / 200000000) (hint_pow 3)
  have h4 := circleIntegrable_const_mul ((-267562843 : ℝ) / 1000000000) (hint_pow 4)
  have h5 := circleIntegrable_const_mul ((-38021471 : ℝ) / 1000000000) (hint_pow 5)
  have h6 := circleIntegrable_const_mul ((-1297393 : ℝ) / 500000000) (hint_pow 6)
  refine ⟨circleIntegrable_add (circleIntegrable_add (circleIntegrable_add
    (circleIntegrable_add (circleIntegrable_add h1 h2) h3) h4) h5) h6, ?_⟩
  rw [Real.circleAverage_fun_add (circleIntegrable_add (circleIntegrable_add (circleIntegrable_add
    (circleIntegrable_add h1 h2) h3) h4) h5) h6,
    Real.circleAverage_fun_add (circleIntegrable_add (circleIntegrable_add (circleIntegrable_add h1
      h2) h3) h4) h5,
    Real.circleAverage_fun_add (circleIntegrable_add (circleIntegrable_add h1 h2) h3) h4,
    Real.circleAverage_fun_add (circleIntegrable_add h1 h2) h3,
    Real.circleAverage_fun_add h1 h2]
  have hsmul : ∀ (c : ℝ) (k : ℕ), 1 ≤ k →
      Real.circleAverage (fun z => c * ((g z - 1) ^ k).re) 0 r = 0 := by
    intro c k hk
    have hfun : (fun z => c * ((g z - 1) ^ k).re) = c • (fun z => ((g z - 1) ^ k).re) := rfl
    rw [hfun, Real.circleAverage_smul, hzero k hk, smul_zero]
  rw [hsmul _ 1 (by omega), hsmul _ 2 (by omega), hsmul _ 3 (by omega),
    hsmul _ 4 (by omega), hsmul _ 5 (by omega), hsmul _ 6 (by omega)]
  ring

/-- Circle average of `h6HarmonicPoly (g z).re (g z).im` vanishes on `|z| = r` whenever `g 0 = 1`.
-/
lemma circleAverage_h6HarmonicPoly_eq_zero {g : ℂ → ℂ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hg0 : g 0 = 1) :
    Real.circleAverage (fun z => h6HarmonicPoly (g z).re (g z).im) 0 r = 0 :=
  (circleIntegrable_and_circleAverage_h6HarmonicPoly hr0 hr1 hg hg0).2

lemma complex_norm_pow_six (w : ℂ) : ‖w‖ ^ 6 = (w.re ^ 2 + w.im ^ 2) ^ 3 := by
  have h : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  calc ‖w‖ ^ 6 = (‖w‖ ^ 2) ^ 3 := by ring
    _ = (w.re ^ 2 + w.im ^ 2) ^ 3 := by rw [h]

lemma complex_norm_pow_four (w : ℂ) : ‖w‖ ^ 4 = (w.re ^ 2 + w.im ^ 2) ^ 2 := by
  have h : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  calc ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 := by ring
    _ = (w.re ^ 2 + w.im ^ 2) ^ 2 := by rw [h]

/-- **Main Theorem — Certified $H^6(\mathbb{D})$ Operator-Norm Upper Bound:**
For every holomorphic function `f ∈ H^6(𝔻)`,
`‖B f‖_{H^6}^6 ≤ (4088731 / 1000000) * ‖f‖_{H^6}^6`. -/
theorem h6_backwardShift_normPow_le {f : ℂ → ℂ} (hf : MemHardyP 6 f) :
    hardyNormPow 6 (backwardShift f) ≤ ((4088731 : ℝ) / 1000000) * hardyNormPow 6 f := by
  have hB := memHardyP_and_hardyNormPow_backwardShift_eq (m := 3) (by omega) hf
  rw [hB.2.2]
  by_cases hf0 : f 0 = 0
  · have hfeq : (fun z => f z - f 0) = f := by ext z; simp [hf0]
    rw [hfeq]
    have hnn := hardyNormPow_nonneg hf
    nlinarith
  · let g : ℂ → ℂ := fun z => f z / f 0
    have hg : DifferentiableOn ℂ g (Metric.ball 0 1) := hf.1.div_const (f 0)
    have hg0 : g 0 = 1 := div_self hf0
    refine csSup_le ⟨circleMeanPow (fun z => f z - f 0) 6 0, ⟨0, by simp, rfl⟩⟩ ?_
    rintro y ⟨r, ⟨hr0, hr1⟩, rfl⟩
    have hsub : closedBall (0 : ℂ) r ⊆ Metric.ball 0 1 := closedBall_subset_ball hr1
    have hg_cont : ContinuousOn g (Metric.sphere 0 r) :=
      hg.continuousOn.mono (sphere_subset_closedBall.trans hsub)
    have hint1 : CircleIntegrable (fun z => ‖g z‖ ^ 6) 0 r :=
      ContinuousOn.circleIntegrable hr0 (hg_cont.norm.pow 6)
    have hint2 : CircleIntegrable (fun z => ‖g z - 1‖ ^ 6) 0 r :=
      ContinuousOn.circleIntegrable hr0 ((hg_cont.sub continuousOn_const).norm.pow 6)
    obtain ⟨hint3, hmean⟩ := circleIntegrable_and_circleAverage_h6HarmonicPoly hr0 hr1 hg hg0
    have hnonneg : 0 ≤ Real.circleAverage
        (fun z => ((4088731 : ℝ) / 1000000) * ‖g z‖ ^ 6 - ‖g z - 1‖ ^ 6 -
          h6HarmonicPoly (g z).re (g z).im) 0 r := by
      refine Real.circleAverage_nonneg_of_nonneg fun z _ => ?_
      have hpt := h6_harmonic_sos_pointwise_nonneg (g z).re (g z).im
      have h1 : ‖g z‖ ^ 6 = ((g z).re ^ 2 + (g z).im ^ 2) ^ 3 := complex_norm_pow_six (g z)
      have h2 : ‖g z - 1‖ ^ 6 = (((g z).re - 1) ^ 2 + (g z).im ^ 2) ^ 3 := by
        simpa using complex_norm_pow_six (g z - 1)
      rw [h1, h2]
      exact hpt
    rw [Real.circleAverage_fun_sub (circleIntegrable_sub (circleIntegrable_const_mul _ hint1)
      hint2) hint3,
      Real.circleAverage_fun_sub (circleIntegrable_const_mul _ hint1) hint2,
      hmean, sub_zero] at hnonneg
    have hsm : (fun z => ((4088731 : ℝ) / 1000000) * ‖g z‖ ^ 6) =
        ((4088731 : ℝ) / 1000000) • (fun z => ‖g z‖ ^ 6) := rfl
    rw [hsm, Real.circleAverage_smul, smul_eq_mul] at hnonneg
    have hg_bound : circleMeanPow (fun z => g z - 1) 6 r ≤
        ((4088731 : ℝ) / 1000000) * circleMeanPow g 6 r := by
      unfold circleMeanPow; linarith
    have hscale_num : circleMeanPow (fun z => f z - f 0) 6 r =
        ‖f 0‖ ^ 6 * circleMeanPow (fun z => g z - 1) 6 r := by
      unfold circleMeanPow
      have hfun : (fun z => ‖f z - f 0‖ ^ 6) = (‖f 0‖ ^ 6) • (fun z => ‖g z - 1‖ ^ 6) := by
        ext z
        simp only [Pi.smul_apply, smul_eq_mul, g]
        rw [← mul_pow, ← norm_mul, mul_sub, mul_div_cancel₀ _ hf0, mul_one]
      rw [hfun, Real.circleAverage_smul, smul_eq_mul]
    have hscale_den : circleMeanPow f 6 r = ‖f 0‖ ^ 6 * circleMeanPow g 6 r := by
      unfold circleMeanPow
      have hfun : (fun z => ‖f z‖ ^ 6) = (‖f 0‖ ^ 6) • (fun z => ‖g z‖ ^ 6) := by
        ext z
        simp only [Pi.smul_apply, smul_eq_mul, g]
        rw [← mul_pow, ← norm_mul, mul_div_cancel₀ _ hf0]
      rw [hfun, Real.circleAverage_smul, smul_eq_mul]
    calc circleMeanPow (fun z => f z - f 0) 6 r
        = ‖f 0‖ ^ 6 * circleMeanPow (fun z => g z - 1) 6 r := hscale_num
      _ ≤ ‖f 0‖ ^ 6 * (((4088731 : ℝ) / 1000000) * circleMeanPow g 6 r) :=
          mul_le_mul_of_nonneg_left hg_bound (by positivity)
      _ = ((4088731 : ℝ) / 1000000) * circleMeanPow f 6 r := by rw [hscale_den]; ring
      _ ≤ ((4088731 : ℝ) / 1000000) * hardyNormPow 6 f := by
          gcongr
          exact circleMeanPow_le_hardyNormPow hf hr0 hr1

/-- **Operator Norm Form:**
For every `f ∈ H^6(𝔻)`, `‖B f‖_{H^6} ≤ (1264536656320 / 1000000000000) * ‖f‖_{H^6}`. -/
theorem h6_backwardShift_norm_le {f : ℂ → ℂ} (hf : MemHardyP 6 f) :
    hardyNorm 6 (backwardShift f) ≤
      ((1264536656320 : ℝ) / 1000000000000) * hardyNorm 6 f := by
  have hB := (memHardyP_and_hardyNormPow_backwardShift_eq (m := 3) (by omega) hf).2.1
  have hpow := h6_backwardShift_normPow_le hf
  have hnn_f := hardyNormPow_nonneg hf
  have hnn_B := hardyNormPow_nonneg hB
  have hcub : ((4088731 : ℝ) / 1000000) ≤ ((1264536656320 : ℝ) / 1000000000000) ^ (6 : ℕ) := by
    norm_num
  have hstep : hardyNormPow 6 (backwardShift f) ≤
      ((1264536656320 : ℝ) / 1000000000000) ^ (6 : ℕ) * hardyNormPow 6 f :=
    hpow.trans (mul_le_mul_of_nonneg_right hcub hnn_f)
  have hroot : (((1264536656320 : ℝ) / 1000000000000) ^ (6 : ℕ)) ^ ((6 : ℝ)⁻¹) =
      (1264536656320 : ℝ) / 1000000000000 := by
    simpa using Real.pow_rpow_inv_natCast (x := (1264536656320 : ℝ) / 1000000000000)
      (n := 6) (by positivity) (by norm_num)
  unfold hardyNorm
  calc (hardyNormPow 6 (backwardShift f)) ^ ((6 : ℝ)⁻¹)
      ≤ (((1264536656320 : ℝ) / 1000000000000) ^ (6 : ℕ) * hardyNormPow 6 f) ^ ((6 : ℝ)⁻¹) :=
        Real.rpow_le_rpow hnn_B hstep (by positivity)
    _ = (((1264536656320 : ℝ) / 1000000000000) ^ (6 : ℕ)) ^ ((6 : ℝ)⁻¹) *
          (hardyNormPow 6 f) ^ ((6 : ℝ)⁻¹) :=
        Real.mul_rpow (by positivity) hnn_f
    _ = ((1264536656320 : ℝ) / 1000000000000) * (hardyNormPow 6 f) ^ ((6 : ℝ)⁻¹) := by
        rw [hroot]

/-- **Single-Square $H^4(\mathbb{D})$ Golden-Ratio Upper Bound:**
For every `f ∈ H^4(𝔻)`, `‖B f‖_{H^4}^4 ≤ φ * ‖f‖_{H^4}^4` where `φ = (1 + √5) / 2`. -/
theorem h4_backwardShift_normPow_le {f : ℂ → ℂ} (hf : MemHardyP 4 f) :
    hardyNormPow 4 (backwardShift f) ≤ ((1 + Real.sqrt 5) / 2) * hardyNormPow 4 f := by
  set φ : ℝ := (1 + Real.sqrt 5) / 2
  have hφ_eq : φ ^ 2 = φ + 1 := by
    dsimp only [φ]
    have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hφ_gt : 1 < φ := by
    dsimp only [φ]
    have hs : (2 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hB := memHardyP_and_hardyNormPow_backwardShift_eq (m := 2) (by omega) hf
  rw [hB.2.2]
  by_cases hf0 : f 0 = 0
  · have hfeq : (fun z => f z - f 0) = f := by ext z; simp [hf0]
    rw [hfeq]
    have hnn := hardyNormPow_nonneg hf
    nlinarith
  · let g : ℂ → ℂ := fun z => f z / f 0
    have hg : DifferentiableOn ℂ g (Metric.ball 0 1) := hf.1.div_const (f 0)
    have hg0 : g 0 = 1 := div_self hf0
    refine csSup_le ⟨circleMeanPow (fun z => f z - f 0) 4 0, ⟨0, by simp, rfl⟩⟩ ?_
    rintro y ⟨r, ⟨hr0, hr1⟩, rfl⟩
    have hsub : closedBall (0 : ℂ) r ⊆ Metric.ball 0 1 := closedBall_subset_ball hr1
    have hg_cont : ContinuousOn g (Metric.sphere 0 r) :=
      hg.continuousOn.mono (sphere_subset_closedBall.trans hsub)
    have hint1 : CircleIntegrable (fun z => ‖g z‖ ^ 4) 0 r :=
      ContinuousOn.circleIntegrable hr0 (hg_cont.norm.pow 4)
    have hint2 : CircleIntegrable (fun z => ‖g z - 1‖ ^ 4) 0 r :=
      ContinuousOn.circleIntegrable hr0 ((hg_cont.sub continuousOn_const).norm.pow 4)
    have hint_p1 : CircleIntegrable (fun z => ((g z - 1) ^ 1).re) 0 r :=
      ContinuousOn.circleIntegrable hr0
        (Complex.continuous_re.comp_continuousOn ((hg_cont.sub continuousOn_const).pow 1))
    have hint_p2 : CircleIntegrable (fun z => ((g z - 1) ^ 2).re) 0 r :=
      ContinuousOn.circleIntegrable hr0
        (Complex.continuous_re.comp_continuousOn ((hg_cont.sub continuousOn_const).pow 2))
    let U4 : ℂ → ℝ := fun z =>
      (8 * φ + 4) * ((g z - 1) ^ 1).re - 2 * (φ + 1) * ((g z - 1) ^ 2).re
    have hint3 : CircleIntegrable U4 0 r :=
      circleIntegrable_sub (circleIntegrable_const_mul _ hint_p1) (circleIntegrable_const_mul _
        hint_p2)
    have hU4_zero : Real.circleAverage U4 0 r = 0 := by
      dsimp only [U4]
      rw [Real.circleAverage_fun_sub (circleIntegrable_const_mul _ hint_p1)
        (circleIntegrable_const_mul _ hint_p2)]
      have h1 : Real.circleAverage (fun z => (8 * φ + 4) * ((g z - 1) ^ 1).re) 0 r = 0 := by
        have hsm : (fun z => (8 * φ + 4) * ((g z - 1) ^ 1).re) =
            (8 * φ + 4) • (fun z => ((g z - 1) ^ 1).re) := rfl
        rw [hsm, Real.circleAverage_smul,
          circleAverage_re_sub_one_pow_eq_zero (by omega) hr0 hr1 hg hg0, smul_zero]
      have h2 : Real.circleAverage (fun z => 2 * (φ + 1) * ((g z - 1) ^ 2).re) 0 r = 0 := by
        have hsm : (fun z => 2 * (φ + 1) * ((g z - 1) ^ 2).re) =
            (2 * (φ + 1)) • (fun z => ((g z - 1) ^ 2).re) := rfl
        rw [hsm, Real.circleAverage_smul,
          circleAverage_re_sub_one_pow_eq_zero (by omega) hr0 hr1 hg hg0, smul_zero]
      rw [h1, h2, sub_zero]
    have hnonneg : 0 ≤ Real.circleAverage (fun z => φ * ‖g z‖ ^ 4 - ‖g z - 1‖ ^ 4 - U4 z) 0 r := by
      refine Real.circleAverage_nonneg_of_nonneg fun z _ => ?_
      have hpt := h4_harmonic_sos_golden_ratio_reproof φ (g z).re (g z).im hφ_eq hφ_gt
      have h1 : ‖g z‖ ^ 4 = ((g z).re ^ 2 + (g z).im ^ 2) ^ 2 := complex_norm_pow_four (g z)
      have h2 : ‖g z - 1‖ ^ 4 = (((g z).re - 1) ^ 2 + (g z).im ^ 2) ^ 2 := by
        simpa using complex_norm_pow_four (g z - 1)
      have h3 : U4 z =
          (8 * φ + 4) * ((g z).re - 1) -
            2 * (φ + 1) * (((g z).re - 1) ^ 2 - (g z).im ^ 2) := by
        dsimp only [U4]
        simp only [pow_one, pow_two, Complex.mul_re, Complex.sub_re, Complex.sub_im,
          Complex.one_re, Complex.one_im]
        ring
      rw [h1, h2, h3]
      exact hpt
    rw [Real.circleAverage_fun_sub (circleIntegrable_sub (circleIntegrable_const_mul _ hint1)
      hint2) hint3,
      Real.circleAverage_fun_sub (circleIntegrable_const_mul _ hint1) hint2,
      hU4_zero, sub_zero] at hnonneg
    have hsm : (fun z => φ * ‖g z‖ ^ 4) = φ • (fun z => ‖g z‖ ^ 4) := rfl
    rw [hsm, Real.circleAverage_smul, smul_eq_mul] at hnonneg
    have hg_bound : circleMeanPow (fun z => g z - 1) 4 r ≤ φ * circleMeanPow g 4 r := by
      unfold circleMeanPow; linarith
    have hscale_num : circleMeanPow (fun z => f z - f 0) 4 r =
        ‖f 0‖ ^ 4 * circleMeanPow (fun z => g z - 1) 4 r := by
      unfold circleMeanPow
      have hfun : (fun z => ‖f z - f 0‖ ^ 4) = (‖f 0‖ ^ 4) • (fun z => ‖g z - 1‖ ^ 4) := by
        ext z
        simp only [Pi.smul_apply, smul_eq_mul, g]
        rw [← mul_pow, ← norm_mul, mul_sub, mul_div_cancel₀ _ hf0, mul_one]
      rw [hfun, Real.circleAverage_smul, smul_eq_mul]
    have hscale_den : circleMeanPow f 4 r = ‖f 0‖ ^ 4 * circleMeanPow g 4 r := by
      unfold circleMeanPow
      have hfun : (fun z => ‖f z‖ ^ 4) = (‖f 0‖ ^ 4) • (fun z => ‖g z‖ ^ 4) := by
        ext z
        simp only [Pi.smul_apply, smul_eq_mul, g]
        rw [← mul_pow, ← norm_mul, mul_div_cancel₀ _ hf0]
      rw [hfun, Real.circleAverage_smul, smul_eq_mul]
    calc circleMeanPow (fun z => f z - f 0) 4 r
        = ‖f 0‖ ^ 4 * circleMeanPow (fun z => g z - 1) 4 r := hscale_num
      _ ≤ ‖f 0‖ ^ 4 * (φ * circleMeanPow g 4 r) :=
          mul_le_mul_of_nonneg_left hg_bound (by positivity)
      _ = φ * circleMeanPow f 4 r := by rw [hscale_den]; ring
      _ ≤ φ * hardyNormPow 4 f :=
          mul_le_mul_of_nonneg_left (circleMeanPow_le_hardyNormPow hf hr0 hr1) (by linarith)

end HarmonicMeanValueAndUpper

/-- Non-vacuity witness: applying `h6_backwardShift_norm_le` to `f(z) = z`. -/
example :
    hardyNorm 6 (backwardShift (fun z : ℂ => z)) ≤
      ((1264536656320 : ℝ) / 1000000000000) * hardyNorm 6 (fun z : ℂ => z) := by
  have hdc : DiffContOnCl ℂ (fun z : ℂ => z) (Metric.ball 0 1) :=
    ⟨differentiableOn_id, continuousOn_id⟩
  exact h6_backwardShift_norm_le (hardyNormPow_even_eq_circleMeanPow_one 3 hdc).1

end HardyH6Shift
