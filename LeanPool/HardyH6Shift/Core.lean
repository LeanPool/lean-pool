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
public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Integral.Prod
public import LeanPool.HardyH6Shift.Defs
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hardy Space $H^p(\mathbb{D})$ Core, Radial Monotonicity & Backward-Shift Identity (`Core.lean`)

Proves the analytic Hardy-space foundations directly from Mathlib's Poisson integral formula
(`DiffContOnCl.circleAverage_poissonKernel_smul`), removable-singularity theory (`dslope`),
and Fubini's theorem (`MeasureTheory.integral_integral_swap`):

1. `circleAverage_norm_sq_mono`, `circleMeanPow_even_mono`,
`hardyNormPow_even_eq_circleMeanPow_one`:
   radial monotonicity of even-$p$ circle means `M_{2m}(f, r)^{2m}` and boundary evaluation
   for functions continuous on the closed unit disk.
2. `memHardyP_and_hardyNormPow_backwardShift_eq`:
   for every `f ∈ H^{2m}(𝔻)` (`m ≥ 1`), `B f ∈ H^{2m}(𝔻)` and
   `‖B f‖_{H^{2m}}^{2m} = ‖f - f(0)‖_{H^{2m}}^{2m}`.
-/

@[expose] public section

open Complex Metric Real Set MeasureTheory
open scoped Topology

namespace HardyH6Shift

section BackwardShiftBasic

lemma backwardShift_eq_dslope (f : ℂ → ℂ) : backwardShift f = dslope f 0 := by
  ext z
  by_cases hz : z = 0
  · simp [backwardShift, hz]
  · simp [backwardShift, hz, dslope_of_ne, slope_def_field]

lemma backwardShift_of_ne (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    backwardShift f z = (f z - f 0) / z := by
  simp [backwardShift, hz]

end BackwardShiftBasic

section CircleIntegrableHelpers

lemma circleIntegrable_const_mul {f : ℂ → ℝ} {r : ℝ} (c : ℝ) (hf : CircleIntegrable f 0 r) :
    CircleIntegrable (fun z => c * f z) 0 r :=
  IntervalIntegrable.const_mul hf c

lemma circleIntegrable_add {f g : ℂ → ℝ} {r : ℝ}
    (hf : CircleIntegrable f 0 r) (hg : CircleIntegrable g 0 r) :
    CircleIntegrable (fun z => f z + g z) 0 r :=
  IntervalIntegrable.add hf hg

lemma circleIntegrable_sub {f g : ℂ → ℝ} {r : ℝ}
    (hf : CircleIntegrable f 0 r) (hg : CircleIntegrable g 0 r) :
    CircleIntegrable (fun z => f z - g z) 0 r :=
  IntervalIntegrable.sub hf hg

end CircleIntegrableHelpers

section RadialMonotonicity

lemma circleMeanPow_nonneg (f : ℂ → ℂ) (p : ℕ) (r : ℝ) :
    0 ≤ circleMeanPow f p r := by
  unfold circleMeanPow
  exact Real.circleAverage_nonneg_of_nonneg (fun z _ => by positivity)

lemma hardyNormPow_nonneg {p : ℕ} {f : ℂ → ℂ} (hf : MemHardyP p f) :
    0 ≤ hardyNormPow p f := by
  refine le_trans (circleMeanPow_nonneg f p 0) ?_
  exact le_csSup hf.2 ⟨0, by simp, rfl⟩

lemma circleMeanPow_le_hardyNormPow {p : ℕ} {f : ℂ → ℂ} (hf : MemHardyP p f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    circleMeanPow f p r ≤ hardyNormPow p f :=
  le_csSup hf.2 ⟨r, ⟨hr0, hr1⟩, rfl⟩

/-- Poisson kernel nonnegativity on `sphere 0 R` for `w ∈ ball 0 R`. -/
lemma poissonKernel_nonneg_on_sphere {R : ℝ} {w z : ℂ} (hR : 0 < R)
    (hw : w ∈ Metric.ball (0 : ℂ) R) (hz : z ∈ Metric.sphere (0 : ℂ) R) :
    0 ≤ poissonKernel 0 w z := by
  rw [poissonKernel_def]
  have hzn : ‖z - 0‖ = R := by simpa [mem_sphere_iff_norm] using hz
  have hwn : ‖w - 0‖ < R := by simpa [mem_ball_iff_norm] using hw
  have hnum : 0 ≤ ‖z - 0‖ ^ 2 - ‖w - 0‖ ^ 2 := by
    rw [hzn]
    nlinarith [norm_nonneg (w - 0)]
  exact div_nonneg hnum (sq_nonneg _)

/-- Circle average of the Poisson kernel `poissonKernel 0 w` on `sphere 0 R` equals `1`. -/
lemma circleAverage_poissonKernel_eq_one {R : ℝ} {w : ℂ} (hR : 0 < R)
    (hw : w ∈ Metric.ball (0 : ℂ) R) :
    Real.circleAverage (poissonKernel 0 w) 0 R = 1 := by
  have hconst : DiffContOnCl ℂ (fun _ : ℂ => (1 : ℂ)) (Metric.ball 0 R) :=
    (differentiableOn_const (1 : ℂ)).diffContOnCl
  have hp := hconst.circleAverage_poissonKernel_smul hw
  have hre : (Real.circleAverage (poissonKernel 0 w • fun _ : ℂ => (1 : ℂ)) 0 R).re = 1 := by
    rw [hp]; simp
  have hcont : ContinuousOn (poissonKernel 0 w) (Metric.sphere 0 |R|) := by
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    have hnot : w ∉ Metric.sphere (0 : ℂ) |R| := by
      rw [abs_of_pos hR]
      intro hmem
      have h1 : ‖w‖ < R := by simpa [mem_ball_iff_norm] using hw
      have h2 : ‖w‖ = R := by simpa [mem_sphere_iff_norm] using hmem
      linarith
    exact Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hnot)
  have hint : CircleIntegrable (fun z => (poissonKernel 0 w z : ℂ)) 0 R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    rw [← abs_of_pos hR]
    exact Complex.continuous_ofReal.comp_continuousOn hcont
  have hsmul : (poissonKernel 0 w • fun _ : ℂ => (1 : ℂ)) = fun z => (poissonKernel 0 w z : ℂ) := by
    ext z; simp [Complex.real_smul]
  rw [hsmul] at hre
  have hcomm := Complex.reCLM.circleAverage_comp_comm hint
  have hcomp : (Complex.reCLM ∘ fun z => (poissonKernel 0 w z : ℂ)) = poissonKernel 0 w := by
    ext z; simp
  rw [hcomp] at hcomm
  rw [hcomm]
  exact hre

/-- Pointwise subharmonic inequality for `‖h w‖ ^ 2`:
`‖h w‖ ^ 2 ≤ circleAverage (fun z => poissonKernel 0 w z * ‖h z‖ ^ 2) 0 R`. -/
lemma norm_sq_le_circleAverage_poissonKernel_mul_norm_sq {R : ℝ} {w : ℂ} {h : ℂ → ℂ}
    (hR : 0 < R) (hh : DiffContOnCl ℂ h (Metric.ball 0 R)) (hw : w ∈ Metric.ball (0 : ℂ) R) :
    ‖h w‖ ^ 2 ≤ Real.circleAverage (fun z => poissonKernel 0 w z * ‖h z‖ ^ 2) 0 R := by
  have hnot : w ∉ Metric.sphere (0 : ℂ) |R| := by
    rw [abs_of_pos hR]
    intro hmem
    have h1 : ‖w‖ < R := by simpa [mem_ball_iff_norm] using hw
    have h2 : ‖w‖ = R := by simpa [mem_sphere_iff_norm] using hmem
    linarith
  have hP_cont : ContinuousOn (poissonKernel 0 w) (Metric.sphere 0 R) := by
    rw [poissonKernel_eq_re_herglotzRieszKernel, ← abs_of_pos hR]
    exact Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hnot)
  have hh_cont : ContinuousOn h (Metric.sphere 0 R) :=
    hh.continuousOn.mono (sphere_subset_closedBall.trans_eq (closure_ball 0 hR.ne').symm)
  have hnonneg : 0 ≤ Real.circleAverage (fun z => poissonKernel 0 w z * ‖h z - h w‖ ^ 2) 0 R := by
    refine Real.circleAverage_nonneg_of_nonneg fun z hz => ?_
    rw [abs_of_pos hR] at hz
    exact mul_nonneg (poissonKernel_nonneg_on_sphere hR hw hz) (sq_nonneg _)
  have hint1 : CircleIntegrable (fun z => poissonKernel 0 w z * ‖h z‖ ^ 2) 0 R :=
    ContinuousOn.circleIntegrable hR.le (hP_cont.mul (hh_cont.norm.pow 2))
  have hint2 : CircleIntegrable (fun z => poissonKernel 0 w z * ((starRingEnd ℂ) (h w) * h z).re) 0
    R := by
    refine ContinuousOn.circleIntegrable hR.le (hP_cont.mul ?_)
    exact Complex.continuous_re.comp_continuousOn (continuousOn_const.mul hh_cont)
  have hint3 : CircleIntegrable (fun z => poissonKernel 0 w z * ‖h w‖ ^ 2) 0 R :=
    ContinuousOn.circleIntegrable hR.le (hP_cont.mul continuousOn_const)
  have hexp : (fun z => poissonKernel 0 w z * ‖h z - h w‖ ^ 2) =
      fun z => (poissonKernel 0 w z * ‖h z‖ ^ 2 + poissonKernel 0 w z * ‖h w‖ ^ 2) -
        2 * (poissonKernel 0 w z * ((starRingEnd ℂ) (h w) * h z).re) := by
    ext z
    have hns : ‖h z - h w‖ ^ 2 = ‖h z‖ ^ 2 + ‖h w‖ ^ 2 - 2 * ((starRingEnd ℂ) (h w) * h z).re := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply, Complex.mul_re]
      ring
    rw [hns]
    ring
  rw [hexp, Real.circleAverage_fun_sub (circleIntegrable_add hint1 hint3)
    (circleIntegrable_const_mul 2 hint2),
    Real.circleAverage_fun_add hint1 hint3] at hnonneg
  have hcross_int : CircleIntegrable (fun z => (starRingEnd ℂ) (h w) * (poissonKernel 0 w z • h z))
    0 R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    exact continuousOn_const.mul (hP_cont.smul hh_cont)
  have hcross_eval :
      Real.circleAverage (fun z => poissonKernel 0 w z * ((starRingEnd ℂ) (h w) * h z).re) 0 R =
        ‖h w‖ ^ 2 := by
    have hfun : (fun z => poissonKernel 0 w z * ((starRingEnd ℂ) (h w) * h z).re) =
        Complex.reCLM ∘ (fun z => (starRingEnd ℂ) (h w) * (poissonKernel 0 w z • h z)) := by
      ext z
      simp [Complex.real_smul, Complex.mul_re]
      ring
    rw [hfun, Complex.reCLM.circleAverage_comp_comm hcross_int]
    have hsmul_pull : (fun z => (starRingEnd ℂ) (h w) * (poissonKernel 0 w z • h z)) =
        (starRingEnd ℂ) (h w) • (poissonKernel 0 w • h) := by
      ext z; simp [Pi.smul_apply, smul_eq_mul]
    rw [hsmul_pull, Real.circleAverage_smul, hh.circleAverage_poissonKernel_smul hw]
    simp [Complex.reCLM_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re]
  have hconst_eval : Real.circleAverage (fun z => poissonKernel 0 w z * ‖h w‖ ^ 2) 0 R = ‖h w‖ ^
    2 := by
    have hfun : (fun z => poissonKernel 0 w z * ‖h w‖ ^ 2) = ‖h w‖ ^ 2 • poissonKernel 0 w := by
      ext z; simp [smul_eq_mul, mul_comm]
    rw [hfun, Real.circleAverage_smul, circleAverage_poissonKernel_eq_one hR hw, smul_eq_mul,
      mul_one]
  have htwo_eval :
      Real.circleAverage (fun z => 2 * (poissonKernel 0 w z * ((starRingEnd ℂ) (h w) * h z).re)) 0
        R =
        2 * ‖h w‖ ^ 2 := by
    have hfun : (fun z => 2 * (poissonKernel 0 w z * ((starRingEnd ℂ) (h w) * h z).re)) =
        (2 : ℝ) • (fun z => poissonKernel 0 w z * ((starRingEnd ℂ) (h w) * h z).re) := by
      ext z; simp
    rw [hfun, Real.circleAverage_smul, hcross_eval, smul_eq_mul]
  rw [hconst_eval, htwo_eval] at hnonneg
  linarith

/-- Symmetry of the Poisson kernel on concentric circles `|w| = r < R = |z|`:
`poissonKernel 0 (circleMap 0 r θ) (circleMap 0 R φ) = poissonKernel 0 (r : ℂ) (circleMap 0 R (φ -
θ))`. -/
lemma poissonKernel_circleMap_rotation {r R : ℝ} (hr : 0 ≤ r) (hR : 0 < R) (θ φ : ℝ) :
    poissonKernel 0 (circleMap 0 r θ) (circleMap 0 R φ) =
      poissonKernel 0 (r : ℂ) (circleMap 0 R (φ - θ)) := by
  simp only [poissonKernel_def, sub_zero, circleMap, zero_add]
  have hnorm1 : ‖(R : ℂ) * cexp ((φ : ℂ) * I)‖ = R := by
    simp [abs_of_pos hR, Complex.norm_exp_ofReal_mul_I]
  have hnorm2 : ‖(r : ℂ) * cexp ((θ : ℂ) * I)‖ = r := by
    simp [abs_of_nonneg hr, Complex.norm_exp_ofReal_mul_I]
  have hnorm3 : ‖(R : ℂ) * cexp (((φ - θ : ℝ) : ℂ) * I)‖ = R := by
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnorm4 : ‖(r : ℂ)‖ = r := by simp [abs_of_nonneg hr]
  rw [hnorm1, hnorm2, hnorm3, hnorm4]
  have hexp_mul : cexp ((θ : ℂ) * I) * cexp (((φ - θ : ℝ) : ℂ) * I) = cexp ((φ : ℂ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hrot : (R : ℂ) * cexp ((φ : ℂ) * I) - (r : ℂ) * cexp ((θ : ℂ) * I) =
      cexp ((θ : ℂ) * I) * ((R : ℂ) * cexp (((φ - θ : ℝ) : ℂ) * I) - (r : ℂ)) := by
    calc (R : ℂ) * cexp ((φ : ℂ) * I) - (r : ℂ) * cexp ((θ : ℂ) * I)
        = (R : ℂ) * (cexp ((θ : ℂ) * I) * cexp (((φ - θ : ℝ) : ℂ) * I)) - (r : ℂ) * cexp ((θ : ℂ) *
          I) := by
          rw [hexp_mul]
      _ = cexp ((θ : ℂ) * I) * ((R : ℂ) * cexp (((φ - θ : ℝ) : ℂ) * I) - (r : ℂ)) := by ring
  have hnorm_eq : ‖(R : ℂ) * cexp ((φ : ℂ) * I) - (r : ℂ) * cexp ((θ : ℂ) * I)‖ =
      ‖(R : ℂ) * cexp (((φ - θ : ℝ) : ℂ) * I) - (r : ℂ)‖ := by
    rw [hrot, Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact congrArg (fun d => (R ^ 2 - r ^ 2) / d ^ 2) hnorm_eq

/-- Integrating the Poisson kernel over the inner circle `θ ∈ [0, 2π]` yields `1`. -/
lemma circleAverage_poissonKernel_inner_eq_one {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (φ : ℝ) :
    (2 * π)⁻¹ * ∫ θ in 0..2 * π, poissonKernel 0 (circleMap 0 r θ) (circleMap 0 R φ) = 1 := by
  have hR : 0 < R := lt_of_le_of_lt hr hrR
  have hrew : (fun θ => poissonKernel 0 (circleMap 0 r θ) (circleMap 0 R φ)) =
      fun θ => poissonKernel 0 (r : ℂ) (circleMap 0 R (φ - θ)) := by
    ext θ; exact poissonKernel_circleMap_rotation hr hR θ φ
  rw [hrew]
  have hsub : ∫ θ in 0..2 * π, poissonKernel 0 (r : ℂ) (circleMap 0 R (φ - θ)) =
      ∫ u in (φ - 2 * π)..φ, poissonKernel 0 (r : ℂ) (circleMap 0 R u) := by
    simpa [sub_zero] using
      intervalIntegral.integral_comp_sub_left
        (fun u => poissonKernel 0 (r : ℂ) (circleMap 0 R u)) φ (a := 0) (b := 2 * π)
  rw [hsub]
  have hper : Function.Periodic (fun u => poissonKernel 0 (r : ℂ) (circleMap 0 R u)) (2 * π) := by
    intro u; dsimp only; rw [periodic_circleMap]
  have hper_eq := hper.intervalIntegral_add_eq (φ - 2 * π) 0
  have hbound : φ - 2 * π + 2 * π = φ := by ring
  rw [hbound, zero_add] at hper_eq
  rw [hper_eq]
  have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    exact hrR
  have h1 := circleAverage_poissonKernel_eq_one hR hr_mem
  simpa [Real.circleAverage_def, smul_eq_mul] using h1

/-- **Monotonicity of `r ↦ circleAverage (fun z => ‖h z‖ ^ 2) 0 r`:**
For any `h` continuous on `closedBall 0 R` and holomorphic on `ball 0 R`,
and any `0 ≤ r ≤ R`, the `L²` circle mean is nondecreasing: `M_2(h, r)^2 ≤ M_2(h, R)^2`. -/
theorem circleAverage_norm_sq_mono {R r : ℝ} {h : ℂ → ℂ}
    (hr : 0 ≤ r) (hrR : r ≤ R) (hh : DiffContOnCl ℂ h (Metric.ball 0 R)) :
    Real.circleAverage (fun z => ‖h z‖ ^ 2) 0 r ≤ Real.circleAverage (fun z => ‖h z‖ ^ 2) 0 R := by
  rcases eq_or_lt_of_le hrR with rfl | hrR_lt
  · exact le_rfl
  have hR : 0 < R := lt_of_le_of_lt hr hrR_lt
  have hpt : ∀ z ∈ Metric.sphere (0 : ℂ) |r|,
      ‖h z‖ ^ 2 ≤ Real.circleAverage (fun ζ => poissonKernel 0 z ζ * ‖h ζ‖ ^ 2) 0 R := by
    intro z hz
    rw [abs_of_nonneg hr] at hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff]
      have hzn : ‖z‖ = r := by simpa [mem_sphere_iff_norm] using hz
      rw [hzn]; exact hrR_lt
    exact norm_sq_le_circleAverage_poissonKernel_mul_norm_sq hR hh hz_ball
  let F : ℝ × ℝ → ℝ := fun p =>
    poissonKernel 0 (circleMap 0 r p.1) (circleMap 0 R p.2) * ‖h (circleMap 0 R p.2)‖ ^ 2
  have hF_cont : Continuous F := by
    have hP_cont : Continuous (fun p : ℝ × ℝ => poissonKernel 0 (circleMap 0 r p.1) (circleMap 0 R
      p.2)) := by
      simp only [poissonKernel_def, sub_zero]
      refine Continuous.div ?_ ?_ ?_
      · exact (Continuous.pow ((continuous_circleMap 0 R).comp continuous_snd).norm 2).sub
          (Continuous.pow ((continuous_circleMap 0 r).comp continuous_fst).norm 2)
      · exact Continuous.pow
          (((continuous_circleMap 0 R).comp continuous_snd).sub
            ((continuous_circleMap 0 r).comp continuous_fst)).norm 2
      · intro p
        have hne : circleMap 0 R p.2 - circleMap 0 r p.1 ≠ 0 := by
          intro heq
          have h1 : ‖circleMap 0 R p.2‖ = ‖circleMap 0 r p.1‖ := by
            rw [sub_eq_zero.mp heq]
          simp [abs_of_pos hR, abs_of_nonneg hr] at h1
          linarith
        exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    have hh_circ : Continuous (fun φ : ℝ => h (circleMap 0 R φ)) := by
      have hsub : ContinuousOn h (Metric.sphere 0 R) :=
        hh.continuousOn.mono (sphere_subset_closedBall.trans_eq (closure_ball 0 hR.ne').symm)
      exact hsub.comp_continuous (continuous_circleMap 0 R) (fun φ => by
        simp [abs_of_pos hR])
    exact hP_cont.mul ((hh_circ.comp continuous_snd).norm.pow 2)
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  have hLHS_int : IntervalIntegrable (fun θ => ‖h (circleMap 0 r θ)‖ ^ 2) volume 0 (2 * π) := by
    have hsub : ContinuousOn h (Metric.sphere 0 r) :=
      hh.continuousOn.mono
        ((sphere_subset_closedBall.trans (closedBall_subset_closedBall hrR)).trans_eq
          (closure_ball 0 hR.ne').symm)
    have hc : Continuous (fun θ : ℝ => ‖h (circleMap 0 r θ)‖ ^ 2) :=
      (hsub.comp_continuous (continuous_circleMap 0 r) (fun θ => by
        simp [abs_of_nonneg hr])).norm.pow 2
    exact hc.intervalIntegrable 0 (2 * π)
  have hRHS_cont : Continuous (fun θ : ℝ => ∫ φ in 0..2 * π, F (θ, φ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cont 0 (2 * π)
  have hRHS_int : IntervalIntegrable (fun θ => (2 * π)⁻¹ * ∫ φ in 0..2 * π, F (θ, φ)) volume 0 (2 *
    π) :=
    (continuous_const.mul hRHS_cont).intervalIntegrable 0 (2 * π)
  have hmono_int :
      ∫ θ in 0..2 * π, ‖h (circleMap 0 r θ)‖ ^ 2 ≤
        ∫ θ in 0..2 * π, (2 * π)⁻¹ * ∫ φ in 0..2 * π, F (θ, φ) := by
    refine intervalIntegral.integral_mono_on h2pi_pos.le hLHS_int hRHS_int fun θ _ => ?_
    have hz : circleMap 0 r θ ∈ Metric.sphere (0 : ℂ) |r| := circleMap_mem_sphere' 0 r θ
    simpa [Real.circleAverage_def, smul_eq_mul, F] using hpt (circleMap 0 r θ) hz
  have hF_integrable : Integrable F ((volume.restrict (Set.Ioc 0 (2 * π))).prod
      (volume.restrict (Set.Ioc 0 (2 * π)))) := by
    have hcomp : IsCompact (Set.Icc (0 : ℝ) (2 * π) ×ˢ Set.Icc (0 : ℝ) (2 * π)) :=
      isCompact_Icc.prod isCompact_Icc
    have hint_icc : IntegrableOn F (Set.Icc (0 : ℝ) (2 * π) ×ˢ Set.Icc (0 : ℝ) (2 * π))
        (volume.prod volume) :=
      hF_cont.continuousOn.integrableOn_compact hcomp
    rw [Measure.prod_restrict]
    exact hint_icc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hswap :
      (∫ θ in 0..2 * π, ∫ φ in 0..2 * π, F (θ, φ)) =
        ∫ φ in 0..2 * π, ∫ θ in 0..2 * π, F (θ, φ) := by
    simp only [intervalIntegral.integral_of_le h2pi_pos.le]
    exact MeasureTheory.integral_integral_swap hF_integrable
  have hinner :
      (2 * π)⁻¹ * ((2 * π)⁻¹ * ∫ φ in 0..2 * π, ∫ θ in 0..2 * π, F (θ, φ)) =
        Real.circleAverage (fun z => ‖h z‖ ^ 2) 0 R := by
    rw [Real.circleAverage_def, smul_eq_mul]
    have hpull : (2 * π)⁻¹ * ∫ φ in 0..2 * π, ∫ θ in 0..2 * π, F (θ, φ) =
        ∫ φ in 0..2 * π, (2 * π)⁻¹ * ∫ θ in 0..2 * π, F (θ, φ) := by
      rw [intervalIntegral.integral_const_mul]
    rw [hpull]
    congr 1
    refine intervalIntegral.integral_congr fun φ _ => ?_
    have hfact : ∫ θ in 0..2 * π, F (θ, φ) =
        (∫ θ in 0..2 * π, poissonKernel 0 (circleMap 0 r θ) (circleMap 0 R φ)) *
          ‖h (circleMap 0 R φ)‖ ^ 2 := by
      simp [F]
    rw [hfact, ← mul_assoc, circleAverage_poissonKernel_inner_eq_one hr hrR_lt φ, one_mul]
  calc Real.circleAverage (fun z => ‖h z‖ ^ 2) 0 r
      = (2 * π)⁻¹ * ∫ θ in 0..2 * π, ‖h (circleMap 0 r θ)‖ ^ 2 := by
        simp [Real.circleAverage_def, smul_eq_mul]
    _ ≤ (2 * π)⁻¹ * ∫ θ in 0..2 * π, (2 * π)⁻¹ * ∫ φ in 0..2 * π, F (θ, φ) :=
        mul_le_mul_of_nonneg_left hmono_int (by positivity)
    _ = (2 * π)⁻¹ * ((2 * π)⁻¹ * ∫ θ in 0..2 * π, ∫ φ in 0..2 * π, F (θ, φ)) := by
        rw [intervalIntegral.integral_const_mul]
    _ = (2 * π)⁻¹ * ((2 * π)⁻¹ * ∫ φ in 0..2 * π, ∫ θ in 0..2 * π, F (θ, φ)) := by
        rw [hswap]
    _ = Real.circleAverage (fun z => ‖h z‖ ^ 2) 0 R := hinner

/-- For any holomorphic `f` on `ball 0 1`, `r ↦ circleMeanPow f (2 * m) r` is nondecreasing on `[0,
1)`. -/
theorem circleMeanPow_even_mono {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (m : ℕ) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) (hR1 : R < 1) :
    circleMeanPow f (2 * m) r ≤ circleMeanPow f (2 * m) R := by
  have hsub : closedBall (0 : ℂ) R ⊆ Metric.ball 0 1 := closedBall_subset_ball hR1
  have hdiff : DiffContOnCl ℂ (fun z => f z ^ m) (Metric.ball 0 R) :=
    ⟨(hf.pow m).mono (ball_subset_ball hR1.le),
      (hf.pow m).continuousOn.mono (closure_ball_subset_closedBall.trans hsub)⟩
  have hpow : (fun z => ‖f z ^ m‖ ^ 2) = fun z => ‖f z‖ ^ (2 * m) := by
    ext z
    rw [norm_pow, ← pow_mul, mul_comm]
  have hle := circleAverage_norm_sq_mono hr hrR hdiff
  rw [hpow] at hle
  exact hle

/-- If `f` is continuous on `closedBall 0 1` and holomorphic on `ball 0 1`, then `f ∈ H^{2m}(𝔻)`
and its `H^{2m}` norm equals its boundary circle mean at `r = 1`. -/
theorem hardyNormPow_even_eq_circleMeanPow_one {f : ℂ → ℂ} (m : ℕ)
    (hf : DiffContOnCl ℂ f (Metric.ball 0 1)) :
    MemHardyP (2 * m) f ∧ hardyNormPow (2 * m) f = circleMeanPow f (2 * m) 1 := by
  have hfm : DiffContOnCl ℂ (fun z => f z ^ m) (Metric.ball 0 1) :=
    ⟨hf.differentiableOn.pow m, hf.continuousOn.pow m⟩
  have hpow : (fun z => ‖f z ^ m‖ ^ 2) = fun z => ‖f z‖ ^ (2 * m) := by
    ext z; rw [norm_pow, ← pow_mul, mul_comm]
  have hle : ∀ r ∈ Set.Ico (0 : ℝ) 1, circleMeanPow f (2 * m) r ≤ circleMeanPow f (2 * m) 1 := by
    intro r ⟨hr0, hr1⟩
    have h0 := circleAverage_norm_sq_mono hr0 hr1.le hfm
    rw [hpow] at h0
    exact h0
  have hbdd : BddAbove (circleMeanPow f (2 * m) '' Set.Ico (0 : ℝ) 1) := by
    refine ⟨circleMeanPow f (2 * m) 1, ?_⟩
    rintro y ⟨r, hr, rfl⟩
    exact hle r hr
  refine ⟨⟨hf.differentiableOn, hbdd⟩, le_antisymm ?_ ?_⟩
  · refine csSup_le ⟨circleMeanPow f (2 * m) 0, ⟨0, by simp, rfl⟩⟩ ?_
    rintro y ⟨r, hr, rfl⟩
    exact hle r hr
  · have hcont_cl : ContinuousOn (fun z => ‖f z‖ ^ (2 * m)) (closedBall 0 1) := by
      have h2 : ContinuousOn f (closedBall 0 1) := by
        simpa [closure_ball (0 : ℂ) one_ne_zero] using hf.continuousOn
      exact h2.norm.pow (2 * m)
    have hcont_r : ContinuousOn (circleMeanPow f (2 * m)) (Set.Icc (0 : ℝ) 1) := by
      change ContinuousOn (Real.circleAverage (fun z => ‖f z‖ ^ (2 * m)) 0) (Set.Icc (0 : ℝ) 1)
      refine ContinuousOn.circleAverage ?_ (fun r hr => hr.1)
      refine hcont_cl.mono ?_
      intro z hz
      simp only [Set.mem_ofPred_eq, sub_zero, Set.mem_Icc] at hz
      exact mem_closedBall_zero_iff.mpr hz.2
    have htend : Filter.Tendsto (circleMeanPow f (2 * m)) (𝓝[<] (1 : ℝ))
        (𝓝 (circleMeanPow f (2 * m) 1)) := by
      have h1 : Filter.Tendsto (circleMeanPow f (2 * m)) (𝓝[Set.Icc 0 1] (1 : ℝ))
          (𝓝 (circleMeanPow f (2 * m) 1)) :=
        hcont_r 1 ⟨by norm_num, le_rfl⟩
      refine h1.mono_left ?_
      rw [nhdsWithin_le_iff]
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr1
        hr2
      exact ⟨hr2.1.le, hr1.le⟩
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr1 hr2
    exact le_csSup hbdd ⟨r, ⟨hr2.1.le, hr1⟩, rfl⟩

/-- **Backward-shift `H^{2m}` invariance & norm identity:**
For every `f ∈ H^{2m}(𝔻)` (`m ≥ 1`), `B f ∈ H^{2m}(𝔻)` and
`‖B f‖_{H^{2m}}^{2m} = ‖f - f(0)‖_{H^{2m}}^{2m}`. -/
theorem memHardyP_and_hardyNormPow_backwardShift_eq {m : ℕ} (hm : 1 ≤ m)
    {f : ℂ → ℂ} (hf : MemHardyP (2 * m) f) :
    MemHardyP (2 * m) (fun z => f z - f 0) ∧
    MemHardyP (2 * m) (backwardShift f) ∧
    hardyNormPow (2 * m) (backwardShift f) = hardyNormPow (2 * m) (fun z => f z - f 0) := by
  have hdiff_sub : DifferentiableOn ℂ (fun z => f z - f 0) (Metric.ball 0 1) :=
    hf.1.sub (differentiableOn_const (f 0))
  have hdiff_B : DifferentiableOn ℂ (backwardShift f) (Metric.ball 0 1) := by
    rw [backwardShift_eq_dslope]
    exact (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr
      hf.1
  have hbdd_sub : BddAbove (circleMeanPow (fun z => f z - f 0) (2 * m) '' Set.Ico (0 : ℝ) 1) := by
    refine ⟨(2 : ℝ) ^ (2 * m) * (hardyNormPow (2 * m) f + ‖f 0‖ ^ (2 * m)), ?_⟩
    rintro y ⟨r, ⟨hr0, hr1⟩, rfl⟩
    have hcont_f : ContinuousOn f (Metric.sphere 0 r) :=
      hf.1.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hr1))
    have hint_lhs : CircleIntegrable (fun z => ‖f z - f 0‖ ^ (2 * m)) 0 r :=
      ContinuousOn.circleIntegrable hr0 ((hcont_f.sub continuousOn_const).norm.pow (2 * m))
    have hint_f : CircleIntegrable (fun z => ‖f z‖ ^ (2 * m)) 0 r :=
      ContinuousOn.circleIntegrable hr0 (hcont_f.norm.pow (2 * m))
    have hint_c : CircleIntegrable (fun _ : ℂ => ‖f 0‖ ^ (2 * m)) 0 r :=
      ContinuousOn.circleIntegrable hr0 continuousOn_const
    have hpt : ∀ z ∈ Metric.sphere (0 : ℂ) |r|,
        ‖f z - f 0‖ ^ (2 * m) ≤ (2 : ℝ) ^ (2 * m) * (‖f z‖ ^ (2 * m) + ‖f 0‖ ^ (2 * m)) := by
      intro z _
      have htri : ‖f z - f 0‖ ≤ ‖f z‖ + ‖f 0‖ := norm_sub_le _ _
      have hmax : ‖f z‖ + ‖f 0‖ ≤ 2 * max ‖f z‖ ‖f 0‖ := by
        linarith [le_max_left ‖f z‖ ‖f 0‖, le_max_right ‖f z‖ ‖f 0‖]
      calc ‖f z - f 0‖ ^ (2 * m)
          ≤ (2 * max ‖f z‖ ‖f 0‖) ^ (2 * m) :=
            pow_le_pow_left₀ (norm_nonneg _) (htri.trans hmax) _
        _ = (2 : ℝ) ^ (2 * m) * (max ‖f z‖ ‖f 0‖) ^ (2 * m) := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ (2 * m) * (‖f z‖ ^ (2 * m) + ‖f 0‖ ^ (2 * m)) := by
            gcongr
            rcases le_total ‖f z‖ ‖f 0‖ with h | h
            · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg (f z)) (2 * m)]
            · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg (f 0)) (2 * m)]
    have hmono := Real.circleAverage_mono hint_lhs (circleIntegrable_const_mul _
      (circleIntegrable_add hint_f hint_c)) hpt
    have hrhs_eq :
        Real.circleAverage (fun z => (2 : ℝ) ^ (2 * m) * (‖f z‖ ^ (2 * m) + ‖f 0‖ ^ (2 * m))) 0 r =
          (2 : ℝ) ^ (2 * m) * (circleMeanPow f (2 * m) r + ‖f 0‖ ^ (2 * m)) := by
      have hsm : (fun z => (2 : ℝ) ^ (2 * m) * (‖f z‖ ^ (2 * m) + ‖f 0‖ ^ (2 * m))) =
          ((2 : ℝ) ^ (2 * m)) • (fun z => ‖f z‖ ^ (2 * m) + ‖f 0‖ ^ (2 * m)) := rfl
      rw [hsm, Real.circleAverage_smul, Real.circleAverage_fun_add hint_f hint_c,
        Real.circleAverage_const, smul_eq_mul]
      rfl
    have hle_f := circleMeanPow_le_hardyNormPow hf hr0 hr1
    calc circleMeanPow (fun z => f z - f 0) (2 * m) r
        ≤ (2 : ℝ) ^ (2 * m) * (circleMeanPow f (2 * m) r + ‖f 0‖ ^ (2 * m)) := by
          simpa [circleMeanPow, hrhs_eq] using hmono
      _ ≤ (2 : ℝ) ^ (2 * m) * (hardyNormPow (2 * m) f + ‖f 0‖ ^ (2 * m)) := by gcongr
  have hmem_sub : MemHardyP (2 * m) (fun z => f z - f 0) := ⟨hdiff_sub, hbdd_sub⟩
  have hrel : ∀ {R : ℝ}, 0 < R → R < 1 →
      circleMeanPow (fun z => f z - f 0) (2 * m) R =
        R ^ (2 * m) * circleMeanPow (backwardShift f) (2 * m) R := by
    intro R hR0 _
    unfold circleMeanPow
    have hfun : Set.EqOn (fun z => ‖f z - f 0‖ ^ (2 * m))
        (fun z => R ^ (2 * m) * ‖backwardShift f z‖ ^ (2 * m)) (Metric.sphere 0 |R|) := by
      intro z hz
      dsimp only
      rw [abs_of_pos hR0, mem_sphere_iff_norm, sub_zero] at hz
      have hzne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; linarith
      rw [backwardShift_of_ne f hzne, norm_div, hz, div_pow, mul_div_cancel₀ _ (pow_ne_zero _
        hR0.ne')]
    rw [Real.circleAverage_congr_sphere hfun]
    have hsm : (fun z => R ^ (2 * m) * ‖backwardShift f z‖ ^ (2 * m)) =
        (R ^ (2 * m)) • (fun z => ‖backwardShift f z‖ ^ (2 * m)) := rfl
    rw [hsm, Real.circleAverage_smul, smul_eq_mul]
  have hB_le : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      circleMeanPow (backwardShift f) (2 * m) r ≤ hardyNormPow (2 * m) (fun z => f z - f 0) := by
    intro r ⟨hr0, hr1⟩
    have hlim : Filter.Tendsto (fun R : ℝ => (R ^ (2 * m))⁻¹ * hardyNormPow (2 * m) (fun z => f z -
      f 0))
        (𝓝[<] (1 : ℝ)) (𝓝 (hardyNormPow (2 * m) (fun z => f z - f 0))) := by
      have h1 : Filter.Tendsto (fun R : ℝ => (R ^ (2 * m))⁻¹ * hardyNormPow (2 * m) (fun z => f z -
        f 0))
          (𝓝 (1 : ℝ)) (𝓝 (((1 : ℝ) ^ (2 * m))⁻¹ * hardyNormPow (2 * m) (fun z => f z - f 0))) := by
        have hc : ContinuousAt (fun R : ℝ => (R ^ (2 * m))⁻¹ * hardyNormPow (2 * m) (fun z => f z -
          f 0)) 1 :=
          ((continuousAt_id.pow (2 * m)).inv₀ (by norm_num)).mul continuousAt_const
        exact hc.tendsto
      simpa using h1.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT (max_lt zero_lt_one hr1)] with R hR1 hRlo
    have hR0 : 0 < R := lt_of_le_of_lt (le_max_left 0 r) hRlo.1
    have hrR : r ≤ R := (le_max_right 0 r).trans hRlo.1.le
    have hmono := circleMeanPow_even_mono hdiff_B m hr0 hrR hR1
    have hRpow_pos : 0 < R ^ (2 * m) := pow_pos hR0 _
    calc circleMeanPow (backwardShift f) (2 * m) r
        ≤ circleMeanPow (backwardShift f) (2 * m) R := hmono
      _ = (R ^ (2 * m))⁻¹ * circleMeanPow (fun z => f z - f 0) (2 * m) R := by
          rw [hrel hR0 hR1, inv_mul_cancel_left₀ hRpow_pos.ne']
      _ ≤ (R ^ (2 * m))⁻¹ * hardyNormPow (2 * m) (fun z => f z - f 0) := by
          gcongr
          exact circleMeanPow_le_hardyNormPow hmem_sub hR0.le hR1
  have hbdd_B : BddAbove (circleMeanPow (backwardShift f) (2 * m) '' Set.Ico (0 : ℝ) 1) := by
    refine ⟨hardyNormPow (2 * m) (fun z => f z - f 0), ?_⟩
    rintro y ⟨r, hr, rfl⟩
    exact hB_le r hr
  have hmem_B : MemHardyP (2 * m) (backwardShift f) := ⟨hdiff_B, hbdd_B⟩
  refine ⟨hmem_sub, hmem_B, le_antisymm ?_ ?_⟩
  · refine csSup_le ⟨circleMeanPow (backwardShift f) (2 * m) 0, ⟨0, by simp, rfl⟩⟩ ?_
    rintro y ⟨r, hr, rfl⟩
    exact hB_le r hr
  · refine csSup_le ⟨circleMeanPow (fun z => f z - f 0) (2 * m) 0, ⟨0, by simp, rfl⟩⟩ ?_
    rintro y ⟨r, ⟨hr0, hr1⟩, rfl⟩
    rcases eq_or_lt_of_le hr0 with rfl | hrpos
    · have h0 : circleMeanPow (fun z => f z - f 0) (2 * m) 0 = 0 := by
        simp [circleMeanPow, Real.circleAverage_zero, zero_pow (by omega : 2 * m ≠ 0)]
      rw [h0]
      exact hardyNormPow_nonneg hmem_B
    · rw [hrel hrpos hr1]
      have hrpow_le : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr0 hr1.le
      calc r ^ (2 * m) * circleMeanPow (backwardShift f) (2 * m) r
          ≤ 1 * circleMeanPow (backwardShift f) (2 * m) r :=
            mul_le_mul_of_nonneg_right hrpow_le (circleMeanPow_nonneg _ _ _)
        _ = circleMeanPow (backwardShift f) (2 * m) r := one_mul _
        _ ≤ hardyNormPow (2 * m) (backwardShift f) :=
            circleMeanPow_le_hardyNormPow hmem_B hr0 hr1

end RadialMonotonicity

/-- Non-vacuity witness: `f(z) = z` belongs to `H^6(𝔻)` with `‖B f‖_{H^6}^6 = 1`. -/
example : MemHardyP 6 (fun z : ℂ => z) ∧ hardyNormPow 6 (backwardShift (fun z : ℂ => z)) = 1 := by
  have hdc : DiffContOnCl ℂ (fun z : ℂ => z) (Metric.ball 0 1) :=
    ⟨differentiableOn_id, continuousOn_id⟩
  have hh := hardyNormPow_even_eq_circleMeanPow_one 3 hdc
  have hB := memHardyP_and_hardyNormPow_backwardShift_eq (m := 3) (by omega) hh.1
  refine ⟨hh.1, ?_⟩
  have hsub : (fun z : ℂ => z - (0 : ℂ)) = fun z : ℂ => z := by ext z; ring
  rw [hB.2.2, hsub, hh.2]
  unfold circleMeanPow
  have hcongr : Set.EqOn (fun z : ℂ => ‖z‖ ^ 6) (fun _ : ℂ => (1 : ℝ)) (Metric.sphere 0 |(1 :
    ℝ)|) := by
    intro z hz; dsimp only; rw [abs_one, mem_sphere_iff_norm, sub_zero] at hz; rw [hz]; norm_num
  rw [Real.circleAverage_congr_sphere hcongr, Real.circleAverage_const]

end HardyH6Shift
