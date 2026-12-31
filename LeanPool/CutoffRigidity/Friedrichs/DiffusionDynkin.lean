/-
Copyright (c) 2026 Djalil Chafaï. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Djalil Chafaï
-/

-- Adapted from CutoffRigidity/Riemann/DiffKer8.lean and DiffKer9.lean for Lean Pool.

module

public import LeanPool.CutoffRigidity.Friedrichs.DiffusionKernelDerivative
import LeanPool.CutoffRigidity.RiemannianSplitting.Riemann.WeightedSupport
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Pointwise Dynkin identity for the weighted Friedrichs semigroup

The positive-time derivative is bounded by the supremum norm of the test
function's generator. Strong L² continuity identifies the pointwise limit
at zero, using full support to extend the bound from almost every point.
-/

public section

open Bundle Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff Manifold NNReal Topology

namespace CutoffRigidity.Riemann.Diff

open CutCur L2Kernel

variable (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {M : Type} [EMetricSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, F) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : M => TangentSpace 𝓘(ℝ, F) x)]
  [MeasurableSpace M] [BorelSpace M]
  [IsRiemannianManifold 𝓘(ℝ, F) M] [ConnectedSpace M] [CompleteSpace M]
  {V : M → ℝ} (hV : MSmooth F V) {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : IsWeightedVolume F μ V) (regular : HasContinuousDiffusion F hV hμ)

/-- A Markov test orbit is bounded by a uniform bound on its initial function. -/
theorem norm_diffusionTestOrbit_le (f : testSub F M) {bound : ℝ}
    (hBound : ∀ y, ‖(f : M → ℝ) y‖ ≤ bound) (x : M) (t : ℝ≥0) :
    ‖diffusionTestOrbit F hV hμ regular f x t‖ ≤ bound := by
  let : IsMarkovKernel (diffusionTransitionKernel F hV hμ regular t) :=
    diffusionTransitionKernel_markov F hV hμ regular t
  let transition := diffusionTransitionKernel F hV hμ regular t x
  let : IsProbabilityMeasure transition := inferInstance
  unfold diffusionTestOrbit
  simpa using norm_integral_le_of_norm_le_const (μ := transition) (ae_of_all _ hBound)

private theorem norm_diffusionTestOrbit_sub_le (f : testSub F M) {bound : ℝ}
    (hBound : ∀ y, ‖(testGen F hV f : M → ℝ) y‖ ≤ bound) (x : M)
    {s t : ℝ≥0} (hs : s ≠ 0) (hst : s ≤ t) :
    ‖diffusionTestOrbit F hV hμ regular f x t - diffusionTestOrbit F hV hμ regular f x s‖ ≤
      bound * ((t : ℝ) - s) := by
  have sPositive : 0 < (s : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hs
  have ht : (s : ℝ) ≤ t := by exact_mod_cast hst
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun r : ℝ => diffusionTestOrbit F hV hμ regular f x r.toNNReal)
    (s := Ioi (0 : ℝ)) (C := bound)
    (fun r hr => (hasDerivAt_diffusionTestOrbit F hV hμ regular hr f x).differentiableAt)
    (fun r hr => by
      rw [(hasDerivAt_diffusionTestOrbit F hV hμ regular hr f x).deriv]
      exact norm_diffusionTestOrbit_le F hV hμ regular _ hBound x _)
    (convex_Ioi 0) sPositive (sPositive.trans_le ht)
  simpa only [Real.toNNReal_coe, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht)] using h

private noncomputable def approachingZero (n : ℕ) : ℝ≥0 :=
  (1 / ((n : ℝ) + 1)).toNNReal

private theorem approachingZero_ne (n : ℕ) : approachingZero n ≠ 0 := by
  unfold approachingZero
  exact (Real.toNNReal_pos.mpr (by positivity)).ne'

private theorem tendsto_approachingZero : Tendsto approachingZero atTop (𝓝 0) := by
  unfold approachingZero
  simpa only [Real.toNNReal_zero, Function.comp_def] using
    (continuous_real_toNNReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private theorem norm_diffusionTestOrbit_sub_initial_le (f : testSub F M) {bound : ℝ}
    (hBound : ∀ y, ‖(testGen F hV f : M → ℝ) y‖ ≤ bound) (x : M)
    {t : ℝ≥0} (ht : t ≠ 0) :
    ‖diffusionTestOrbit F hV hμ regular f x t - (f : M → ℝ) x‖ ≤ bound * t := by
  let : μ.IsOpenPosMeasure := isOpenPosMeasure_of_weighted F hV hμ
  let S := diffFormData F hV hμ
  let u := testToL2 F μ f
  have hLp : Tendsto (fun n => S.semigroup (approachingZero n) u) atTop (𝓝 u) := by
    have h := (S.continuous_semigroup_apply u).tendsto 0
    rw [S.semigroup_zero, one_apply_eq_self] at h
    exact h.comp tendsto_approachingZero
  obtain ⟨subsequence, hSubsequence, hLimit⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hLp).exists_seq_tendsto_ae
  have hRep (n : ℕ) : (S.semigroup (approachingZero (subsequence n)) u : M → ℝ) =ᵐ[μ]
      fun y => diffusionTestOrbit F hV hμ regular f y (approachingZero (subsequence n)) := by
    filter_upwards [(regular (approachingZero (subsequence n))
      (approachingZero_ne _)).ae_representative u] with y hy
    rw [diffusionTestOrbit_eq_representative F hV hμ regular (approachingZero_ne _)]
    exact hy
  have hTimes := tendsto_approachingZero.comp hSubsequence.tendsto_atTop
  have hSmall : ∀ᶠ n in atTop, approachingZero (subsequence n) ≤ t :=
    hTimes.eventually (ge_mem_nhds (pos_iff_ne_zero.mpr ht))
  have hNonneg := (norm_nonneg _).trans (hBound x)
  let orbit := (regular t ht).representative u
  have hAE : ∀ᵐ y ∂μ, ‖orbit y - (f : M → ℝ) y‖ ≤ bound * t := by
    filter_upwards [hLimit, ae_all_iff.2 hRep, coeFn_testToL2 F μ f] with y hy hRepY hu
    change Tendsto (fun n => (S.semigroup (approachingZero (subsequence n)) u : M → ℝ) y)
      atTop (𝓝 ((testToL2 F μ f : M → ℝ) y)) at hy
    simp only [hRepY, hu] at hy
    have hConst : Tendsto (fun _ : ℕ => diffusionTestOrbit F hV hμ regular f y t)
        atTop (𝓝 (diffusionTestOrbit F hV hμ regular f y t)) := tendsto_const_nhds
    have hNorm := (hConst.sub hy).norm
    rw [← diffusionTestOrbit_eq_representative F hV hμ regular ht]
    apply le_of_tendsto hNorm
    filter_upwards [hSmall] with n hn
    exact (norm_diffusionTestOrbit_sub_le F hV hμ regular f hBound y
      (approachingZero_ne _) hn).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (NNReal.coe_nonneg _)) hNonneg)
  have hClosed : IsClosed {y | ‖orbit y - (f : M → ℝ) y‖ ≤ bound * (t : ℝ)} :=
    isClosed_le (orbit.continuous.sub (testSub_continuous F f)).norm continuous_const
  have hAll := (hClosed.ae_eq_univ_iff_eq (μ := μ)).mp
    (hAE.mono fun _ hy => by simpa only [Set.mem_univ, iff_true, Set.mem_ofPred_eq] using hy)
  rw [diffusionTestOrbit_eq_representative F hV hμ regular ht]
  exact show x ∈ {y | ‖orbit y - (f : M → ℝ) y‖ ≤ bound * (t : ℝ)} from hAll ▸ mem_univ x

/-- Every smooth compactly supported test orbit is continuous, including at time zero. -/
theorem continuous_diffusionTestOrbit (f : testSub F M) (x : M) :
    Continuous fun r : ℝ => diffusionTestOrbit F hV hμ regular f x r.toNNReal := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hConst : (fun r : ℝ => diffusionTestOrbit F hV hμ regular f x r.toNNReal) =ᶠ[𝓝 t]
        fun _ => (f : M → ℝ) x := by
      filter_upwards [Iio_mem_nhds ht] with r hr
      rw [Real.toNNReal_of_nonpos hr.le, diffusionTestOrbit_zero]
    exact continuousAt_const.congr hConst.symm
  · let g := testGen F hV f
    obtain ⟨bound, hBound⟩ := g.property.2.exists_bound_of_continuous (testSub_continuous F g)
    have hNonneg := (norm_nonneg _).trans (hBound x)
    have hError (r : ℝ) : ‖diffusionTestOrbit F hV hμ regular f x r.toNNReal -
        (f : M → ℝ) x‖ ≤ bound * |r| := by
      rcases le_or_gt r 0 with hr | hr
      · rw [Real.toNNReal_of_nonpos hr, diffusionTestOrbit_zero, sub_self, norm_zero]
        exact mul_nonneg hNonneg (abs_nonneg r)
      · have h := norm_diffusionTestOrbit_sub_initial_le F hV hμ regular f hBound x
          (Real.toNNReal_pos.mpr hr).ne'
        simpa only [Real.coe_toNNReal _ hr.le, abs_of_pos hr] using h
    rw [ContinuousAt, Real.toNNReal_zero, diffusionTestOrbit_zero, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun r => bound * |r|) (fun _ => dist_nonneg) (fun r => ?_) ?_
    · simpa only [dist_eq_norm] using hError r
    · have hContinuous : Continuous (fun r : ℝ => bound * |r|) := by fun_prop
      simpa only [abs_zero, mul_zero] using hContinuous.tendsto 0
  · exact (hasDerivAt_diffusionTestOrbit F hV hμ regular ht f x).continuousAt

/-- The weighted transition kernels satisfy Dynkin's identity on smooth compactly supported
functions. The positive-time continuous representatives are the regularity input. -/
theorem diffusionTransitionKernel_dynkin (f : testSub F M) (x : M) (t : ℝ≥0) :
    ∫ y, (f : M → ℝ) y ∂diffusionTransitionKernel F hV hμ regular t x =
      (f : M → ℝ) x +
        ∫ s in (0 : ℝ)..(t : ℝ), ∫ y, mgenerator F V (f : M → ℝ) y
          ∂diffusionTransitionKernel F hV hμ regular s.toNNReal x := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (a := 0) (b := (t : ℝ)) t.val_nonneg
    (continuous_diffusionTestOrbit F hV hμ regular f x).continuousOn
    (fun _ hr => hasDerivAt_diffusionTestOrbit F hV hμ regular hr.1 f x)
    ((continuous_diffusionTestOrbit F hV hμ regular (testGen F hV f) x).intervalIntegrable _ _)
  simp only [Real.toNNReal_coe, Real.toNNReal_zero, diffusionTestOrbit_zero] at h
  have h' := eq_add_of_sub_eq h.symm
  simpa only [diffusionTestOrbit, Real.toNNReal_coe, testGen_apply, add_comm] using h'

end CutoffRigidity.Riemann.Diff
