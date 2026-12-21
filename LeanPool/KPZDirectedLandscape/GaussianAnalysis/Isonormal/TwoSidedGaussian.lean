/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Mollifier.RealAux
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Gaussian evaluations assembled from independent Brownian half-lines

The finite Gaussian vectors and their covariances used in [BI-2.1].
The interval covariance formula also identifies the continuous-path laws in [BI-7.1].
-/

@[expose] public section

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GaussianAnalysis

private lemma interval_inner_pos (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    inner ℝ (orientedIntervalTest x) (orientedIntervalTest y) = min x y := by
  rw [(orientedIntervalTest_properties_provider x y).2.2, abs_of_nonneg hx,
    abs_of_nonneg hy]
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

private lemma interval_inner_neg (x y : ℝ) (hx : x ≤ 0) (hy : y ≤ 0) :
    inner ℝ (orientedIntervalTest x) (orientedIntervalTest y) = min (-x) (-y) := by
  rw [(orientedIntervalTest_properties_provider x y).2.2, abs_of_nonpos hx,
    abs_of_nonpos hy]
  rcases le_total x y with h | h
  · rw [min_eq_right (neg_le_neg h), abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_left (neg_le_neg h), abs_of_nonneg (sub_nonneg.mpr h)]; ring

private lemma interval_inner_cross (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ 0) :
    inner ℝ (orientedIntervalTest x) (orientedIntervalTest y) = 0 := by
  rw [(orientedIntervalTest_properties_provider x y).2.2, abs_of_nonneg hx,
    abs_of_nonpos hy, abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]
  ring

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Independent standard Brownian half-lines give jointly Gaussian evaluations
at arbitrary real points, allowing repeated points; [BI-2.1]. -/
theorem hasGaussianLaw_twoSided_evals
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ))
    (hpos : IsBrownianReal (fun t ω => B ω (t : ℝ)) P)
    (hneg : IsBrownianReal (fun t ω => B ω (-(t : ℝ))) P)
    (hindep : IndepFun
      (fun ω (t : ℝ≥0) => B ω (t : ℝ))
      (fun ω (t : ℝ≥0) => B ω (-(t : ℝ))) P)
    {ι : Type*} [Finite ι] (e : ι → ℝ) :
    HasGaussianLaw (fun ω i => B ω (e i)) P := by
  let : Fintype ι := Fintype.ofFinite ι
  classical
  -- Restrict each half-line to the finitely many required observations.
  let sp : Finset ℝ≥0 := Finset.univ.image (fun i => (e i).toNNReal)
  let sn : Finset ℝ≥0 := Finset.univ.image (fun i => (-e i).toNNReal)
  let xp : Ω → sp → ℝ := fun ω t => B ω (t : ℝ≥0)
  let xn : Ω → sn → ℝ := fun ω t => B ω (-(t : ℝ≥0) : ℝ)
  have hp : HasGaussianLaw xp P := hpos.isGaussianProcess.hasGaussianLaw sp
  have hn : HasGaussianLaw xn P := hneg.isGaussianProcess.hasGaussianLaw sn
  have hi : IndepFun xp xn P := hindep.comp
    (show Measurable (fun x : ℝ≥0 → ℝ => fun t : sp => x t) by fun_prop)
    (show Measurable (fun x : ℝ≥0 → ℝ => fun t : sn => x t) by fun_prop)
  have hg := hi.hasGaussianLaw hp hn
  -- Select the appropriate half-line by a continuous linear map.
  let L : ((sp → ℝ) × (sn → ℝ)) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun i => if 0 ≤ e i then
      (ContinuousLinearMap.proj ⟨(e i).toNNReal, by simp [sp]⟩).comp
        (ContinuousLinearMap.fst ℝ (sp → ℝ) (sn → ℝ))
      else (ContinuousLinearMap.proj ⟨(-e i).toNNReal, by simp [sn]⟩).comp
        (ContinuousLinearMap.snd ℝ (sp → ℝ) (sn → ℝ))
  convert hg.map L using 1
  funext ω i
  dsimp [L, xp, xn]
  split_ifs with h
  · simp [max_eq_left h]
  · simp [max_eq_left (by linarith : 0 ≤ -e i)]

/-- Each evaluation of the two standard Brownian half-lines is square integrable,
including their common origin; [BI-2.1]. -/
theorem memLp_twoSided_eval
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ))
    (hpos : IsBrownianReal (fun t ω => B ω (t : ℝ)) P)
    (hneg : IsBrownianReal (fun t ω => B ω (-(t : ℝ))) P) (y : ℝ) :
    MemLp (fun ω => B ω y) 2 P := by
  by_cases hy : 0 ≤ y
  · exact (hpos.isGaussianProcess.hasGaussianLaw_eval ⟨y, hy⟩).memLp_two
  · have hm := (hneg.isGaussianProcess.hasGaussianLaw_eval ⟨-y, by linarith⟩).memLp_two
    change MemLp (fun ω => B ω (-(-y))) 2 P at hm
    simpa only [neg_neg] using hm

/-- Both standard Brownian half-lines have integrable centered evaluations;
[BI-2.1]. -/
theorem integrable_twoSided_eval_and_mean
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ))
    (hpos : IsBrownianReal (fun t ω => B ω (t : ℝ)) P)
    (hneg : IsBrownianReal (fun t ω => B ω (-(t : ℝ))) P) (y : ℝ) :
    Integrable (fun ω => B ω y) P ∧ (∫ ω, B ω y ∂P) = 0 := by
  have : IsProbabilityMeasure P := hpos.isGaussianProcess.isProbabilityMeasure
  refine ⟨(memLp_twoSided_eval P B hpos hneg y).integrable (by norm_num), ?_⟩
  by_cases hy : 0 ≤ y
  · exact hpos.integral_eval ⟨y, hy⟩
  · have hm := hneg.integral_eval ⟨-y, by linarith⟩
    change (∫ ω, B ω (-(-y)) ∂P) = 0 at hm
    simpa only [neg_neg] using hm

/-- Independent Brownian half-lines have the oriented-interval L² covariance;
[BI-2.1]. Same-side minima and opposite-side independence cover all signs. -/
theorem covariance_twoSided_eval
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ))
    (hpos : IsBrownianReal (fun t ω => B ω (t : ℝ)) P)
    (hneg : IsBrownianReal (fun t ω => B ω (-(t : ℝ))) P)
    (hindep : IndepFun
      (fun ω (t : ℝ≥0) => B ω (t : ℝ))
      (fun ω (t : ℝ≥0) => B ω (-(t : ℝ))) P) (x y : ℝ) :
    cov[fun ω => B ω x, fun ω => B ω y; P] =
      inner ℝ (orientedIntervalTest x) (orientedIntervalTest y) := by
  have hc : ∀ x y : ℝ, 0 ≤ x → y ≤ 0 →
      cov[fun ω => B ω x, fun ω => B ω y; P] = 0 := by
    intro x y hx hy
    have hi := hindep.comp (measurable_pi_apply ⟨x, hx⟩)
      (measurable_pi_apply ⟨-y, neg_nonneg.mpr hy⟩)
    change IndepFun (fun ω => B ω x) (fun ω => B ω (-(-y))) P at hi
    have hi' : IndepFun (fun ω => B ω x) (fun ω => B ω y) P := by
      simpa [Function.comp_def] using hi
    exact hi'.covariance_eq_zero (memLp_twoSided_eval P B hpos hneg x)
      (memLp_twoSided_eval P B hpos hneg y)
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [interval_inner_pos x y hx hy]
    exact hpos.covariance_eval ⟨x, hx⟩ ⟨y, hy⟩
  · rw [interval_inner_cross x y hx hy, hc x y hx hy]
  · rw [real_inner_comm, interval_inner_cross y x hy hx, covariance_comm,
      hc y x hy hx]
  · rw [interval_inner_neg x y hx hy]
    have hm := hneg.covariance_eval ⟨-x, neg_nonneg.mpr hx⟩ ⟨-y, neg_nonneg.mpr hy⟩
    change cov[fun ω => B ω (-(-x)), fun ω => B ω (-(-y)); P] = min (-x) (-y) at hm
    simpa only [neg_neg] using hm

end GaussianAnalysis

end
