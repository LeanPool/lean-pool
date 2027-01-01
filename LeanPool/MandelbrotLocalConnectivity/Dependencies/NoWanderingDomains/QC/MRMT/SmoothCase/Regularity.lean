/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/
-- Adapted from No Wandering Domains by Ziang Li and Yusheng Luo via
-- Kaarel Kurik’s Mandelbrot formalization.
-- Lean Pool changes include module paths and compatibility repairs.
module

public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.QC.MRMT.NeumannSeries.PrincipalSolution
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.QC.LengthArea.Mollification

/-!
# Smooth Calderón–Zygmund calculus and the `C¹` criterion

On `C∞₀` data the Beurling transform is `S u = P(∂u)` and both `P` and `S`
preserve smoothness; a continuous function with continuous weak gradient is
genuinely `C¹`; and the Cauchy transform of an `Lᵖ` function supported in a ball
obeys the uniform potential bound.

* `beurling_eq_cauchyTransform_dz`, `contDiff_cauchyTransform`,
  `contDiff_beurling` — the smooth Calderón–Zygmund calculus.
* `contDiffOne_of_continuous_hasWeakGradient` — the `C¹` criterion.
* `norm_cauchyTransform_le_of_memLp_support` — the uniform potential bound.
-/

@[expose] public section

open MeasureTheory Complex Filter
open scoped ContDiff ENNReal NNReal Topology

namespace NoWanderingDomains

/-- **`S = P ∘ ∂` on smooth data.** For a smooth compactly supported `u` the
Beurling transform is the Cauchy transform of the holomorphic Wirtinger
derivative: `S u = P(∂u)`. Companion of the proved bridge
`beurling_eq_dz_cauchyTransform` (`S u = ∂(P u)`): both sides are continuous,
vanish at infinity, and have the same `∂Bar` (namely `∂u`, by Cauchy–Pompeiu and
the commutation of `∂Bar` with `P`), so the difference is entire and vanishes by
Liouville. -/
theorem beurling_eq_cauchyTransform_dz {u : ℂ → ℂ}
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) (z : ℂ) :
    beurling u z = cauchyTransform (fun ζ => dz u ζ) z := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by exact_mod_cast le_top)
  -- Both sides are `-(1/π)` times an integral: the Beurling side is the
  -- principal-value limit of the truncated singular integrals, and the
  -- extracted Tendsto `czOperator_beurling_tendsto_smooth` identifies that
  -- limit with the Cauchy-transform integral of `∂u`.
  rw [beurling, cauchyTransform]
  congr 1
  refine Filter.Tendsto.limUnder_eq ?_
  have hcz : ∀ r : ℝ, czOperator (fun a b => (a - b) ^ (-2 : ℤ)) r u z
      = czOperator beurlingKernel r u z := fun r => rfl
  simpa only [hcz] using czOperator_beurling_tendsto_smooth hu1 huc z

/-- **The Beurling transform preserves smoothness.** For smooth compactly
supported `u` the singular integral `S u` is smooth: by
`beurling_eq_cauchyTransform_dz`, `S u = P(∂u)` with `∂u` smooth and compactly
supported, and `P` preserves smoothness (`contDiff_cauchyTransform`). -/
theorem contDiff_beurling {u : ℂ → ℂ}
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) :
    ContDiff ℝ ∞ (beurling u) := by
  -- `S u = P(∂u)` pointwise.
  have hbeq : beurling u = cauchyTransform (fun ζ => dz u ζ) := by
    funext z; exact beurling_eq_cauchyTransform_dz hu huc z
  -- `∂u` is a fixed continuous-linear expression in `fderiv ℝ u`.
  have hcomp : (fun ζ => dz u ζ)
      = (fun D : ℂ →L[ℝ] ℂ => (1 / 2 : ℂ) * (D 1 - Complex.I * D Complex.I))
        ∘ (fun ζ => fderiv ℝ u ζ) := by
    funext ζ; rfl
  -- Smoothness of `∂u`.
  have hfderiv_cinf : ContDiff ℝ ∞ (fun ζ => fderiv ℝ u ζ) :=
    hu.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hΦ_cd : ContDiff ℝ ∞
      (fun D : ℂ →L[ℝ] ℂ => (1 / 2 : ℂ) * (D 1 - Complex.I * D Complex.I)) := by
    have hΦ_lin : (fun D : ℂ →L[ℝ] ℂ => (1 / 2 : ℂ) * (D 1 - Complex.I * D Complex.I))
        = (fun D : ℂ →L[ℝ] ℂ =>
            (1 / 2 : ℂ) • (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ) D
              - Complex.I • ContinuousLinearMap.apply ℝ ℂ Complex.I D)) := by
      funext D; simp [ContinuousLinearMap.apply_apply, smul_eq_mul]
    rw [hΦ_lin]
    exact (((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff).sub
      ((ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.const_smul Complex.I)).const_smul _
  have hdzu_cinf : ContDiff ℝ ∞ (fun ζ => dz u ζ) := by
    rw [hcomp]; exact hΦ_cd.comp hfderiv_cinf
  -- Compact support of `∂u`.
  have hdzu_cs : HasCompactSupport (fun ζ => dz u ζ) := by
    have hfderiv_cs : HasCompactSupport (fun ζ => fderiv ℝ u ζ) := huc.fderiv (𝕜 := ℝ)
    rw [hcomp]; exact hfderiv_cs.comp_left (by simp)
  -- Conclude via the smoothness of the Cauchy transform.
  rw [hbeq]
  exact contDiff_cauchyTransform hdzu_cinf hdzu_cs

/-! ## The `C¹` criterion from continuous weak gradients -/

/-- **Continuous weak gradient ⇒ `C¹`.** A continuous function on `ℂ` whose
weak gradient components are continuous is continuously differentiable, and the
weak partials are the genuine directional derivatives everywhere. Classical
mollification argument: `f ∗ φ_ε → f` locally uniformly and
`∂(f ∗ φ_ε) = gx ∗ φ_ε → gx` locally uniformly, so the limit `f` is `C¹` with
the asserted differential. -/
theorem contDiffOne_of_continuous_hasWeakGradient {f gx gy : ℂ → ℂ}
    (hf : Continuous f) (hgrad : HasWeakGradient gx gy f Set.univ)
    (hgx : Continuous gx) (hgy : Continuous gy) :
    ContDiff ℝ 1 f ∧
      ∀ z : ℂ, (fderiv ℝ f z) 1 = gx z ∧ (fderiv ℝ f z) Complex.I = gy z := by
  classical
  obtain ⟨hwgx, hwgy⟩ := hgrad
  have hfloc : LocallyIntegrable f := hf.locallyIntegrable
  have hgxLI : LocallyIntegrable gx := hgx.locallyIntegrable
  have hgyLI : LocallyIntegrable gy := hgy.locallyIntegrable
  -- ===== Mollifier sequence `φ n` with `rOut → 0`. =====
  set φ : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    { rIn := 1 / (n + 2), rOut := 2 / (n + 2),
      rIn_pos := by positivity,
      rIn_lt_rOut := by
        rw [div_lt_div_iff_of_pos_right (by positivity)]; norm_num } with hφdef
  have hφrout : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      apply Tendsto.div_atTop tendsto_const_nhds
      exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    simpa [hφdef] using this
  -- The normed bumps and the three mollifications.
  set ρ : ℕ → ℂ → ℝ := fun n => (φ n).normed volume with hρ
  have hρsm : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ρ n) := fun n =>
    (φ n).contDiff_normed (n := ⊤)
  have hρsupp : ∀ n, HasCompactSupport (ρ n) := fun n => (φ n).hasCompactSupport_normed
  set fn : ℕ → ℂ → ℂ := fun n => MeasureTheory.convolution (ρ n) f
    (ContinuousLinearMap.lsmul ℝ ℝ) volume with hfn
  set cx : ℕ → ℂ → ℂ := fun n => MeasureTheory.convolution (ρ n) gx
    (ContinuousLinearMap.lsmul ℝ ℝ) volume with hcx
  set cy : ℕ → ℂ → ℂ := fun n => MeasureTheory.convolution (ρ n) gy
    (ContinuousLinearMap.lsmul ℝ ℝ) volume with hcy
  -- Directional derivatives of the mollification are the mollified weak partials.
  have hA1x : ∀ n z, (fderiv ℝ (fn n) z) (1 : ℂ) = cx n z := fun n z =>
    fderiv_convolution_normed_apply_eq hwgx hfloc hgxLI (hρsm n) (hρsupp n) z
  have hA1y : ∀ n z, (fderiv ℝ (fn n) z) Complex.I = cy n z := fun n z =>
    fderiv_convolution_normed_apply_eq hwgy hfloc hgyLI (hρsm n) (hρsupp n) z
  -- Each mollification is smooth.
  have hfn_smooth : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fn n) := fun n =>
    (hρsupp n).contDiff_convolution_left _ (hρsm n) hfloc
  -- Two `ℝ`-linear CLMs on `ℂ` agreeing at `1` and `I` are equal.
  have hCLMext : ∀ T S : ℂ →L[ℝ] ℂ, T 1 = S 1 → T Complex.I = S Complex.I → T = S := by
    intro T S h1 hI
    ext w
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
    rw [hw]
    simp only [map_add, map_smul, h1, hI]
  -- Basis values of the assembled derivative candidates.
  have hA_apply : ∀ a b : ℂ,
      (Complex.reCLM.smulRight a + Complex.imCLM.smulRight b) (1 : ℂ) = a
      ∧ (Complex.reCLM.smulRight a + Complex.imCLM.smulRight b) Complex.I = b := by
    intro a b
    constructor
    · simp [ContinuousLinearMap.smulRight_apply]
    · simp [ContinuousLinearMap.smulRight_apply]
  -- Each mollification has the assembled derivative everywhere.
  have hfnFD : ∀ n z, HasFDerivAt (fn n)
      (Complex.reCLM.smulRight (cx n z) + Complex.imCLM.smulRight (cy n z)) z := by
    intro n z
    have hd : DifferentiableAt ℝ (fn n) z :=
      ((hfn_smooth n).differentiable (by simp)).differentiableAt
    have hEq : fderiv ℝ (fn n) z
        = Complex.reCLM.smulRight (cx n z) + Complex.imCLM.smulRight (cy n z) := by
      refine hCLMext _ _ ?_ ?_
      · rw [hA1x n z, (hA_apply (cx n z) (cy n z)).1]
      · rw [hA1y n z, (hA_apply (cx n z) (cy n z)).2]
    exact hEq ▸ hd.hasFDerivAt
  -- ===== Mollifications of a continuous map converge locally uniformly. =====
  have hconvTLU : ∀ (g : ℂ → ℂ), Continuous g →
      TendstoLocallyUniformly (fun n => MeasureTheory.convolution (ρ n) g
        (ContinuousLinearMap.lsmul ℝ ℝ) volume) g atTop := by
    intro g hgcont
    refine tendstoLocallyUniformly_of_forall_exists_nhds (fun x => ?_)
    refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos, ?_⟩
    have hUC : UniformContinuousOn g (Metric.closedBall x 2) :=
      (isCompact_closedBall x 2).uniformContinuousOn_of_continuous hgcont.continuousOn
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hε2 : (0 : ℝ) < ε / 2 := by positivity
    obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hUC (ε / 2) hε2
    have hev : ∀ᶠ n in atTop, (φ n).rOut < min δ 1 := by
      have := hφrout.eventually (eventually_lt_nhds (show (0 : ℝ) < min δ 1 by positivity))
      filter_upwards [this] with n hn using hn
    filter_upwards [hev] with n hn z hz
    have hrout_le_one : (φ n).rOut ≤ 1 := (lt_of_lt_of_le hn (min_le_right δ 1)).le
    have hrout_le_δ : (φ n).rOut ≤ δ := (lt_of_lt_of_le hn (min_le_left δ 1)).le
    have hsupp : Function.support (ρ n) ⊆ Metric.ball (0 : ℂ) (φ n).rOut := by
      rw [hρ, (φ n).support_normed_eq]
    have hnf : ∀ y, 0 ≤ ρ n y := fun y => (φ n).nonneg_normed y
    have hintf : ∫ y, ρ n y ∂volume = 1 := (φ n).integral_normed
    have hclose : ∀ y ∈ Metric.ball z (φ n).rOut, dist (g y) (g z) ≤ ε / 2 := by
      intro y hy
      have hzmem : z ∈ Metric.closedBall x 2 :=
        Metric.closedBall_subset_closedBall (by norm_num) hz
      rw [Metric.mem_ball] at hy
      have hymem : y ∈ Metric.closedBall x 2 := by
        rw [Metric.mem_closedBall] at hz ⊢
        calc dist y x ≤ dist y z + dist z x := dist_triangle _ _ _
          _ ≤ (φ n).rOut + 1 := by gcongr
          _ ≤ 1 + 1 := by gcongr
          _ = 2 := by norm_num
      exact (hδ y hymem z hzmem (hy.trans_le hrout_le_δ)).le
    calc dist (g z) (MeasureTheory.convolution (ρ n) g (ContinuousLinearMap.lsmul ℝ ℝ) volume z)
        = dist (MeasureTheory.convolution (ρ n) g (ContinuousLinearMap.lsmul ℝ ℝ) volume z)
            (g z) := dist_comm _ _
      _ ≤ ε / 2 := dist_convolution_le hε2.le hsupp hnf hintf
            hgcont.aestronglyMeasurable hclose
      _ < ε := by linarith
  have hcxTLU : TendstoLocallyUniformly cx gx atTop := by
    have := hconvTLU gx hgx; rwa [← hcx] at this
  have hcyTLU : TendstoLocallyUniformly cy gy atTop := by
    have := hconvTLU gy hgy; rwa [← hcy] at this
  -- ===== The assembled derivatives converge locally uniformly. =====
  have hTLU : TendstoLocallyUniformlyOn
      (fun n z => Complex.reCLM.smulRight (cx n z) + Complex.imCLM.smulRight (cy n z))
      (fun z => Complex.reCLM.smulRight (gx z) + Complex.imCLM.smulRight (gy z))
      atTop Set.univ := by
    rw [tendstoLocallyUniformlyOn_univ, tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    have hx := tendstoLocallyUniformly_iff_forall_isCompact.mp hcxTLU K hK
    have hy := tendstoLocallyUniformly_iff_forall_isCompact.mp hcyTLU K hK
    rw [Metric.tendstoUniformlyOn_iff] at hx hy ⊢
    intro ε hε
    have hε2 : (0 : ℝ) < ε / 2 := by positivity
    filter_upwards [hx (ε / 2) hε2, hy (ε / 2) hε2] with n hnx hny z hz
    have h1 := hnx z hz
    have h2 := hny z hz
    rw [dist_eq_norm] at h1 h2
    change dist (Complex.reCLM.smulRight (gx z) + Complex.imCLM.smulRight (gy z))
      (Complex.reCLM.smulRight (cx n z) + Complex.imCLM.smulRight (cy n z)) < ε
    rw [dist_eq_norm]
    have hdiff : (Complex.reCLM.smulRight (gx z) + Complex.imCLM.smulRight (gy z))
        - (Complex.reCLM.smulRight (cx n z) + Complex.imCLM.smulRight (cy n z))
        = Complex.reCLM.smulRight (gx z - cx n z)
          + Complex.imCLM.smulRight (gy z - cy n z) := by
      ext w
      simp only [sub_apply, add_apply,
        ContinuousLinearMap.smulRight_apply, smul_sub]
      abel
    rw [hdiff]
    have hbound : ‖Complex.reCLM.smulRight (gx z - cx n z)
          + Complex.imCLM.smulRight (gy z - cy n z)‖
        ≤ ‖gx z - cx n z‖ + ‖gy z - cy n z‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun w => ?_)
      simp only [add_apply, ContinuousLinearMap.smulRight_apply,
        Complex.reCLM_apply, Complex.imCLM_apply]
      calc ‖w.re • (gx z - cx n z) + w.im • (gy z - cy n z)‖
          ≤ ‖w.re • (gx z - cx n z)‖ + ‖w.im • (gy z - cy n z)‖ := norm_add_le _ _
        _ = |w.re| * ‖gx z - cx n z‖ + |w.im| * ‖gy z - cy n z‖ := by
            rw [Complex.real_smul, Complex.real_smul, norm_mul, norm_mul,
              Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ ‖w‖ * ‖gx z - cx n z‖ + ‖w‖ * ‖gy z - cy n z‖ := by
            gcongr
            · exact Complex.abs_re_le_norm w
            · exact Complex.abs_im_le_norm w
        _ = (‖gx z - cx n z‖ + ‖gy z - cy n z‖) * ‖w‖ := by ring
    calc ‖Complex.reCLM.smulRight (gx z - cx n z)
          + Complex.imCLM.smulRight (gy z - cy n z)‖
        ≤ ‖gx z - cx n z‖ + ‖gy z - cy n z‖ := hbound
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := by ring
  -- ===== Pointwise convergence of the mollifications. =====
  have hptw : ∀ x : ℂ, Tendsto (fun n => fn n x) atTop (𝓝 (f x)) := fun x =>
    ContDiffBump.convolution_tendsto_right_of_continuous hφrout hf x
  -- ===== The uniform-limit theorem: `f` has the assembled derivative everywhere. =====
  have hFD : ∀ z : ℂ, HasFDerivAt f
      (Complex.reCLM.smulRight (gx z) + Complex.imCLM.smulRight (gy z)) z := fun z =>
    hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ hTLU
      (fun n x _ => hfnFD n x) (fun x _ => hptw x) (Set.mem_univ z)
  have hfeq : ∀ z : ℂ, fderiv ℝ f z
      = Complex.reCLM.smulRight (gx z) + Complex.imCLM.smulRight (gy z) := fun z =>
    (hFD z).fderiv
  -- ===== Assembly. =====
  have hLcont : Continuous (fun z : ℂ =>
      Complex.reCLM.smulRight (gx z) + Complex.imCLM.smulRight (gy z)) := by
    have h1 : Continuous (fun z : ℂ => Complex.reCLM.smulRight (gx z)) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℂ ℂ Complex.reCLM).continuous.comp hgx
    have h2 : Continuous (fun z : ℂ => Complex.imCLM.smulRight (gy z)) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℂ ℂ Complex.imCLM).continuous.comp hgy
    exact h1.add h2
  constructor
  · rw [contDiff_one_iff_fderiv]
    refine ⟨fun z => (hFD z).differentiableAt, ?_⟩
    have heq : fderiv ℝ f = fun z =>
        Complex.reCLM.smulRight (gx z) + Complex.imCLM.smulRight (gy z) := funext hfeq
    rw [heq]
    exact hLcont
  · intro z
    rw [hfeq z]
    exact ⟨(hA_apply (gx z) (gy z)).1, (hA_apply (gx z) (gy z)).2⟩


end NoWanderingDomains
