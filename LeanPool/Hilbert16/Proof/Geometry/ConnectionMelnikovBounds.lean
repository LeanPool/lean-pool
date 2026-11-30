/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Analytic.Polynomial
public import LeanPool.Hilbert16.Proof.Geometry.EndpointWeights
public import LeanPool.Hilbert16.Proof.Analysis.PositiveThetaBounds

/-!
# Measure and forcing estimates for a structural Melnikov connection

Source: §2.3, lines 243–249. These are estimates on the reference orbit and the
explicit measure; no perturbed half-orbit, gap, or derivative of a gap is assumed.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped Topology ContDiff

namespace Hilbert16.Melnikov

open Hilbert16Target (Plane)

/-- The endpoint-weight theorem supplies the quantitative measure bounds, integrable
normal forcing and weighted boundary limits needed in the Melnikov jump calculation.

Source: §2.3, lines 243–249; DAG `G06_MelnikovReferenceBounds`.

Proof:
1. Apply `ConnectionData.endpointWeights` to D, retaining its inverse clocks theta,
   tau and the measure clause for Q. The stated hypotheses on Q are exactly those
   of that clause, since arcDomain is open and contains the closed interval. Use
   psi(r)=r. Its derivative is one, so the two IsTheta comparisons are comparisons
   of rho(r), rho(1-r) with the displayed powers. The density and these powers are
   positive for 0<r<1. Unpack both IsBigO bounds in each comparison, remove absolute
   values by positivity, and take a reciprocal for each lower constant. Enlarge
   upper constants to positive ones, decrease lower constants to a common positive
   c, and intersect the four right neighborhoods with (0,1). This gives C>0 and
   0<delta<1 with the simultaneous inequalities. Keep the already supplied finite
   measure and exact pushforward representation.
2. The reference orbit is continuously differentiable because it solves the smooth
   X0 field, and its image is the open arc in the field domain. Composing continuous
   cofactor K with gamma gives continuity of cofactorAlong. The derivative of F is
   continuous on this domain, as are every Y and Z. Thus each normal forcing divided
   by 1+TZ is continuous: for T>=0 this denominator is at least one.
3. At either endpoint, smoothness of curve gives a local Lipschitz bound
   norm(curve(r)-curve(0)) <= L*r, or norm(curve(r)-curve(1)) <= L*(1-r).
   Substitute gamma=curve o theta and the endpoint limits of theta. Squaring these
   bounds and composing IsBigO shows that any z=O(norm(gamma-point)^2) is O(theta^2)
   or O((1-theta)^2). Apply the boundary clauses of endpointWeights with psi=id.
   This argument uses no continuity of z and works for all positive saddle ratios.
4. The quotient eval(P_b)/(1+TZ) is continuous on the compact closed arc and bounded
   there. The defining time pushforward of melnikovMeasure is supported on that arc.
   Its finite mass therefore makes every such quotient integrable, including signed
   samplers. Unfold map and withDensity. The time density is nonnegative because E
   is an exponential and the remaining factors are squares. The map/withDensity
   integrability and integral identities turn the quotient integral into the time
   integral of E*Q^2*eval(P_b)*sum(dF(e_j)^2)/(1+TZ). Their measurability hypotheses
   follow from smoothness along gamma; Q is smooth along the arc by hypothesis.
5. For an active column use hnormal and rearrange the scalar factors to identify
   this time integrand with E*B_b. For an inactive column hnormal makes B_b zero
   everywhere along gamma; its integrability and zero integral follow immediately.
   The sampler quotient remains integrable in both cases. All these estimates use
   the already fixed measure, independently of T; no uniform neighborhood in T is
   introduced and no differentiability of a gap is used.
-/
theorem connectionMelnikovBounds {I : Type*} [Fintype I]
    (D : ConnectionData I) (Q : Plane → ℝ)
    (P : I → MvPolynomial (Fin 2) ℝ) (active : I → Prop) [DecidablePred active]
    (hQ : ContDiffOn ℝ ∞ (Q ∘ D.curve) D.arcDomain)
    (hQ0 : Q (D.curve 0) = 0) (hdQ0 : deriv (Q ∘ D.curve) 0 ≠ 0)
    (hQ1 : Q (D.curve 1) = 0) (hdQ1 : deriv (Q ∘ D.curve) 1 ≠ 0)
    (hQpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < Q (D.curve r))
    (hnormal : ∀ b z, z ∈ D.closedArc →
      fderiv ℝ D.F z (D.Y b z) =
        if active b then Q z ^ 2 * MvPolynomial.eval z (P b) *
          ∑ j : Fin 2, (fderiv ℝ D.F z (Pi.single j 1)) ^ 2 else 0) :
    IsFiniteMeasure (D.melnikovMeasure Q) ∧
    (∃ ρ : ℝ → ℝ,
      ContDiffOn ℝ ∞ ρ (Ioo 0 1) ∧ (∀ r ∈ Ioo (0 : ℝ) 1, 0 < ρ r) ∧
      IntegrableOn ρ (Ioo 0 1) ∧
      D.melnikovMeasure Q = Measure.map D.curve
        ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun r ↦ ENNReal.ofReal (ρ r))) ∧
      ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ δ < 1 ∧
        ∀ r ∈ Ioo 0 δ,
          c * r ^ (D.muMinus / D.lambdaMinus + 1) ≤ ρ r ∧
          ρ r ≤ C * r ^ (D.muMinus / D.lambdaMinus + 1) ∧
          c * r ^ (D.lambdaPlus / D.muPlus + 1) ≤ ρ (1 - r) ∧
          ρ (1 - r) ≤ C * r ^ (D.lambdaPlus / D.muPlus + 1)) ∧
    Continuous D.cofactorAlong ∧
    (∀ z : ℝ → ℝ, z =O[atBot] (fun t ↦ ‖D.gamma t - D.pointMinus‖ ^ 2) →
      Tendsto (fun t ↦ D.integratingFactor t * z t) atBot (𝓝 0)) ∧
    (∀ z : ℝ → ℝ, z =O[atTop] (fun t ↦ ‖D.gamma t - D.pointPlus‖ ^ 2) →
      Tendsto (fun t ↦ D.integratingFactor t * z t) atTop (𝓝 0)) ∧
    ∀ T : ℝ, 0 ≤ T → ∀ b : I,
      let B := fun t ↦ fderiv ℝ D.F (D.gamma t) (D.Y b (D.gamma t)) /
        D.timeFactor T (D.gamma t)
      Continuous B ∧
      Integrable (fun t ↦ D.integratingFactor t * B t) ∧
      Integrable (fun z ↦ MvPolynomial.eval z (P b) / D.timeFactor T z)
        (D.melnikovMeasure Q) ∧
      (∫ t, D.integratingFactor t * B t) =
        if active b then
          ∫ z, MvPolynomial.eval z (P b) / D.timeFactor T z ∂D.melnikovMeasure Q
        else 0 := by
  obtain ⟨θ, τ, hθsmooth, _, _, _, hθrange, hγ, _, _, _, hθbot, hθtop, _, _, hend, _, hmeasure⟩ :=
    D.endpointWeights
  obtain ⟨hfinite, ρ, hρ, hρpos, hρint, _, hmap, htheta⟩ := hmeasure Q
    ⟨D.arcDomain, D.arcDomain_open, D.interval_subset_arcDomain, hQ⟩
    hQ0 hdQ0 hQ1 hdQ1 (fun r hr ↦ (hQpos r hr).ne')
  have ht := htheta (fun r : ℝ ↦ r) contDiffAt_id rfl (by simp)
  simp only [deriv_id'', abs_one, div_one] at ht
  obtain ⟨cU, CU, δU, hcU, hCU, hδU, hδU1, hU⟩ :=
    positiveThetaBounds ρ (D.muMinus / D.lambdaMinus + 1)
      (fun r hr ↦ (hρpos r hr).le) ht.1
  obtain ⟨cS, CS, δS, hcS, hCS, hδS, _, hS⟩ :=
    positiveThetaBounds (fun r ↦ ρ (1 - r)) (D.lambdaPlus / D.muPlus + 1)
      (fun r hr ↦ (hρpos (1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩).le) ht.2
  have hγmem (t : ℝ) : D.gamma t ∈ D.domain := by
    have hm : D.gamma t ∈ Set.range D.gamma := Set.mem_range_self t
    rw [D.gamma_range] at hm
    obtain ⟨r, hr, heq⟩ := hm
    rw [← heq]
    exact D.curve_mem_domain r (D.interval_subset_arcDomain ⟨hr.1.le, hr.2.le⟩)
  have hk : Continuous D.cofactorAlong :=
    D.K_smooth.continuousOn.comp_continuous D.gamma_integralCurve.continuous hγmem
  refine ⟨hfinite, ⟨ρ, hρ, hρpos, hρint, hmap, min cU cS, max CU CS,
    min δU δS, lt_min hcU hcS, lt_of_lt_of_le hCU (le_max_left _ _),
    lt_min hδU hδS, lt_of_le_of_lt (min_le_left _ _) hδU1, ?_⟩, hk, ?_⟩
  · intro r hr
    have hu := hU r ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩
    have hs := hS r ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_right _ _)⟩
    have hpu := Real.rpow_nonneg hr.1.le (D.muMinus / D.lambdaMinus + 1)
    have hps := Real.rpow_nonneg hr.1.le (D.lambdaPlus / D.muPlus + 1)
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hpu).trans hu.1,
      hu.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpu),
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hps).trans hs.1,
      hs.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hps)⟩
  · obtain ⟨_, _, _, hlimU, hlimS⟩ :=
      hend (fun r : ℝ ↦ r) contDiffAt_id rfl (by simp)
    have hd0 : DifferentiableAt ℝ D.curve 0 :=
      (D.curve_smooth.contDiffAt (D.arcDomain_open.mem_nhds
        (D.interval_subset_arcDomain (by norm_num)))).differentiableAt (by simp)
    have hd1 : DifferentiableAt ℝ D.curve 1 :=
      (D.curve_smooth.contDiffAt (D.arcDomain_open.mem_nhds
        (D.interval_subset_arcDomain (by norm_num)))).differentiableAt (by simp)
    have hdistU : (fun t ↦ ‖D.gamma t - D.pointMinus‖ ^ 2) =O[atBot]
        (fun t ↦ θ t ^ 2) := by
      have h := (isBigO_norm_left.mpr (hd0.isBigO_sub.comp_tendsto hθbot)).pow 2
      simpa only [Function.comp_def, hγ, ConnectionData.pointMinus, sub_zero] using h
    have hdistS : (fun t ↦ ‖D.gamma t - D.pointPlus‖ ^ 2) =O[atTop]
        (fun t ↦ (1 - θ t) ^ 2) := by
      have h := (isBigO_norm_left.mpr (hd1.isBigO_sub.comp_tendsto hθtop)).pow 2
      simpa only [Function.comp_def, hγ, ConnectionData.pointPlus, sub_sq_comm] using h
    refine ⟨fun z hz ↦ hlimU z (hz.trans hdistU),
      fun z hz ↦ hlimS z (hz.trans hdistS), ?_⟩
    intro T hT b
    dsimp only
    have hdf : Continuous (fun t ↦ fderiv ℝ D.F (D.gamma t)) :=
      (D.F_smooth.continuousOn_fderiv_of_isOpen D.domain_open (by simp)).comp_continuous
        D.gamma_integralCurve.continuous hγmem
    have hy : Continuous (fun t ↦ D.Y b (D.gamma t)) :=
      (D.Y_smooth b).continuousOn.comp_continuous D.gamma_integralCurve.continuous hγmem
    have hz : Continuous (fun t ↦ D.Z (D.gamma t)) :=
      D.Z_smooth.continuousOn.comp_continuous D.gamma_integralCurve.continuous hγmem
    have hden (t : ℝ) : 0 < 1 + T * D.Z (D.gamma t) :=
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hT (D.Z_nonneg _ (hγmem t)))
    refine ⟨(hdf.clm_apply hy).div
      (continuous_const.add (continuous_const.mul hz)) (fun t ↦ (hden t).ne'), ?_⟩
    have hclosedDom : D.closedArc ⊆ D.domain := by
      rintro z ⟨r, hr, rfl⟩
      exact D.curve_mem_domain r (D.interval_subset_arcDomain hr)
    have hγclosed (t : ℝ) : D.gamma t ∈ D.closedArc := by
      have hm : D.gamma t ∈ Set.range D.gamma := Set.mem_range_self t
      rw [D.gamma_range] at hm
      obtain ⟨r, hr, heq⟩ := hm
      exact ⟨r, ⟨hr.1.le, hr.2.le⟩, heq⟩
    have hcompact : IsCompact D.closedArc :=
      isCompact_Icc.image_of_continuousOn
        (D.curve_smooth.continuousOn.mono D.interval_subset_arcDomain)
    let f : Plane → ℝ := fun z ↦ MvPolynomial.eval z (P b) / D.timeFactor T z
    have hpolynomial : ContDiff ℝ ∞ (fun z : Plane ↦ MvPolynomial.eval z (P b)) :=
      (AnalyticOnNhd.eval_mvPolynomial (P b)).contDiff
    have hfcont : ContinuousOn f D.closedArc :=
      hpolynomial.continuous.continuousOn.div
        (continuousOn_const.add (continuousOn_const.mul
          (D.Z_smooth.continuousOn.mono hclosedDom)))
        (fun z hz ↦ (add_pos_of_pos_of_nonneg zero_lt_one
          (mul_nonneg hT (D.Z_nonneg z (hclosedDom hz)))).ne')
    have hsupp : ∀ᵐ z ∂D.melnikovMeasure Q, z ∈ D.closedArc := by
      apply (ae_map_iff D.gamma_integralCurve.continuous.measurable.aemeasurable
        hcompact.measurableSet).2
      exact Filter.Eventually.of_forall hγclosed
    have : IsFiniteMeasure (D.melnikovMeasure Q) := hfinite
    have hfint : Integrable f (D.melnikovMeasure Q) := by
      have hi := hfcont.integrableOn_compact (μ := D.melnikovMeasure Q) hcompact
      rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hsupp] at hi
    let w : ℝ → ℝ := fun t ↦ D.integratingFactor t * Q (D.gamma t) ^ 2 *
      ∑ j : Fin 2, (fderiv ℝ D.F (D.gamma t) (Pi.single j 1)) ^ 2
    have hE : Continuous D.integratingFactor := by
      apply continuous_iff_continuousAt.mpr
      intro t
      exact (((intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 0 t)
        hk.aestronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt).neg).exp).continuousAt
    have hQγ : Continuous (fun t ↦ Q (D.gamma t)) := by
      have hc := hQ.continuousOn.comp_continuous hθsmooth.continuous (fun t ↦
        D.interval_subset_arcDomain (Ioo_subset_Icc_self
          (hθrange ▸ Set.mem_range_self t)))
      simpa only [Function.comp_def, ← hγ] using hc
    have hwcont : Continuous w := by
      apply (hE.mul (hQγ.pow 2)).mul
      exact continuous_finsetSum _ (fun j _ ↦ (hdf.clm_apply continuous_const).pow 2)
    have hwpos (t : ℝ) : 0 ≤ w t :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
        (Finset.sum_nonneg (fun j _ ↦ sq_nonneg _))
    have hwm : Measurable (fun t ↦ ENNReal.ofReal (w t)) :=
      hwcont.measurable.ennreal_ofReal
    have hwfinite : ∀ᵐ t ∂(volume : Measure ℝ), ENNReal.ofReal (w t) < ⊤ :=
      Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)
    have htime : Integrable (fun t ↦ w t * f (D.gamma t)) := by
      have hi := hfint.comp_aemeasurable
        D.gamma_integralCurve.continuous.measurable.aemeasurable
      have hi' := (integrable_withDensity_iff_integrable_smul₀'
        hwm.aemeasurable hwfinite).1 hi
      simpa only [Function.comp_def, ENNReal.toReal_ofReal (hwpos _), smul_eq_mul] using hi'
    have hid : (∫ z, f z ∂D.melnikovMeasure Q) = ∫ t, w t * f (D.gamma t) := by
      rw [ConnectionData.melnikovMeasure, integral_map
        D.gamma_integralCurve.continuous.measurable.aemeasurable hfint.aestronglyMeasurable]
      rw [integral_withDensity_eq_integral_toReal_smul hwm hwfinite]
      simp only [ENNReal.toReal_ofReal (hwpos _), smul_eq_mul]
    by_cases hb : active b
    · have heq : (fun t ↦ D.integratingFactor t *
          (fderiv ℝ D.F (D.gamma t) (D.Y b (D.gamma t)) /
            D.timeFactor T (D.gamma t))) = (fun t ↦ w t * f (D.gamma t)) := by
        funext t
        rw [hnormal b _ (hγclosed t)]
        simp only [hb, ite_true]
        dsimp [w, f]
        ring
      refine ⟨?_, hfint, ?_⟩
      · rw [heq]
        exact htime
      · rw [heq]
        simp only [hb, ite_true]
        exact hid.symm
    · have heq : (fun t ↦ D.integratingFactor t *
          (fderiv ℝ D.F (D.gamma t) (D.Y b (D.gamma t)) /
            D.timeFactor T (D.gamma t))) = (fun _ : ℝ ↦ 0) := by
        funext t
        rw [hnormal b _ (hγclosed t)]
        simp only [hb, ite_false, zero_div, mul_zero]
      refine ⟨?_, hfint, ?_⟩
      · rw [heq]
        exact integrable_zero _ _ _
      · rw [heq]
        simp only [hb, ite_false, integral_zero]

end Hilbert16.Melnikov
