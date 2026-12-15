/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Topology.Order.ExtendFrom
public import LeanPool.Hilbert16.Proof.Geometry.ConnectionData
public import LeanPool.Hilbert16.Proof.Analysis.TwoSidedTaylorBound
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrability of a quadratically vanishing forcing on a saddle connection

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, line 249.
DAG: `G06B_QuadraticForcingIntegrable`. The given positive endpoint coefficients
are used to dominate the transformed forcing; no measure finiteness is assumed.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped Topology ContDiff
open Hilbert16Target (Plane)

namespace Hilbert16.Melnikov.ConnectionData

variable {I : Type*} [Fintype I]

/-- Quadratic endpoint zeros make the weighted forcing integrable in the original time.

Source: §2.3, lines 243–249 of `Hilbert16_PowerLowerBound_Proof.tex`.
Proof (the remaining integration obligation):
1. Put g=G composed with curve. On a compact neighborhood of each endpoint, its
   C2 regularity bounds the second derivative. Its zero value and first derivative
   give |g(s)|<=C*s^2 near zero and |g(1-r)|<=C*r^2 near zero, by Taylor's bound.
2. The two positive weight limits bound E(tau(s)) by constants times s^betaMinus
   and E(tau(1-r)) by constants times r^betaPlus. The clock limits bound
   |tau'(s)| and |tau'(1-r)| by constants divided by the inward coordinate.
   For the second assertion, the chain rule identifies the absolute derivative
   of tau(1-r) with |tau'(1-r)|. Thus the absolute transformed forcing is bounded
   by C*s^(betaMinus+1) or C*r^(betaPlus+1) on the respective tails.
3. Both exponents exceed -1, because all saddle rates are positive. Apply
   intervalIntegral.integrableOn_Ioo_rpow_iff. At the right end use reflection
   s=1-r. On the remaining compact middle interval, the transformed forcing is
   continuous: E is continuous by finite-interval FTC for K composed with gamma,
   and g and tau' are continuous there. Hence it is integrable on that interval.
   Domination on the tails and finite union with the middle prove integrability
   of s -> |tau'(s)| * E(tau(s)) * G(gamma(tau(s))) over (0,1).
4. Apply integrableOn_image_iff_integrableOn_abs_deriv_smul on (0,1) with f=tau
   and g(t)=E(t)*G(gamma(t)). The open-domain smoothness supplies the derivative,
   the supplied injectivity and image identify the image with all real times,
   and hcurve identifies the pullback G with g. This proves full-line Integrable,
   without assuming a convergent improper integral or a sign for G.

The zero forcing is allowed. G need only be smooth after restriction to the arc;
no global regularity or measurability of its arbitrary off-arc values is needed.
-/
theorem quadraticForcingIntegrable
    (D : Hilbert16.Melnikov.ConnectionData I) (τ : ℝ → ℝ)
    (hτ : ContDiffOn ℝ ∞ τ (Ioo 0 1))
    (hτinj : InjOn τ (Ioo 0 1)) (hτrange : τ '' Ioo 0 1 = univ)
    (hcurve : ∀ s ∈ Ioo 0 1, D.gamma (τ s) = D.curve s)
    (hτpos : ∀ s ∈ Ioo 0 1, 0 < deriv τ s)
    (hweight : ∃ LM LP : ℝ, 0 < LM ∧ 0 < LP ∧
      Tendsto (fun r ↦ D.integratingFactor (τ r) / r ^ (D.muMinus / D.lambdaMinus))
        (𝓝[>] 0) (𝓝 LM) ∧
      Tendsto (fun r ↦ D.integratingFactor (τ (1 - r)) / r ^ (D.lambdaPlus / D.muPlus))
        (𝓝[>] 0) (𝓝 LP))
    (hspeedMinus : Tendsto (fun r ↦ r * |deriv τ r|)
      (𝓝[>] 0) (𝓝 (D.lambdaMinus⁻¹)))
    (hspeedPlus : Tendsto (fun r ↦ r * |deriv (fun s ↦ τ (1 - s)) r|)
      (𝓝[>] 0) (𝓝 (D.muPlus⁻¹)))
    (G : Plane → ℝ)
    (hG : ∃ U : Set ℝ, IsOpen U ∧ Icc (0 : ℝ) 1 ⊆ U ∧
      ContDiffOn ℝ ∞ (fun s ↦ G (D.curve s)) U)
    (hG0 : G (D.curve 0) = 0) (hdG0 : deriv (fun s ↦ G (D.curve s)) 0 = 0)
    (hG1 : G (D.curve 1) = 0) (hdG1 : deriv (fun s ↦ G (D.curve s)) 1 = 0) :
    Integrable (fun t ↦ D.integratingFactor t * G (D.gamma t)) := by
  obtain ⟨U, hU, hsub, hg⟩ := hG
  obtain ⟨LM, LP, _, _, hWM, hWP⟩ := hweight
  let g : ℝ → ℝ := fun s ↦ G (D.curve s)
  let f : ℝ → ℝ := fun s ↦ |deriv τ s| * (D.integratingFactor (τ s) * g s)
  have hdg0 : HasDerivAt g 0 0 := by
    simpa only [g, hdG0] using
      ((hg.contDiffAt (hU.mem_nhds (hsub (show (0 : ℝ) ∈ Icc 0 1 by norm_num)))).differentiableAt
        (by simp)).hasDerivAt
  have hdg1 : HasDerivAt g 0 1 := by
    simpa only [g, hdG1] using
      ((hg.contDiffAt (hU.mem_nhds (hsub (show (1 : ℝ) ∈ Icc 0 1 by norm_num)))).differentiableAt
        (by simp)).hasDerivAt
  -- The positive endpoint powers tend to zero. Multiplying back the weight ratios
  -- therefore shows that the integrating factor itself tends to zero at both ends.
  have hEM : Tendsto (fun r ↦ D.integratingFactor (τ r)) (𝓝[>] 0) (𝓝 0) := by
    have hp0 : Tendsto (fun r : ℝ ↦ r ^ (D.muMinus / D.lambdaMinus))
        (𝓝[>] 0) (𝓝 0) :=
      (show Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
        |>.rpow_const_nhds_zero
        (div_pos D.muMinus_pos D.lambdaMinus_pos)
    have hm := hWM.mul hp0
    simp only [mul_zero] at hm
    apply hm.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos hr _))
  have hEP : Tendsto (fun r ↦ D.integratingFactor (τ (1 - r)))
      (𝓝[>] 0) (𝓝 0) := by
    have hp0 : Tendsto (fun r : ℝ ↦ r ^ (D.lambdaPlus / D.muPlus))
        (𝓝[>] 0) (𝓝 0) :=
      (show Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
        |>.rpow_const_nhds_zero (div_pos D.lambdaPlus_pos D.muPlus_pos)
    have hm := hWP.mul hp0
    simp only [mul_zero] at hm
    apply hm.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos hr _))
  have hgM : Tendsto (fun r ↦ g r / r) (𝓝[>] 0) (𝓝 0) := by
    simpa [g, hG0, div_eq_mul_inv, mul_comm] using hdg0.tendsto_slope_zero_right
  have hgP : Tendsto (fun r ↦ g (1 - r) / r) (𝓝[>] 0) (𝓝 0) := by
    have hd : HasDerivAt (fun r ↦ g (1 - r)) 0 0 := by
      have hdg1' : HasDerivAt g 0 (1 - (0 : ℝ)) := by simpa using hdg1
      simpa only [Function.comp_def, zero_mul] using
        hdg1'.comp 0 ((hasDerivAt_id (0 : ℝ)).const_sub 1)
    simpa [g, hG1, div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero_right
  have hfM : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have hm := (hspeedMinus.mul hEM).mul hgM
    simp only [mul_zero] at hm
    apply hm.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    dsimp [f]
    field_simp [ne_of_gt (show 0 < r from hr)]
  have hfP' : Tendsto (fun r ↦ f (1 - r)) (𝓝[>] 0) (𝓝 0) := by
    have hm := (hspeedPlus.mul hEP).mul hgP
    simp only [mul_zero] at hm
    apply hm.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [deriv_comp_const_sub, abs_neg]
    dsimp [f]
    field_simp [ne_of_gt (show 0 < r from hr)]
  have hreflect : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (show Tendsto (fun s : ℝ ↦ s) (𝓝[<] 1) (𝓝 1) from nhdsWithin_le_nhds))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change 0 < 1 - s
      exact sub_pos.mpr hs
  have hfP : Tendsto f (𝓝[<] 1) (𝓝 0) := by
    simpa only [Function.comp_def, sub_sub_cancel] using hfP'.comp hreflect
  have hγmem (t : ℝ) : D.gamma t ∈ D.domain := by
    have hm : D.gamma t ∈ Set.range D.gamma := Set.mem_range_self t
    rw [D.gamma_range] at hm
    obtain ⟨r, hr, heq⟩ := hm
    rw [← heq]
    exact D.curve_mem_domain r (D.interval_subset_arcDomain ⟨hr.1.le, hr.2.le⟩)
  have hk : Continuous D.cofactorAlong :=
    D.K_smooth.continuousOn.comp_continuous D.gamma_integralCurve.continuous hγmem
  have hE : Continuous D.integratingFactor :=
    Real.continuous_exp.comp (continuous_iff_continuousAt.mpr fun t ↦
      (intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 0 t)
        hk.aestronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt).continuousAt).neg
  have hfc : ContinuousOn f (Ioo 0 1) :=
    ((hτ.deriv_of_isOpen (m := 0) isOpen_Ioo (by simp)).continuousOn.abs).mul
      ((hE.comp_continuousOn hτ.continuousOn).mul
        (hg.continuousOn.mono (fun _ hs ↦ hsub ⟨hs.1.le, hs.2.le⟩)))
  -- Extend by the endpoint limits; compact-interval integrability gives the
  -- open-interval statement without any improper-integral convention.
  have hfi : IntegrableOn f (Ioo 0 1) :=
    (((continuousOn_Icc_extendFrom_Ioo hfc hfM hfP).integrableOn_compact
      isCompact_Icc).mono_set
      Ioo_subset_Icc_self).congr_fun (extendFrom_extends hfc) measurableSet_Ioo
  have hτd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt τ (deriv τ s) (Ioo 0 1) s :=
    fun s hs ↦ ((hτ.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt
      (by simp)).hasDerivAt.hasDerivWithinAt
  have hchange := integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioo hτd hτinj (fun t ↦ D.integratingFactor t * G (D.gamma t))
  rw [hτrange, integrableOn_univ] at hchange
  apply hchange.mpr
  apply hfi.congr_fun _ measurableSet_Ioo
  intro s hs
  simp only [f, g, smul_eq_mul, hcurve s hs, abs_of_pos (hτpos s hs)]

end Hilbert16.Melnikov.ConnectionData
