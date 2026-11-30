/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ConnectionData
public import LeanPool.Hilbert16.Proof.Analysis.RegularSingularWeight
public import LeanPool.Hilbert16.Proof.Analysis.RegularInwardCoordinate
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Endpoint power limits in regular inward coordinates

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 243–249.
DAG: `G06B_EndpointPowerLimits`. This is the analytic use of the supplied arc clock,
without any existential reselection of that clock or hypothesis of endpoint estimates.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped Topology ContDiff
open Hilbert16Target (Plane)

namespace Hilbert16.Melnikov.ConnectionData

variable {I : Type*} [Fintype I]

/-- Positive endpoint coefficients, clock limits and vanishing weighted quadratic errors.

Source: §2.3, lines 243–249 of `Hilbert16_PowerLowerBound_Proof.tex`.
The hypotheses spell out the speed and clock conclusions of `arcCofactorReduction`.
They concern the actual orbit, and do not assume any integrating-factor limit.

Proof (the remaining analytic obligation):
1. The identity gamma = curve composed with theta and its range give smoothness of
   gamma. Compose with the smooth cofactor K. Differentiate the finite oriented
   primitive in the definition of integratingFactor by the fundamental theorem:
   E > 0, E(0)=1, and E'=-K(gamma)*E. Smoothness of the primitive follows by the
   ordinary derivative criterion for each finite order, so E is smooth.
2. For w(s)=E(tau(s)), chain rule and tau'=1/a give w'=-K(curve(s))*w/a(s).
   At the source use a(r), K(curve(r)), w(r). At the target use -a(1-r),
   K(curve(1-r)), w(1-r); its velocity derivative is -muPlus, not +muPlus.
   Shrink to a closed positive interval whose reflection lies in N. All C2/C1
   and nonvanishing assumptions of regularSingularWeight follow from hreg, hapos,
   the two endpoint jets, and the cofactor values. It gives positive limiting
   coefficients with exponents muMinus/lambdaMinus and lambdaPlus/muPlus.
3. The same lemma gives r/|a(r)| and r/|a(1-r)| tending to the reciprocals of
   lambdaMinus and muPlus. Use tau'=1/a and the chain rule for tau(1-r) to obtain
   the corresponding limits of r times the absolute clock derivative.
4. Fix psi as in the conclusion, and put d=psi'(0)>0. Its derivative-slope limit
   gives psi(r)/r -> d, and C1 regularity gives psi'(r)->d. Thus psi is positive
   near zero, and r/psi(r)->1/d. Multiply the canonical weight ratio by
   (r/psi(r))^beta to get the required coefficient L*d^(-beta)>0.
   The real-power product and quotient identities are used only on positive bases.
   Multiply each canonical clock limit by (psi(r)/r)/|psi'(r)| to get the stated
   clock limit in the new coordinate. Only a neighborhood of zero is involved.
5. Range theta is (0,1), theta tends to 0 atBot and to 1 atTop. Compose the
   positive-side estimates with theta or 1-theta respectively; tau(theta(t))=t
   identifies the actual E(t). The big-O bound on z and the weight bound then give
   |E(t)*z(t)| <= C*psi(r(t))^(beta+2) eventually. Both beta are positive, since
   all four rates in D are positive; beta+2>0. Continuity of psi at zero and its
   eventual positivity make this power tend to zero. Squeeze to obtain each
   weighted boundary limit. No regularity of z is needed beyond the stated big-O.

The incoming velocity retains its sign until absolute values are taken. No bound
uniform over saddle ratios is claimed. No endpoint value of tau or E composed with
tau is used. The index type may be empty, and psi may be arbitrary away from zero.
-/
theorem endpointPowerLimits
    (D : Hilbert16.Melnikov.ConnectionData I) (N : Set ℝ) (a θ τ : ℝ → ℝ)
    (hreg : IsOpen N ∧ Icc (0 : ℝ) 1 ⊆ N ∧ N ⊆ D.arcDomain ∧ ContDiffOn ℝ ∞ a N)
    (hapos : ∀ s ∈ Ioo 0 1, 0 < a s) (ha0 : a 0 = 0) (ha1 : a 1 = 0)
    (haMinus : HasDerivAt a D.lambdaMinus 0) (haPlus : HasDerivAt a (-D.muPlus) 1)
    (hclock : ContDiff ℝ ∞ θ ∧ ContDiffOn ℝ ∞ τ (Ioo 0 1) ∧
        StrictMono θ ∧ StrictMonoOn τ (Ioo 0 1) ∧
        range θ = Ioo 0 1 ∧ τ '' Ioo 0 1 = univ ∧
        (∀ t, D.gamma t = D.curve (θ t)) ∧
        (∀ t, τ (θ t) = t) ∧
        (∀ s ∈ Ioo 0 1, θ (τ s) = s ∧ D.gamma (τ s) = D.curve s) ∧
        (∀ t, HasDerivAt θ (a (θ t)) t) ∧
        (∀ s ∈ Ioo 0 1, HasDerivAt τ (a s)⁻¹ s) ∧
        (∀ s ∈ Ioo 0 1, τ s = ∫ u in θ 0..s, (a u)⁻¹) ∧
        Tendsto θ atBot (𝓝 0) ∧ Tendsto θ atTop (𝓝 1) ∧
        Tendsto τ (𝓝[>] 0) atBot ∧ Tendsto τ (𝓝[<] 1) atTop)
    (hcofactor : D.K (D.curve 0) = -D.muMinus ∧ D.K (D.curve 1) = D.lambdaPlus) :
    let βMinus := D.muMinus / D.lambdaMinus
    let βPlus := D.lambdaPlus / D.muPlus
    ∀ (ψ : ℝ → ℝ), ContDiffAt ℝ ∞ ψ 0 → ψ 0 = 0 → 0 < deriv ψ 0 →
        (∃ LMinus LPlus : ℝ, 0 < LMinus ∧ 0 < LPlus ∧
          Tendsto (fun r ↦ D.integratingFactor (τ r) / (ψ r) ^ βMinus) (𝓝[>] 0) (𝓝 LMinus) ∧
          Tendsto (fun r ↦ D.integratingFactor (τ (1 - r)) / (ψ r) ^ βPlus)
            (𝓝[>] 0) (𝓝 LPlus)) ∧
        Tendsto (fun r ↦ ψ r * |deriv τ r / deriv ψ r|)
          (𝓝[>] 0) (𝓝 (D.lambdaMinus⁻¹)) ∧
        Tendsto (fun r ↦ ψ r * |deriv (fun s ↦ τ (1 - s)) r / deriv ψ r|)
          (𝓝[>] 0) (𝓝 (D.muPlus⁻¹)) ∧
        (∀ z : ℝ → ℝ, z =O[atBot] (fun t ↦ (ψ (θ t)) ^ 2) →
          Tendsto (fun t ↦ D.integratingFactor t * z t) atBot (𝓝 0)) ∧
        (∀ z : ℝ → ℝ, z =O[atTop] (fun t ↦ (ψ (1 - θ t)) ^ 2) →
          Tendsto (fun t ↦ D.integratingFactor t * z t) atTop (𝓝 0)) := by
  rcases hreg with ⟨hN, hIN, hND, ha⟩
  rcases hclock with ⟨hθ, hτ, _, _, hθrange, _, hγ, hτθ, hθτ, _, hτd,
    _, hθminus, hθplus, _, _⟩
  have hθmem (t : ℝ) : θ t ∈ Ioo (0 : ℝ) 1 := hθrange ▸ mem_range_self t
  have hk : ContDiffOn ℝ ∞ (fun r ↦ D.K (D.curve r)) N :=
    D.K_smooth.comp (D.curve_smooth.mono hND) (fun r hr ↦ D.curve_mem_domain r (hND hr))
  have hc : Continuous D.cofactorAlong := by
    have hcomp : Continuous (fun t ↦ D.K (D.curve (θ t))) :=
      hk.continuousOn.comp_continuous hθ.continuous (fun t ↦ hIN (Ioo_subset_Icc_self (hθmem t)))
    change Continuous (fun t ↦ D.K (D.gamma t))
    simpa only [hγ] using hcomp
  have hprimitive (t : ℝ) : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, D.cofactorAlong u)
      (D.cofactorAlong t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hprimC : ContDiff ℝ 1 (fun t ↦ ∫ u in (0 : ℝ)..t, D.cofactorAlong u) :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hprimitive t).differentiableAt,
      by convert hc using 1; ext t; exact (hprimitive t).deriv⟩
  have hEC : ContDiff ℝ 1 D.integratingFactor := hprimC.neg.exp
  have hEd (t : ℝ) : HasDerivAt D.integratingFactor
      (-D.K (D.gamma t) * D.integratingFactor t) t := by
    convert (hprimitive t).neg.exp using 1
    · rfl
    · simp [integratingFactor, cofactorAlong, mul_comm]
  have hwC : ContDiffOn ℝ 1 (fun r ↦ D.integratingFactor (τ r)) (Ioo 0 1) :=
    hEC.comp_contDiffOn (hτ.of_le (by norm_num))
  have hwd (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun r ↦ D.integratingFactor (τ r))
        (-(D.K (D.curve r) / a r) * D.integratingFactor (τ r)) r := by
    convert (hEd (τ r)).comp r (hτd r hr) using 1
    · rfl
    · rw [(hθτ r hr).2]; ring
  obtain ⟨Lm, _, _, hLm, _, _, _, _, hwm, _, ham, _⟩ :=
    regularSingularWeight a (fun r ↦ D.K (D.curve r))
      (fun r ↦ D.integratingFactor (τ r)) 1 N (by norm_num) hN hIN
      (ha.of_le (by norm_num)) (hk.of_le (by norm_num)) ha0
      (by rw [haMinus.deriv]; exact ne_of_gt D.lambdaMinus_pos)
      (fun r hr ↦ ne_of_gt (hapos r hr)) hwC
      (fun r _ ↦ Real.exp_pos _) (fun r hr ↦ (hwd r hr).deriv)
  simp only [haMinus.deriv, hcofactor.1, neg_neg] at hwm ham
  have hreflect : ContDiff ℝ ∞ (fun r : ℝ ↦ 1 - r) := contDiff_const.sub contDiff_id
  have hreflect_mem (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : 1 - r ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hrN : Icc (0 : ℝ) 1 ⊆ (fun r : ℝ ↦ 1 - r) ⁻¹' N := by
    intro r hr
    apply hIN
    constructor <;> linarith [hr.1, hr.2]
  have hapC : ContDiffOn ℝ 2 (fun r ↦ -a (1 - r)) ((fun r : ℝ ↦ 1 - r) ⁻¹' N) :=
    ((ha.of_le (by norm_num)).comp (hreflect.of_le (by norm_num)).contDiffOn
      (fun _ hr ↦ hr)).neg
  have hkpC : ContDiffOn ℝ 1 (fun r ↦ D.K (D.curve (1 - r)))
      ((fun r : ℝ ↦ 1 - r) ⁻¹' N) :=
    (hk.of_le (by norm_num)).comp (hreflect.of_le (by norm_num)).contDiffOn (fun _ hr ↦ hr)
  have hwpC : ContDiffOn ℝ 1 (fun r ↦ D.integratingFactor (τ (1 - r))) (Ioo 0 1) :=
    hwC.comp (hreflect.of_le (by norm_num)).contDiffOn hreflect_mem
  have hapd : HasDerivAt (fun r ↦ -a (1 - r)) (-D.muPlus) 0 := by
    have hp : HasDerivAt a (-D.muPlus) (1 - (0 : ℝ)) := by simpa using haPlus
    convert (hp.comp 0 ((hasDerivAt_id (0 : ℝ)).const_sub 1)).neg using 1
    · rfl
    · ring
  obtain ⟨Lp, _, _, hLp, _, _, _, _, hwp, _, hap, _⟩ :=
    regularSingularWeight (fun r ↦ -a (1 - r)) (fun r ↦ D.K (D.curve (1 - r)))
      (fun r ↦ D.integratingFactor (τ (1 - r))) 1 _ (by norm_num)
      (hN.preimage hreflect.continuous) hrN hapC hkpC (by simp [ha1])
      (by rw [hapd.deriv]; exact neg_ne_zero.mpr (ne_of_gt D.muPlus_pos))
      (fun r hr ↦ neg_ne_zero.mpr (ne_of_gt (hapos _ (hreflect_mem r hr)))) hwpC
      (fun r _ ↦ Real.exp_pos _) (by
        intro r hr
        convert ((hwd (1 - r) (hreflect_mem r hr)).comp r
          ((hasDerivAt_id r).const_sub 1)).deriv using 1
        · rfl
        · simp only [div_neg, neg_mul, mul_neg, mul_one, neg_neg])
  simp only [hapd.deriv, sub_zero, hcofactor.2, neg_div_neg_eq, abs_neg] at hwp hap
  have hrpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hrI : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT (by norm_num)
  have htm : Tendsto (fun r ↦ r * |deriv τ r|) (𝓝[>] 0) (𝓝 D.lambdaMinus⁻¹) := by
    rw [abs_of_pos D.lambdaMinus_pos, one_div] at ham
    apply ham.congr'
    filter_upwards [hrI] with r hr
    rw [(hτd r hr).deriv, abs_inv, div_eq_mul_inv]
  have htp : Tendsto (fun r ↦ r * |deriv (fun s ↦ τ (1 - s)) r|)
      (𝓝[>] 0) (𝓝 D.muPlus⁻¹) := by
    rw [abs_of_pos D.muPlus_pos, one_div] at hap
    apply hap.congr'
    filter_upwards [hrI] with r hr
    have hd : HasDerivAt (fun s ↦ τ (1 - s)) (-(a (1 - r))⁻¹) r := by
      convert (hτd (1 - r) (hreflect_mem r hr)).comp r
        ((hasDerivAt_id r).const_sub 1) using 1
      · rfl
      · ring
    rw [hd.deriv, abs_neg, abs_inv, div_eq_mul_inv]
  have hβm : 0 < D.muMinus / D.lambdaMinus := div_pos D.muMinus_pos D.lambdaMinus_pos
  have hβp : 0 < D.lambdaPlus / D.muPlus := div_pos D.lambdaPlus_pos D.muPlus_pos
  have hrzero : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hem : Tendsto (fun r ↦ D.integratingFactor (τ r)) (𝓝[>] 0) (𝓝 0) := by
    have h := hwm.mul (hrzero.rpow_const_nhds_zero hβm)
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [hrpos] with r hr
    exact div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos hr _))
  have hep : Tendsto (fun r ↦ D.integratingFactor (τ (1 - r))) (𝓝[>] 0) (𝓝 0) := by
    have h := hwp.mul (hrzero.rpow_const_nhds_zero hβp)
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [hrpos] with r hr
    exact div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos hr _))
  have hθm : Tendsto θ atBot (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hθminus, Eventually.of_forall (fun t ↦ (hθmem t).1)⟩
  have hθp0 : Tendsto (fun t ↦ 1 - θ t) atTop (𝓝 0) := by
    convert tendsto_const_nhds.sub hθplus using 1
    simp
  have hθp : Tendsto (fun t ↦ 1 - θ t) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hθp0,
      Eventually.of_forall (fun t ↦ sub_pos.mpr (hθmem t).2)⟩
  have hemTime : Tendsto D.integratingFactor atBot (𝓝 0) := by
    convert hem.comp hθm using 1
    ext t
    exact congrArg D.integratingFactor (hτθ t).symm
  have hepTime : Tendsto D.integratingFactor atTop (𝓝 0) := by
    convert hep.comp hθp using 1
    ext t
    simp only [Function.comp_apply, sub_sub_cancel, hτθ]
  dsimp only
  intro ψ hψ hψ0 hψd
  obtain ⟨hweight, htime⟩ := regularInwardCoordinate ψ hψ hψ0 hψd
  refine ⟨⟨Lm / (deriv ψ 0) ^ (D.muMinus / D.lambdaMinus),
      Lp / (deriv ψ 0) ^ (D.lambdaPlus / D.muPlus),
      div_pos hLm (Real.rpow_pos_of_pos hψd _),
      div_pos hLp (Real.rpow_pos_of_pos hψd _),
      hweight _ _ _ hwm, hweight _ _ _ hwp⟩, htime _ _ htm, htime _ _ htp, ?_, ?_⟩
  · intro z hz
    have hψlim : Tendsto ψ (𝓝 0) (𝓝 0) := by
      simpa only [hψ0] using hψ.continuousAt.tendsto
    have hzlim : Tendsto z atBot (𝓝 0) := hz.trans_tendsto (by
      convert (hψlim.comp hθminus).pow 2 using 1 <;> norm_num)
    convert hemTime.mul hzlim using 1
    simp
  · intro z hz
    have hψlim : Tendsto ψ (𝓝 0) (𝓝 0) := by
      simpa only [hψ0] using hψ.continuousAt.tendsto
    have hzlim : Tendsto z atTop (𝓝 0) := hz.trans_tendsto (by
      convert (hψlim.comp hθp0).pow 2 using 1 <;> norm_num)
    convert hepTime.mul hzlim using 1
    simp

end Hilbert16.Melnikov.ConnectionData
