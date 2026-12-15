/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ConnectionData
public import LeanPool.Hilbert16.Proof.Geometry.MelnikovMeasure
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import LeanPool.Hilbert16.Analysis.WeightedSimpleZeroLimit
public import LeanPool.Hilbert16.Analysis.IntegrableFromEndpointLimits
public import LeanPool.Hilbert16.Analysis.PowerQuotientLimit
public import LeanPool.Hilbert16.Analysis.PowerDensityCoordinateTheta
public import LeanPool.Hilbert16.Proof.Geometry.IntegratingFactorSmooth
public import LeanPool.Hilbert16.Proof.Geometry.ArcGradientSquareSmooth
public import LeanPool.Hilbert16.Proof.Geometry.ArcGradientSquarePositive
public import LeanPool.Hilbert16.Analysis.WeightedArcSubstitution

/-!
# Positive arc density of the Melnikov measure

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 246–249.
DAG: `G06B_MelnikovArcDensity`. The density is the actual pushforward density,
with the Euclidean coordinate-square expression used by melnikovMeasure.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped Topology ContDiff
open Hilbert16Target (Plane)

namespace Hilbert16.Melnikov.ConnectionData

variable {I : Type*} [Fintype I]

/-- The actual Melnikov measure has a finite smooth positive arc density.

Source: §2.3, lines 246–249 of `Hilbert16_PowerLowerBound_Proof.tex`.
Proof (the remaining measure obligation):
1. Smoothness of gamma and K on its range gives smooth K composed with gamma.
   The finite oriented primitive and exp are smooth, so E is smooth and positive.
   Write q(s)=Q(curve(s)) and J(s)=sum_j (dF(curve(s))(e_j))^2.
   Smoothness of F on its open domain makes J smooth on arcDomain. Since the
   covector dF is nonzero on [0,1], at least one coordinate is nonzero there:
   otherwise expanding any vector in the coordinate basis makes the covector zero.
   Therefore J>0 on [0,1]. Define the total h(s)=E(tau(s))*q(s)^2*J(s)*|tau'(s)|.
2. On (0,1), tau'>0, q is nonzero and E,J>0. Absolute value may be replaced
   by tau', so h is smooth and strictly positive there. Endpoint slope limits
   give q(r)/r -> q'(0)!=0 and q(1-r)/r -> -q'(1)!=0. Combine their squares,
   continuity of J, and the supplied weight and clock limits to obtain positive
   finite limits of h(r)/r^(betaMinus+1) and h(1-r)/r^(betaPlus+1).
3. The positive finite limits give two-sided bounds on each tail, hence tail
   integrability by integrableOn_Ioo_rpow_iff, since betaMinus,betaPlus>0.
   Interior continuity gives integrability on a compact middle interval. Union
   and domination yield IntegrableOn h (0,1).
4. Unfold melnikovMeasure. For each Borel plane set A, apply
   lintegral_image_eq_lintegral_abs_deriv_mul to tau on (0,1), using its supplied
   injectivity, derivative and full image, with the nonnegative time density
   multiplied by the indicator of gamma inverse A. Substitute hcurve and the
   definition of h, and combine ENNReal.ofReal products of nonnegative factors.
   This identifies the measure on A with map curve of the stated withDensity
   measure. Only measurability of curve on the restricted interval is required;
   obtain its almost-everywhere measurability from its smoothness on arcDomain
   and absolute continuity of withDensity with respect to the restricted volume.
5. Integrability and nonnegativity of h make its ofReal lintegral finite. Apply
   isFiniteMeasure_withDensity; the pushforward of a finite measure is finite.
   Use the measure equality from step 4 to conclude IsFiniteMeasure.
6. For any allowed psi, let d=psi'(0)>0. The slope and derivative limits give
   psi(r)/r -> d and |psi'(r)| -> d, and psi(r)>0 eventually. Divide each density
   ratio by |psi'(r)| and multiply by (r/psi(r))^(beta+1). Its limit is the previous
   positive coefficient divided by d^(beta+2). Eventual positive upper and lower
   bounds give both Big-O comparisons, hence the two IsTheta assertions.

No sign of Q is imposed. A zero Q is excluded by its simple zeros and interior
nonvanishing; no two-dimensional area-density assertion is made. All clock and
curve identities concern the supplied functions, not newly chosen witnesses.
-/
theorem melnikovArcDensity
    (D : Hilbert16.Melnikov.ConnectionData I) (τ : ℝ → ℝ)
    (hτ : ContDiffOn ℝ ∞ τ (Ioo 0 1))
    (hτinj : InjOn τ (Ioo 0 1)) (hτrange : τ '' Ioo 0 1 = univ)
    (hcurve : ∀ s ∈ Ioo 0 1, D.gamma (τ s) = D.curve s)
    (hτpos : ∀ s ∈ Ioo 0 1, 0 < deriv τ s)
    (hγsmooth : ContDiff ℝ ∞ D.gamma)
    (hweight : ∃ LM LP : ℝ, 0 < LM ∧ 0 < LP ∧
      Tendsto (fun r ↦ D.integratingFactor (τ r) / r ^ (D.muMinus / D.lambdaMinus))
        (𝓝[>] 0) (𝓝 LM) ∧
      Tendsto (fun r ↦ D.integratingFactor (τ (1 - r)) / r ^ (D.lambdaPlus / D.muPlus))
        (𝓝[>] 0) (𝓝 LP))
    (hspeedMinus : Tendsto (fun r ↦ r * |deriv τ r|)
      (𝓝[>] 0) (𝓝 (D.lambdaMinus⁻¹)))
    (hspeedPlus : Tendsto (fun r ↦ r * |deriv (fun s ↦ τ (1 - s)) r|)
      (𝓝[>] 0) (𝓝 (D.muPlus⁻¹))) :
    let βMinus := D.muMinus / D.lambdaMinus
    let βPlus := D.lambdaPlus / D.muPlus
    ∀ Q : Plane → ℝ,
        (∃ U : Set ℝ, IsOpen U ∧ Icc (0 : ℝ) 1 ⊆ U ∧
          ContDiffOn ℝ ∞ (fun s ↦ Q (D.curve s)) U) →
        Q (D.curve 0) = 0 → deriv (fun s ↦ Q (D.curve s)) 0 ≠ 0 →
        Q (D.curve 1) = 0 → deriv (fun s ↦ Q (D.curve s)) 1 ≠ 0 →
        (∀ s ∈ Ioo 0 1, Q (D.curve s) ≠ 0) →
        IsFiniteMeasure (D.melnikovMeasure Q) ∧
        ∃ h : ℝ → ℝ,
          ContDiffOn ℝ ∞ h (Ioo 0 1) ∧
          (∀ s ∈ Ioo 0 1, 0 < h s) ∧ IntegrableOn h (Ioo 0 1) ∧
          (∀ s ∈ Ioo 0 1, h s =
            D.integratingFactor (τ s) * Q (D.curve s) ^ 2 *
              (∑ j : Fin 2, (fderiv ℝ D.F (D.curve s) (Pi.single j 1)) ^ 2) *
              |deriv τ s|) ∧
          D.melnikovMeasure Q = Measure.map D.curve
            ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun s ↦ ENNReal.ofReal (h s))) ∧
          ∀ (ψ : ℝ → ℝ), ContDiffAt ℝ ∞ ψ 0 → ψ 0 = 0 → 0 < deriv ψ 0 →
            ((fun r ↦ h r / |deriv ψ r|) =Θ[𝓝[>] 0] (fun r ↦ (ψ r) ^ (βMinus + 1))) ∧
            ((fun r ↦ h (1 - r) / |deriv ψ r|) =Θ[𝓝[>] 0]
              (fun r ↦ (ψ r) ^ (βPlus + 1))) := by
  dsimp only
  intro Q hQ hQ0 hQ0' hQ1 hQ1' hQne
  obtain ⟨U, hU, hIU, hQs⟩ := hQ
  let q : ℝ → ℝ := fun s ↦ Q (D.curve s)
  let J : ℝ → ℝ := fun s ↦ ∑ j : Fin 2,
    (fderiv ℝ D.F (D.curve s) (Pi.single j 1)) ^ 2
  let w : ℝ → ℝ := fun s ↦ D.integratingFactor (τ s)
  let h : ℝ → ℝ := fun s ↦ w s * q s ^ 2 * J s * |deriv τ s|
  have hiU : Ioo (0 : ℝ) 1 ⊆ U := Ioo_subset_Icc_self.trans hIU
  have hiA : Ioo (0 : ℝ) 1 ⊆ D.arcDomain :=
    Ioo_subset_Icc_self.trans D.interval_subset_arcDomain
  have hJs : ContDiffOn ℝ ∞ J D.arcDomain := D.gradientSquare_smooth
  have hJpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < J s := D.gradientSquare_pos
  have hJ0 : ContinuousAt J 0 :=
    (hJs.contDiffAt (D.arcDomain_open.mem_nhds
      (D.interval_subset_arcDomain (by simp)))).continuousAt
  have hJ1 : ContinuousAt J 1 :=
    (hJs.contDiffAt (D.arcDomain_open.mem_nhds
      (D.interval_subset_arcDomain (by simp)))).continuousAt
  have hq0 : HasDerivAt q (deriv q 0) 0 :=
    ((hQs.contDiffAt (hU.mem_nhds (hIU (by simp)))).differentiableAt (by simp)).hasDerivAt
  have hq1 : HasDerivAt q (deriv q 1) 1 :=
    ((hQs.contDiffAt (hU.mem_nhds (hIU (by simp)))).differentiableAt (by simp)).hasDerivAt
  have ht : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt τ (deriv τ s) s := fun s hs ↦
    ((hτ.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  have hws : ContDiffOn ℝ ∞ w (Ioo (0 : ℝ) 1) :=
    (D.integratingFactor_smooth hγsmooth).comp_contDiffOn hτ
  have hhs : ContDiffOn ℝ ∞ h (Ioo (0 : ℝ) 1) := by
    apply ((hws.mul ((hQs.mono hiU).pow 2)).mul (hJs.mono hiA)).mul
      ((hτ.deriv_of_isOpen isOpen_Ioo (by simp)).congr ?_)
    intro s hs
    exact abs_of_pos (hτpos s hs)
  have hhpos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < h s := by
    intro s hs
    exact mul_pos (mul_pos (mul_pos (Real.exp_pos _)
      (sq_pos_of_ne_zero (hQne s hs))) (hJpos s (Ioo_subset_Icc_self hs)))
      (abs_pos.mpr (hτpos s hs).ne')
  obtain ⟨LM, LP, hLM, hLP, hwM, hwP⟩ := hweight
  let CM := LM * deriv q 0 ^ 2 * J 0 * D.lambdaMinus⁻¹
  let CP := LP * (-deriv q 1) ^ 2 * J 1 * D.muPlus⁻¹
  have hCM : 0 < CM := mul_pos (mul_pos (mul_pos hLM (sq_pos_of_ne_zero hQ0'))
    (hJpos 0 (by simp))) (inv_pos.mpr D.lambdaMinus_pos)
  have hCP : 0 < CP := mul_pos (mul_pos (mul_pos hLP
    (sq_pos_of_ne_zero (neg_ne_zero.mpr hQ1'))) (hJpos 1 (by simp)))
    (inv_pos.mpr D.muPlus_pos)
  have hm : Tendsto (fun r ↦ h r / r ^ (D.muMinus / D.lambdaMinus + 1))
      (𝓝[>] 0) (𝓝 CM) :=
    Hilbert16.Analysis.weightedSimpleZero_limit w q J (fun r ↦ |deriv τ r|)
      _ LM _ _ hq0 hQ0 hJ0 hwM hspeedMinus
  have hreflect (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      |deriv (fun s ↦ τ (1 - s)) r| = |deriv τ (1 - r)| := by
    have hh := (ht (1 - r) (by constructor <;> linarith [hr.1, hr.2])).comp r
      ((hasDerivAt_id r).const_sub 1)
    simp only [Function.comp_def, mul_neg, mul_one] at hh
    rw [hh.deriv, abs_neg]
  have hp : Tendsto (fun r ↦ h (1 - r) / r ^ (D.lambdaPlus / D.muPlus + 1))
      (𝓝[>] 0) (𝓝 CP) := by
    have hqrev : HasDerivAt (fun r ↦ q (1 - r)) (-deriv q 1) 0 := by
      simpa only [Function.comp_def, id_eq, neg_smul, one_smul] using
        hq1.scomp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).const_sub 1) (by simp)
    have hJrev : ContinuousAt (fun r ↦ J (1 - r)) 0 := by
      have hJ1' : ContinuousAt J (1 - (0 : ℝ)) := by simpa using hJ1
      exact hJ1'.comp (continuousAt_const.sub continuousAt_id)
    have H := Hilbert16.Analysis.weightedSimpleZero_limit (fun r ↦ w (1 - r))
      (fun r ↦ q (1 - r)) (fun r ↦ J (1 - r))
      (fun r ↦ |deriv (fun s ↦ τ (1 - s)) r|) _ LP _ _
      hqrev (by simpa using hQ1) hJrev hwP hspeedPlus
    simp only [sub_zero] at H
    apply H.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r hr
    dsimp only [h]
    rw [hreflect r hr]
  have hmi : 0 < D.muMinus / D.lambdaMinus + 1 := by
    linarith [div_pos D.muMinus_pos D.lambdaMinus_pos]
  have hpi : 0 < D.lambdaPlus / D.muPlus + 1 := by
    linarith [div_pos D.lambdaPlus_pos D.muPlus_pos]
  have hhi : IntegrableOn h (Ioo (0 : ℝ) 1) :=
    Hilbert16.Analysis.integrableOn_Ioo_of_endpointLimits h hhs.continuousOn
      (Hilbert16.Analysis.tendsto_zero_of_powerQuotient h _ CM hmi hm)
      (Hilbert16.Analysis.tendsto_zero_of_powerQuotient (fun r ↦ h (1 - r)) _ CP hpi hp)
  have hmeasure : D.melnikovMeasure Q = Measure.map D.curve
      ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun s ↦ ENNReal.ofReal (h s))) := by
    unfold melnikovMeasure
    rw [Hilbert16.Analysis.weightedArcSubstitution measurableSet_Ioo τ ht hτinj hτrange
      D.gamma D.curve hγsmooth.continuous.measurable
      ((D.curve_smooth.mono hiA).continuousOn.aemeasurable measurableSet_Ioo) hcurve]
    congr 1
    apply withDensity_congr_ae
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro s hs
    simp only [h, w, q, J, hcurve s hs]
  have hfinite : IsFiniteMeasure (D.melnikovMeasure Q) := by
    have hn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] h :=
      ae_restrict_of_forall_mem measurableSet_Ioo (fun s hs ↦ (hhpos s hs).le)
    have : IsFiniteMeasure ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity
        (fun s ↦ ENNReal.ofReal (h s))) :=
      isFiniteMeasure_withDensity ((hasFiniteIntegral_iff_ofReal hn).mp hhi.2).ne
    rw [hmeasure]
    infer_instance
  refine ⟨hfinite, h, hhs, hhpos, hhi, (fun _ _ ↦ rfl), hmeasure, ?_⟩
  intro ψ hψ hψ0 hψd
  exact ⟨Hilbert16.Analysis.powerDensity_coordinateTheta h ψ _ CM hCM.ne' hm hψ hψ0 hψd,
    Hilbert16.Analysis.powerDensity_coordinateTheta (fun r ↦ h (1 - r)) ψ _ CP hCP.ne'
      hp hψ hψ0 hψd⟩

end Hilbert16.Melnikov.ConnectionData
