/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileFourShortActionZero
public import LeanPool.C173.C173NativeProfileFourClockPolynomialProduct
public import LeanPool.C173.C173NativeSpringCommonSecondLog
public import LeanPool.C173.C173NativeSpringActualMixedMoments
public import LeanPool.C173.C173NativeSpringRawWord
import LeanPool.C173.C173StaticEq30ScalarKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The common observed second quartic root word is exactly four-probe null -/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators ProbabilityTheory
namespace C173.Call47

open Pathwise RootDensity Hierarchy C173.SpringBridge
open Call38 (PairGraph Site pairStiffness)
open StaticEq30 (pairSimpleGraph pairStiffness_eq_harmonicGraphMatrix)
open Call45 (stiffnessShiftSize)

private def physicalSecondClockCast {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {K K' : Site → Site → ℝ} {T : ℝ} (h : K = K') (R : GibbsQuarticPath P K 0 0 T) :
    GibbsQuarticPath P K' 0 0 T := h ▸ R

private theorem physicalSecondClockCast_spec {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {K K' : Site → Site → ℝ} {T : ℝ} {H : ℝ≥0} (h : K = K') (R : GibbsQuarticPath P K 0 0 T)
    (hR : R.InitialNoiseIndependent) :
    (physicalSecondClockCast h R).InitialNoiseIndependent ∧
      (physicalSecondClockCast h R).stateSegment H = R.stateSegment H := by
  subst K'
  exact ⟨hR, rfl⟩

/-- On the original common harmonic readout, W is orthogonal to the
actual second quartic root word at every admitted nearby spring.
Derivative in k of this identically zero scalar will kill the
F[k,u,u] contribution to the original singular K direction. -/
theorem nativeProfile_four_probe_common_quartic_second_zero
    {Ω Ω' Ω'' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {P : Measure Ω} {P' : Measure Ω'} {P'' : Measure Ω''}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure P'']
    (g : PairGraph) {α κ k T U ρ : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hk : 0 ≤ k) (hT : 0 < T) (hU : 0 < U)
    (hρ : 0 ≤ ρ) (hρsmall : ρ < α / 4)
    (hNear : stiffnessShiftSize (harmonicGraphMatrix (pairSimpleGraph g) α κ)
      (harmonicGraphMatrix (pairSimpleGraph g) α k) ≤ ρ)
    {H : ℝ≥0} (hH : 0 < H)
    (hMoment : 2 * (((ρ + 2 * absEntries (harmonicGraphMatrix (pairSimpleGraph g) α κ) * ρ +
      ρ ^ 2) / (4 * T)) *
      ((H : ℝ) + 2)) < α / (2 * T))
    (path : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph g) α κ) 0 0 T)
    (shifted : GibbsQuarticPath P' (harmonicGraphMatrix (pairSimpleGraph g) α k) 0 0 T)
    (hind : path.InitialNoiseIndependent) (hshifted : shifted.InitialNoiseIndependent)
    (targets : ∀ u : ℝ, 0 ≤ u →
      GibbsQuarticPath P'' (harmonicGraphMatrix (pairSimpleGraph g) α k) (fun _ ↦ u) 0 T)
    (a b c : Fin 4 → Horizon (H : ℝ))
    (hab : ∀ i, (a i : ℝ) ≤ b i) (hbc : ∀ i, (b i : ℝ) ≤ c i)
    (hsep : ∀ i j, i < j → (c i : ℝ) ≤ a j) :
    let Γ := pairSimpleGraph g
    let K := harmonicGraphMatrix Γ α κ
    let μ := P.map (path.stateSegment H)
    let ν := homogeneousObservedLaw (H := H) path
    let W := nativeProfileFourBridgeProbe α a b c
    NativeProbeZero ν W (nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T
      [(0, 0, 1), (0, 0, 1)] (α, k, 0)) := by
  let Γ := pairSimpleGraph g
  let K := harmonicGraphMatrix Γ α κ
  let K' := harmonicGraphMatrix Γ α k
  let μ := P.map (path.stateSegment H)
  let μ' := P'.map (shifted.stateSegment H)
  let obs : StatePath Site H → Call34.BrightPath H := Call34.observe
  let ν := homogeneousObservedLaw (H := H) path
  let W := nativeProfileFourBridgeProbe α a b c
  let A (x : StatePath Site H) := physicalActionA K' T H (extendPath H.coe_nonneg x)
  let B (x : StatePath Site H) := physicalActionB T H (extendPath H.coe_nonneg x)
  let η (y : Call34.BrightPath H) := Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘
    shifted.stateSegment H)) y
  let d : NativeGraphParams := (0, 0, 1)
  let R w := nativeGraphConditionalMixedJet Γ H.coe_nonneg μ' K' T w (α, k, 0)
  let F w := nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ' K' T w (α, k, 0)
  let Z₁ := nativeGraphPartitionRatio Γ T [d] (α, k, 0)
  let Z₂ := nativeGraphPartitionRatio Γ T [d, d] (α, k, 0)
  let v := nativeProfileDarkVariance α k T
  let Z := 3 * 16 * (v + T/(16 * α)) ^ 2/(4 * T)
  let SG := nativeProfileE1Score (H := H) α k T
  let : IsFiniteMeasure μ' := Measure.isFiniteMeasure_map P' _
  have hOwn : μ'.map obs = ν := native_harmonic_observation_law_eq Γ Γ rfl hα hk hκ hT
    shifted path hshifted hind hH
  have hK' : (pairStiffness g α k).PosDef := by
    rw [pairStiffness_eq_harmonicGraphMatrix]
    exact harmonicGraphMatrix_posDef Γ hα hk
  have hCast : (K' : Site → Site → ℝ) = pairStiffness g α k :=
    (pairStiffness_eq_harmonicGraphMatrix g α k).symm
  let sh := physicalSecondClockCast hCast shifted
  obtain ⟨hiS, hSt⟩ := physicalSecondClockCast_spec (H := H) hCast shifted hshifted
  have hMean (y : Call34.BrightPath H) : (∫ x, A x ∂η y) = Z-SG y := by
    have hh := nativeProfile_E1_action_integral g hα hk hT sh hiS hH y
    dsimp only at hh
    change sh.stateSegment H = shifted.stateSegment H at hSt
    rw [hSt] at hh
    have hw : (15/16) * T = T * (1-1/(16 : ℝ)) := by ring
    rw [hw, nativeProfile_E1_from_insertions hα.ne' hT.ne' (by norm_num)] at hh
    rw [integral_neg] at hh
    change -(∫ x, physicalActionA (pairStiffness g α k) T H (extendPath H.coe_nonneg x) ∂η
      y) = SG y - Z at hh
    rw [← hCast] at hh
    linarith only [hh]
  have hB := nativeProfile_four_probe_short_actual_action_zero Γ (by decide) hα hκ hk hT path hind
    g hK' sh hiS hH a b c hab hbc hsep 0 1 (by decide)
  have hA2 := nativeProfile_four_probe_short_actual_action_zero Γ (by decide) hα hκ hk hT path hind
    g hK' sh hiS hH a b c hab hbc hsep 2 0 (by decide)
  rw [hSt] at hB hA2
  have hhB : NativeProbeZero ν W (fun y ↦ ∫ x, B x ∂η y) := by
    simpa only [pow_zero, pow_one, one_mul] using hB
  have hhA2 : NativeProbeZero ν W (fun y ↦ ∫ x, (A x) ^ 2 ∂η y) := by
    simpa only [pow_zero, mul_one, ← hCast] using hA2
  have hSgPoly := nativeProfile_quartic_score_clock_polynomial (H := H) α k T
  have hMaPoly : NativeProfileClockPolynomial (fun y ↦ Z-SG y) := by
    have h := hSgPoly.affine Z (-1)
    simpa only [neg_one_mul, sub_eq_add_neg] using h
  have hMa2 := nativeProfile_four_probe_clock_polynomial_product_zero Γ (by decide) hα hκ hT
    path hind
    hH a b c hab hbc hsep hMaPoly hMaPoly
  have hSg2 := nativeProfile_four_probe_clock_polynomial_product_zero Γ (by decide) hα hκ hT
    path hind
    hH a b c hab hbc hsep hSgPoly hSgPoly
  let : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  obtain ⟨hW, hW0⟩ := nativeProfile_four_bridge_observed_memLp_centered Γ (by decide) hα hκ
    hT path hind
    hH a b c hab hbc hsep
  have hI : Integrable W ν := hW.integrable (by norm_num)
  have hConstant := NativeProbeZero.const hI hW0 (-(1/2) * (Z₂-Z₁ ^ 2))
  have hSum := ((((hhB.const_mul (-1)).add (hhA2.const_mul (1/2))).add (hMa2.const_mul
    (-(1/2)))).add
    hConstant).add (hSg2.const_mul (1/4))
  have hTransport := native_spring_quartic_two_word_reference_ae g hα hκ hk hT hU hρ hρsmall
    hNear hH hMoment
    path shifted hind hshifted targets [d, d] (by simp [d])
  change _ =ᵐ[ν] F [d, d] at hTransport
  apply hSum.ae_congr
  have hLog := native_spring_actual_observed_second_log g hα hk hT shifted hshifted hH
  have hMomentA := native_spring_actual_mixed_action_conditional_moments g hα hk hT shifted
    hshifted hH d d
  have hCond := harmonic_graph_native_conditional_kernel Γ hα hk hT shifted hshifted hH
  have hFirst := nativeProfile_E1_quartic_root_word g hα hk hT hH shifted hshifted
  change (∀ᵐ y ∂μ'.map obs, _) at hLog hMomentA
  change (condDistrib id obs μ' =ᵐ[μ'.map obs] η) at hCond
  change (F [d] =ᵐ[μ'.map obs] fun y ↦ (1/2) * SG y) at hFirst
  rw [hOwn] at hLog hMomentA hCond hFirst
  filter_upwards [hTransport, hLog, hMomentA, hCond, hFirst] with y htr hl hm hc h1
  have hr₀ : F [] y = 1 := by
    calc
      F [] y = √(R [] y) :=
        nativeGraphConditionalMixedRootJet_nil Γ H.coe_nonneg μ' K' T (α, k, 0) y
      _ = 1 := by
        have h0 : R [] y = 1 := native_spring_original_base_density Γ H.coe_nonneg μ' hα hk hT y
        rw [h0, Real.sqrt_one]
  have hr := native_spring_log_second_root_readback Γ H.coe_nonneg μ' K' T (α, k, 0) d y hr₀
  change (R [d, d] y-(R [d] y) ^ 2)/2 = F [d, d] y-(F [d] y) ^ 2 at hr
  change (R [d, d] y-(R [d] y) ^ 2)/2 =
    -(∫ x, B x ∂condDistrib id obs μ' y) +
      (1/2) * Var[A;condDistrib id obs μ' y]-(1/2) * (Z₂-Z₁ ^ 2) at hl
  have hmem : MemLp A 2 (condDistrib id obs μ' y) := by
    have hm₁ := hm.1
    change MemLp (fun x ↦ nativeGraphActionSlope Γ H.coe_nonneg x K' T (α, k, 0) d)
      2 (condDistrib id obs μ' y) at hm₁
    simp_rw [show ∀ x, nativeGraphActionSlope Γ H.coe_nonneg x K' T (α, k, 0) d = -A x
      from fun x ↦ nativeProfile_quartic_slope_eq_neg_action g α k hT x] at hm₁
    exact memLp_neg_iff.mp hm₁
  rw [variance_eq_sub hmem, hc, hMean y, hr, h1] at hl
  change _ = F [d, d] y at htr
  rw [htr]
  change -1 * (∫ x, B x ∂η y) + (1/2) * (∫ x, (A ^ 2) x ∂η y)+
    (-(1/2)) * ((Z-SG y) * (Z-SG y)) + (-(1/2)) * (Z₂-Z₁ ^ 2) + (1/4) * (SG y * SG y) = F [d, d] y
  nlinarith only [hl]

end C173.Call47
