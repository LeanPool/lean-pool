/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringActualMixedMoments
public import LeanPool.C173.C173NativeSpringActualCrossQuarticPairZero
public import LeanPool.C173.C173NativeSpringActualTrapQuarticCovariancePair
public import LeanPool.C173.C173NativeSpringCommonSecondLog
public import LeanPool.C173.C173NativeSpringReadoutScoreProducts
public import LeanPool.C173.C173NativeProfileE2ExactWord
import LeanPool.C173.C173NativeSpringActualMixedRootDecomposition
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Actual Paired Mixed Root -/

public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators ProbabilityTheory
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call38 C173.Call40 C173.Call47
open C173.StaticEq30 (pairSimpleGraph pairStiffness_eq_harmonicGraphMatrix)

private theorem mixed_cast_path {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K K' : Site → Site → ℝ} {T : ℝ}
    (e : K = K') (p : GibbsQuarticPath P K 0 0 T) (hi : p.InitialNoiseIndependent)
    (H : ℝ≥0) :
    let q : GibbsQuarticPath P K' 0 0 T :=
      cast (congrArg (fun M ↦ GibbsQuarticPath P M 0 0 T) e) p
    q.InitialNoiseIndependent ∧ q.stateSegment H = p.stateSegment H := by
  subst K'
  exact ⟨hi, rfl⟩

/-- Actual mixed common-reference B6 root word, integrated against the same
physical witness. The normalized mixed log disappears by the true complete
clock/covariance proof, but its original mixed first-score product survives
with coefficient 1/4. No exchange of ordered native word is invoked. -/
theorem native_spring_actual_paired_trap_quartic_root_word
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph G) α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (a b c p q r : Horizon (H : ℝ))
    (hab : (a : ℝ) ≤ b) (hbc : (b : ℝ) ≤ c) (hsep : (c : ℝ) ≤ p)
    (hpq : (p : ℝ) ≤ q) (hqr : (q : ℝ) ≤ r) :
    let Γ := pairSimpleGraph G
    let K := harmonicGraphMatrix Γ α κ
    let μ := P.map (path.stateSegment H)
    let Y (w : Ω) := Call34.observe (path.stateSegment H w)
    let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
    let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
    let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
    let F word := nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T word (α, κ, 0)
    Integrable (fun w => W w * F [(1, 0, 0), (0, 0, 1)] (Y w)) P ∧
    (∫ w, W w * F [(1, 0, 0), (0, 0, 1)] (Y w) ∂P) =
      (∫ w, W w * (nativeProfileE1Score α κ T (Y w) * nativeProfileTrapScoreOnPath α T (Y
        w)) ∂P)/4 := by
  let Γ := pairSimpleGraph G
  let K := harmonicGraphMatrix Γ α κ
  let X := path.stateSegment H
  let μ := P.map X
  let obs : StatePath Site H → Call34.BrightPath H := Call34.observe
  let ν := μ.map obs
  let Y (w : Ω) := obs (X w)
  let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
  let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
  let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
  let θ : NativeGraphParams := (α, κ, 0)
  let da : NativeGraphParams := (1, 0, 0)
  let du : NativeGraphParams := (0, 0, 1)
  let F word := nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T word θ
  let S (d : NativeGraphParams) (x : StatePath Site H) :=
    nativeGraphActionSlope Γ H.coe_nonneg x K T θ d
  let Z word := nativeGraphPartitionRatio Γ T word θ
  let ζ := Z [da, du]-Z [da] * Z [du]
  let C (x : StatePath Site H) := nativeGraphActionCross Γ H.coe_nonneg x T du da
  let D := P.map (Call34.darkProject ∘ X)
  let D₀ := Call34.shiftedDarkKernel D (0 : Call34.BrightPath H)
  let CY (y : Call34.BrightPath H) := ∫ x, C x ∂Call34.shiftedDarkKernel D y
  let CV (y : Call34.BrightPath H) :=
    cov[fun x => S da (x + Call34.brightLift y), fun x => S du (x + Call34.brightLift y);D₀]
  have eK : (pairStiffness G α κ : Site → Site → ℝ) = K :=
    pairStiffness_eq_harmonicGraphMatrix G α κ
  let sh : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T :=
    cast (congrArg (fun M : Site → Site → ℝ => GibbsQuarticPath P M 0 0 T) eK.symm) path
  have hsh : sh.InitialNoiseIndependent := (mixed_cast_path eK.symm path hind H).1
  have es : sh.stateSegment H = X := (mixed_cast_path eK.symm path hind H).2
  have hK : (pairStiffness G α κ).PosDef := by
    rw [eK]
    exact harmonicGraphMatrix_posDef Γ hα hκ
  let _ : CompleteSpace (StatePath Site H) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (Horizon (H : ℝ)) (Site→ℝ)).completeSpace
  let _ : PolishSpace (StatePath Site H) := inferInstance
  have hObs : Measurable obs := (ContinuousMap.continuous_postcomp unweightedReadout).measurable
  have hX : AEMeasurable X P := path.stateSegment_aemeasurable (NNReal.coe_pos.mpr hH)
  let SA (y : Call34.BrightPath H) := nativeProfileTrapScoreOnPath α T y
  let SG (y : Call34.BrightPath H) := nativeProfileE1Score α κ T y
  have observed : ∀ᵐ y ∂ν, F [da, du] y =
      (SG y * SA y) / 4 + (CY y + CV y - ζ) / 2 := by
    have decomposition := native_spring_actual_mixed_root_decomposition (P := P) G hα hκ hT
      path hind hH
    exact decomposition
  have sampled : ∀ᵐ w ∂P, F [da, du] (Y w) =
      (SG (Y w) * SA (Y w))/4 + (CY (Y w) + CV (Y w)-ζ)/2 :=
    ae_of_ae_map hX (ae_of_ae_map hObs.aemeasurable observed)
  have hYCross := native_spring_actual_cross_quartic_posterior_pair_zero G hα hκ hκ hT
    path sh hind hsh hH a b c p q r hab hbc hsep hpq hqr
  dsimp only at hYCross
  rw [es] at hYCross
  have hYCov := native_spring_actual_trap_quartic_covariance_pair_zero G hα hκ hκ hT hK
    path sh hind hsh hH a b c p q r hab hbc hsep hpq hqr
  dsimp only at hYCov
  rw [es] at hYCov
  have h16 : Fintype.card Site = 16 := by norm_num [Site]
  have hW : Integrable W P ∧ (∫ w, W w ∂P) = 0 := by
    simpa only [pow_zero, mul_one] using
      (actual_original_bridge_single_power_zero Γ h16 hα hκ hT path hind hH
        a b c p q r a hab hbc hsep hpq hqr 0)
  let M (w : Ω) := W w * (SG (Y w) * SA (Y w))
  let A (w : Ω) := W w * CY (Y w)
  let B (w : Ω) := W w * CV (Y w)
  let C₀ (w : Ω) := ζ * W w
  have iM : Integrable M P := by
    have e := native_spring_actual_readout_score_product_weighted_integrable Γ h16 hα hκ hT
      path hind
      hH a b c p q r (nativeSpringReadoutQuarticCoeffs α κ T H)
      (nativeSpringReadoutTrapCoeffs α T H)
    refine e.congr (Eventually.of_forall fun w => ?_)
    change _ = W w * (nativeProfileE1Score α κ T (Y w) * nativeProfileTrapScoreOnPath α T (Y w))
    rw [(native_spring_readout_feature_regular_scores α κ T (Y w)).1,
      (native_spring_readout_feature_regular_scores α κ T (Y w)).2]
  have iA : Integrable A P := hYCross.1
  have iB : Integrable B P := hYCov.1
  have eA : (∫ w, A w ∂P) = 0 := hYCross.2
  have eB : (∫ w, B w ∂P) = 0 := hYCov.2
  have iC : Integrable C₀ P := hW.1.const_mul ζ
  have eC : (∫ w, C₀ w ∂P) = 0 := by dsimp only [C₀]; rw [integral_const_mul, hW.2, mul_zero]
  have iAB : Integrable (fun w => A w + B w) P := iA.fun_add iB
  have iABC : Integrable (fun w => A w + B w-C₀ w) P := iAB.sub iC
  have i₁ : Integrable (fun w => M w/4) P := iM.div_const 4
  have i₂ : Integrable (fun w => (A w + B w-C₀ w)/2) P := iABC.div_const 2
  have pe : (fun w => W w * F [da, du] (Y w)) =ᵐ[P]
      fun w => M w/4 + (A w + B w-C₀ w)/2 := by
    filter_upwards [sampled] with w hw
    rw [hw]
    dsimp only [M, A, B, C₀]
    ring
  change Integrable (fun w => W w * F [da, du] (Y w)) P ∧
    (∫ w, W w * F [da, du] (Y w) ∂P) = (∫ w, M w ∂P)/4
  refine ⟨(i₁.fun_add i₂).congr pe.symm, ?_⟩
  rw [integral_congr_ae pe, integral_add i₁ i₂, integral_div, integral_div,
    integral_sub iAB iC, integral_add iA iB, eA, eB, eC]
  ring

end C173.SpringBridge
