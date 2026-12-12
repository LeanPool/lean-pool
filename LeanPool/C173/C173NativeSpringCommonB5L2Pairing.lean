/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringEntireHalfVariancePairing
public import LeanPool.C173.C173NativeSpringActualSexticPairZero
public import LeanPool.C173.C173NativeSpringConditionalAVarianceTransport
public import LeanPool.C173.C173NativeSpringCommonSecondLog
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Common B5 L2 Pairing -/

public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call38 C173.Call40 C173.Call43 C173.Call47
open C173.StaticEq30 (pairSimpleGraph pairStiffness_eq_harmonicGraphMatrix)
open C173.Call45 (stiffnessShiftSize)

private theorem c173_L2_exact_stiffness_cast {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K K' : Site → Site → ℝ} {T : ℝ}
    (e : K = K') (p : GibbsQuarticPath P K 0 0 T) (hi : p.InitialNoiseIndependent)
    (H : ℝ≥0) :
    let q : GibbsQuarticPath P K' 0 0 T :=
      cast (congrArg (fun M ↦ GibbsQuarticPath P M 0 0 T) e) p
    q.InitialNoiseIndependent ∧ q.stateSegment H = p.stateSegment H := by
  subst K'
  exact ⟨hi, rfl⟩

/-- Exact ENTIRE native common-reference normalized B5 second log
coefficient against the original fixed two-bridge witness. Uses the
actual nearby harmonic path, its true conditional law, the integral
of the original quadratic clock, and the original Gibbs curvature.
This is the undifferentiated fixed-k identity needed by F6. -/
theorem native_spring_common_B5_L2_fixed_bridge_pairing
    {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {P : Measure Ω} {P' : Measure Ω'} {P'' : Measure Ω''}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure P'']
    (G : PairGraph) {α κ k T U ρ : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hk : 0 ≤ k) (hT : 0 < T) (hU : 0 < U)
    (hρ : 0 ≤ ρ) (hρsmall : ρ < α / 4)
    (hNear : stiffnessShiftSize (harmonicGraphMatrix (pairSimpleGraph G) α κ)
      (harmonicGraphMatrix (pairSimpleGraph G) α k) ≤ ρ)
    {H : ℝ≥0} (hH : 0 < H)
    (hMoment : 2 * (((ρ + 2 * absEntries (harmonicGraphMatrix (pairSimpleGraph G) α κ) * ρ +
      ρ ^ 2) / (4 * T)) *
      ((H : ℝ) + 2)) < α / (2 * T))
    (path : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph G) α κ) 0 0 T)
    (shifted : GibbsQuarticPath P' (harmonicGraphMatrix (pairSimpleGraph G) α k) 0 0 T)
    (hind : path.InitialNoiseIndependent) (hshifted : shifted.InitialNoiseIndependent)
    (targets : ∀ u : ℝ, 0 ≤ u →
      GibbsQuarticPath P'' (harmonicGraphMatrix (pairSimpleGraph G) α k) (fun _ ↦ u) 0 T)
    (a b c p q r : Horizon (H : ℝ))
    (hab : (a : ℝ) ≤ b) (hbc : (b : ℝ) ≤ c) (hsep : (c : ℝ) ≤ p)
    (hpq : (p : ℝ) ≤ q) (hqr : (q : ℝ) ≤ r) :
    let Γ := pairSimpleGraph G
    let K := harmonicGraphMatrix Γ α κ
    let μ := P.map (path.stateSegment H)
    let Y (w : Ω) := Call34.observe (path.stateSegment H w)
    let Up := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
    let Vp := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
    let W (w : Ω) := (Up w ^ 2-Var[Up;P]) * (Vp w ^ 2-Var[Vp;P])
    let R q := nativeGraphConditionalMixedJet Γ H.coe_nonneg μ K T q (α, k, 0)
    let L (y : Call34.BrightPath H) :=
      (R [(0, 0, 1), (0, 0, 1)] y-(R [(0, 0, 1)] y) ^ 2)/2
    Integrable (fun w => W w * L (Y w)) P ∧
    (∫ w, W w * L (Y w) ∂P) =
      (18/(16 : ℝ) ^ 4) * (∫ z : ℝ × ℝ,
        (brightBridgeCovariance α T a b c z.1) ^ 2 * (brightBridgeCovariance α T p q r z.2) ^ 2*
        C173.SpringProfile.twoTimeKernel α |z.1-z.2| k ∂physicalSpringTimeSquare H) := by
  let Γ := pairSimpleGraph G
  let K := harmonicGraphMatrix Γ α κ
  let K' := harmonicGraphMatrix Γ α k
  let X := path.stateSegment H
  let μ := P.map X
  let μ' := P'.map (shifted.stateSegment H)
  let obs : StatePath Site H → Call34.BrightPath H := Call34.observe
  let ν := μ.map obs
  let Y (w : Ω) := obs (X w)
  let Up := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
  let Vp := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
  let W (w : Ω) := (Up w ^ 2-Var[Up;P]) * (Vp w ^ 2-Var[Vp;P])
  let R q := nativeGraphConditionalMixedJet Γ H.coe_nonneg μ K T q (α, k, 0)
  let L (y : Call34.BrightPath H) :=
    (R [(0, 0, 1), (0, 0, 1)] y-(R [(0, 0, 1)] y) ^ 2)/2
  let A (x : StatePath Site H) := physicalActionA K' T H (extendPath H.coe_nonneg x)
  let B (x : StatePath Site H) := physicalActionB T H (extendPath H.coe_nonneg x)
  let D := P'.map (Call34.darkProject ∘ shifted.stateSegment H)
  let D₀ := Call34.shiftedDarkKernel D (0 : Call34.BrightPath H)
  let tv (y : Call34.BrightPath H) :=
    (1/2 : ℝ) * Var[fun z => A (z + Call34.brightLift y);D₀]
  let bv (y : Call34.BrightPath H) := ∫ x, B x ∂Call34.shiftedDarkKernel D y
  let Z₁ := nativeGraphPartitionRatio Γ T [(0, 0, 1)] (α, k, 0)
  let Z₂ := nativeGraphPartitionRatio Γ T [(0, 0, 1), (0, 0, 1)] (α, k, 0)
  let cZ := (1/2 : ℝ) * (Z₂-Z₁ ^ 2)
  have eK : (pairStiffness G α k : Site → Site → ℝ) = K' :=
    pairStiffness_eq_harmonicGraphMatrix G α k
  let sh : GibbsQuarticPath P' (pairStiffness G α k) 0 0 T :=
    cast (congrArg (fun M : Site → Site → ℝ => GibbsQuarticPath P' M 0 0 T) eK.symm) shifted
  have hsh : sh.InitialNoiseIndependent :=
    (c173_L2_exact_stiffness_cast eK.symm shifted hshifted H).1
  have estate : sh.stateSegment H = shifted.stateSegment H :=
    (c173_L2_exact_stiffness_cast eK.symm shifted hshifted H).2
  have qeq : μ'.map obs = ν := native_harmonic_observation_law_eq Γ Γ rfl hα hk hκ hT
    shifted path hshifted hind hH
  have hCond : condDistrib id obs μ' =ᵐ[μ'.map obs] Call34.shiftedDarkKernel D :=
    harmonic_graph_native_conditional_kernel Γ hα hk hT shifted hshifted hH
  have hVar := (native_spring_actual_A_variance_dark_translation
    G hα hk hT shifted hshifted hH).2
  change ∀ᵐ y ∂μ'.map obs,
    Var[A;condDistrib id obs μ' y] = Var[fun z => A (z + Call34.brightLift y);D] at hVar
  have hDark : D₀ = D :=
    (native_spring_dark_support_and_translation (shifted.stateSegment H)
      (shifted.stateSegment_aemeasurable (NNReal.coe_pos.mpr hH))).1
  have hL := native_spring_common_observed_second_log G hα hκ hk hT hU hρ hρsmall
    hNear hH hMoment path shifted hind hshifted targets
  change ∀ᵐ y ∂ν, L y =
    -(∫ x, B x ∂condDistrib id obs μ' y) + (1/2) * Var[A;condDistrib id obs μ' y]-cZ at hL
  have hRead : ∀ᵐ y ∂ν, L y = -bv y + tv y-cZ := by
    rw [qeq] at hCond hVar
    filter_upwards [hL, hCond, hVar] with y l eq v
    rw [l, v, eq]
    simp only [bv, tv, hDark]
  have hO : Measurable obs :=
    (ContinuousMap.continuous_postcomp unweightedReadout).measurable
  have hX : AEMeasurable X P := path.stateSegment_aemeasurable (NNReal.coe_pos.mpr hH)
  have hReadP : ∀ᵐ w ∂P, L (Y w) = -bv (Y w) + tv (Y w)-cZ :=
    ae_of_ae_map hX (ae_of_ae_map hO.aemeasurable hRead)
  have hK' : (pairStiffness G α k).PosDef := by
    rw [eK]
    exact harmonicGraphMatrix_posDef Γ hα hk
  have hV := native_spring_entire_translated_A_half_variance_pairing G hα hκ hk hT hK'
    path sh hind hsh hH a b c p q r hab hbc hsep hpq hqr
  dsimp only at hV
  rw [estate, eK] at hV
  have hB := native_spring_actual_sextic_weighted_pair_zero G hα hκ hk hT
    path sh hind hsh hH a b c p q r hab hbc hsep hpq hqr
  dsimp only at hB
  rw [estate] at hB
  have h16 : Fintype.card Site = 16 := by norm_num [Site]
  have wK : Integrable W P ∧ (∫ w, W w ∂P) = 0 := by
    simpa only [pow_zero, mul_one] using
      (actual_original_bridge_single_power_zero Γ h16 hα hκ hT path hind hH
        a b c p q r a hab hbc hsep hpq hqr 0)
  have iB : Integrable (fun w => W w * bv (Y w)) P := hB.1
  have iV : Integrable (fun w => W w * tv (Y w)) P := hV.1
  have iZ : Integrable (fun w => cZ * W w) P := wK.1.const_mul _
  have h' : (fun w => W w * L (Y w)) =ᵐ[P]
      (fun w => -(W w * bv (Y w)) + W w * tv (Y w)-cZ * W w) := by
    filter_upwards [hReadP] with w h
    rw [h]
    ring
  change Integrable (fun w => W w * L (Y w)) P ∧ _
  have iNeg : Integrable (fun w => -(W w * bv (Y w))) P := iB.neg
  have iSum : Integrable (fun w => -(W w * bv (Y w)) + W w * tv (Y w)) P := iNeg.add iV
  have iAll : Integrable (fun w => -(W w * bv (Y w)) + W w * tv (Y w)-cZ * W w) P := iSum.sub iZ
  refine ⟨iAll.congr h'.symm, ?_⟩
  rw [integral_congr_ae h', integral_sub iSum iZ, integral_add iNeg iV]
  rw [integral_neg (f := fun w => W w * bv (Y w)), integral_const_mul]
  have eB : (∫ w, W w * bv (Y w) ∂P) = 0 := hB.2
  rw [eB, wK.2, neg_zero, zero_add, mul_zero, sub_zero]
  exact hV.2

end C173.SpringBridge
