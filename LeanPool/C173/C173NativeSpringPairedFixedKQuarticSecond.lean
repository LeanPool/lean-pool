/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringCommonRootL2FirstScore
public import LeanPool.C173.C173NativeSpringCommonB5L2Pairing
public import LeanPool.C173.C173NativeSpringPairedE1Square
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # C173 Native Spring Paired Fixed KQuartic Second -/

public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call38 C173.Call47
open C173.StaticEq30 (pairSimpleGraph)
open C173.Call45 (stiffnessShiftSize)

/-- Original measured common-reference B6 quartic second word, at a nearby
physical spring, splits into the actual fixed-bridge bulk pairing and the
three fixed original regular-score moments. Absolute integrability is also
retained. The moving-dark posterior and fixed bright sample law are kept. -/
theorem native_spring_actual_paired_fixed_k_quartic_second_word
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
    let F := nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T [(0, 0, 1), (0, 0, 1)]
      (α, k, 0)
    let ε := 3 * (nativeProfileDarkVariance α k T-nativeProfileDarkVariance α κ T)
    let S (w : Ω) := nativeProfileE1Score α κ T (Y w)
    let A (w : Ω) := nativeProfileTrapScoreOnPath α T (Y w)
    Integrable (fun w => W w * F (Y w)) P ∧
    (∫ w, W w * F (Y w) ∂P) =
      (18/(16 : ℝ) ^ 4) * (∫ z : ℝ × ℝ,
        (brightBridgeCovariance α T a b c z.1) ^ 2 * (brightBridgeCovariance α T p q r z.2) ^ 2*
        C173.SpringProfile.twoTimeKernel α |z.1-z.2| k ∂physicalSpringTimeSquare H) +
      ((∫ w, W w * (S w * S w) ∂P) + 2 * ε * (∫ w, W w * (S w * A w) ∂P) +
        ε ^ 2 * (∫ w, W w * (A w * A w) ∂P))/4 := by
  let Γ := pairSimpleGraph G
  let K := harmonicGraphMatrix Γ α κ
  let X := path.stateSegment H
  let μ := P.map X
  let obs : StatePath Site H → Call34.BrightPath H := Call34.observe
  let Y (w : Ω) := obs (X w)
  let Up := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
  let Vp := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
  let W (w : Ω) := (Up w ^ 2-Var[Up;P]) * (Vp w ^ 2-Var[Vp;P])
  let F word := nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T word (α, k, 0)
  let R word := nativeGraphConditionalMixedJet Γ H.coe_nonneg μ K T word (α, k, 0)
  let du : NativeGraphParams := (0, 0, 1)
  let L (y : Call34.BrightPath H) := (R [du, du] y-(R [du] y) ^ 2)/2
  let B (y : Call34.BrightPath H) := (1/2 : ℝ) * nativeProfileE1Score α k T y
  have hE := native_spring_common_root_L2_and_first_score G hα hκ hk hT hU hρ hρsmall
    hNear hH hMoment path shifted hind hshifted targets
  have aeY : ∀ᵐ y ∂μ.map obs, F [du, du] y = L y + (B y) ^ 2 := by
    filter_upwards [hE] with y hy
    have e1 : F [du] y = B y := hy.2.1
    have e2 : L y = F [du, du] y-(F [du] y) ^ 2 := hy.2.2
    rw [e1] at e2
    linarith only [e2]
  have hO : Measurable obs := (ContinuousMap.continuous_postcomp unweightedReadout).measurable
  have hX : AEMeasurable X P := path.stateSegment_aemeasurable (NNReal.coe_pos.mpr hH)
  have aeP : ∀ᵐ w ∂P, F [du, du] (Y w) = L (Y w) + (B (Y w)) ^ 2 :=
    ae_of_ae_map hX (ae_of_ae_map hO.aemeasurable aeY)
  have pair := native_spring_common_B5_L2_fixed_bridge_pairing G hα hκ hk hT hU hρ hρsmall
    hNear hH hMoment path shifted hind hshifted targets a b c p q r hab hbc hsep hpq hqr
  have h16 : Fintype.card Site = 16 := by norm_num [Site]
  have sq := native_spring_actual_paired_E1_square (k := k) Γ h16 hα hκ hT path hind hH a b c p q r
  let J (w : Ω) := W w * L (Y w)
  let M (w : Ω) := W w * (B (Y w)) ^ 2
  have iJ : Integrable J P := pair.1
  have iM : Integrable M P := sq.1
  have aeInt : (fun w => W w * F [du, du] (Y w)) =ᵐ[P] fun w => J w + M w := by
    filter_upwards [aeP] with w h
    rw [h]
    dsimp only [J, M]
    exact mul_add _ _ _
  have out : Integrable (fun w => W w * F [du, du] (Y w)) P ∧
      (∫ w, W w * F [du, du] (Y w) ∂P) = (∫ w, J w ∂P) + (∫ w, M w ∂P) := by
    refine ⟨(iJ.fun_add iM).congr aeInt.symm, ?_⟩
    rw [integral_congr_ae aeInt, integral_add iJ iM]
  refine ⟨out.1, out.2.trans ?_⟩
  exact congrArg₂ (·+·) pair.2 sq.2

end C173.SpringBridge
