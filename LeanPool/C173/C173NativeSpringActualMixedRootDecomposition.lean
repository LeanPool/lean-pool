/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringActualMixedMoments
public import LeanPool.C173.C173NativeProfileE1ExactWord
public import LeanPool.C173.C173NativeProfileE2ExactWord
import LeanPool.C173.C173NativeSpringDarkSupport
import LeanPool.C173.C173NativeSpringRawWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Mixed-root decomposition on the original harmonic observed law -/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity C173.Call38 C173.Call47
open C173.StaticEq30 (pairSimpleGraph)

/-- The mixed trap and quartic root coefficient has the same observed score,
cross-action, covariance and partition terms for any probe. -/
theorem native_spring_actual_mixed_root_decomposition
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph G) α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H) :
    let Γ := pairSimpleGraph G
    let K := harmonicGraphMatrix Γ α κ
    let X := path.stateSegment H
    let μ := P.map X
    let ν := μ.map Call34.observe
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
    let SA (y : Call34.BrightPath H) := nativeProfileTrapScoreOnPath α T y
    let SG (y : Call34.BrightPath H) := nativeProfileE1Score α κ T y
    ∀ᵐ y ∂ν, F [da, du] y =
      (SG y * SA y) / 4 + (CY y + CV y - ζ) / 2 := by
  let Γ := pairSimpleGraph G
  let K := harmonicGraphMatrix Γ α κ
  let X := path.stateSegment H
  let μ := P.map X
  let obs : StatePath Site H → Call34.BrightPath H := Call34.observe
  let ν := μ.map obs
  let θ : NativeGraphParams := (α, κ, 0)
  let da : NativeGraphParams := (1, 0, 0)
  let du : NativeGraphParams := (0, 0, 1)
  let R word := nativeGraphConditionalMixedJet Γ H.coe_nonneg μ K T word θ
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
  let SA (y : Call34.BrightPath H) := nativeProfileTrapScoreOnPath α T y
  let SG (y : Call34.BrightPath H) := nativeProfileE1Score α κ T y
  let _ : CompleteSpace (StatePath Site H) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (Horizon (H : ℝ)) (Site→ℝ)).completeSpace
  let _ : PolishSpace (StatePath Site H) := inferInstance
  have hX : AEMeasurable X P := path.stateSegment_aemeasurable (NNReal.coe_pos.mpr hH)
  have hCond : condDistrib id obs μ =ᵐ[ν] Call34.shiftedDarkKernel D :=
    harmonic_graph_native_conditional_kernel Γ hα hκ hT path hind hH
  have hD : D₀ = D := (native_spring_dark_support_and_translation X hX).1
  have hE1 : F [du] =ᵐ[ν] fun y => (1/2 : ℝ) * nativeProfileE1Score α κ T y :=
    nativeProfile_E1_quartic_root_word G hα hκ hT hH path hind
  have hE2 : F [da] =ᵐ[ν] fun y => (1/2 : ℝ) * nativeProfileTrapScoreOnPath α T y :=
    nativeProfile_E2_trap_root_word G hα hκ hT hH path hind
  have root (y : Call34.BrightPath H) :
      (R [da, du] y-R [da] y * R [du] y)/2 = F [da, du] y-F [da] y * F [du] y := by
    have hr : R [] y = 1 := native_spring_original_base_density Γ H.coe_nonneg μ hα hκ hT y
    have hf (word : List NativeGraphParams) : F word y =
        (NativeMixedScorePoly.observedScore word).eval (fun _ => 0) (fun _ _ => 0) (fun j =>
          R j y) := by
      unfold F nativeGraphConditionalMixedRootJet
      change √(R [] y) * (NativeMixedScorePoly.observedScore word).eval _ _ (fun j => R j
        y/R [] y) = _
      simp only [hr, Real.sqrt_one, div_one, one_mul]
    simp only [hf, NativeMixedScorePoly.observedScore, NativeMixedScorePoly.diff,
      NativeMixedScorePoly.eval]
    ring
  have actualMoments := native_spring_actual_mixed_action_conditional_moments G hα hκ hT
    path hind hH da du
  change ∀ᵐ y ∂ν, F [da, du] y =
      (SG y * SA y) / 4 + (CY y + CV y - ζ) / 2
  filter_upwards [actualMoments, hCond, hE1, hE2] with y hm hd hu ha
  have mixed := native_spring_actual_mixed_log_at_harmonic_reference G hα hκ hT μ y da du hm
  change R [da, du] y-R [da] y * R [du] y =
    (∫ x, C x ∂condDistrib id obs μ y) + cov[S da, S du;condDistrib id obs μ y]-ζ at mixed
  have iA : MemLp (S da) 2 (condDistrib id obs μ y) := hm.1
  have iU : MemLp (S du) 2 (condDistrib id obs μ y) := hm.2.1
  have dm : condDistrib id obs μ y =
      D.map (fun x : StatePath Site H => x + Call34.brightLift y) := by
    rw [hd, Call34.shiftedDarkKernel_apply]
  rw [dm] at iA iU
  have eqCV : cov[S da, S du;condDistrib id obs μ y] = CV y := by
    rw [dm]
    have cl : Continuous (fun x : StatePath Site H => x + Call34.brightLift y) :=
      continuous_id.add continuous_const
    rw [covariance_map_fun iA.aestronglyMeasurable iU.aestronglyMeasurable
      cl.measurable.aemeasurable]
    dsimp only [CV]
    rw [hD]
  have eqCY : (∫ x, C x ∂condDistrib id obs μ y) = CY y := by rw [hd]
  rw [eqCV, eqCY] at mixed
  have re := root y
  change F [du] y = (1/2 : ℝ) * SG y at hu
  change F [da] y = (1/2 : ℝ) * SA y at ha
  rw [hu, ha] at re
  nlinarith only [mixed, re]

end C173.SpringBridge
