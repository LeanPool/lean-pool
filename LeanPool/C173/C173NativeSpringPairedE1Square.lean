/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringReadoutScoreProducts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Paired E1 Square -/

public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ProbabilityTheory
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call47

/-- Exact squared paired root first score of the original E1 at a moved spring.
All three fixed physical score moments are integrated against the same witness
and underlying harmonic reference; the native E1 shear is pointwise. -/
theorem native_spring_actual_paired_E1_square
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ k T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (a b c p q r : Horizon (H : ℝ)) :
    let Y (w : Ω) := Call34.observe (path.stateSegment H w)
    let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
    let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
    let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
    let S (w : Ω) := nativeProfileE1Score α κ T (Y w)
    let A (w : Ω) := nativeProfileTrapScoreOnPath α T (Y w)
    let B (w : Ω) := (1/2 : ℝ) * nativeProfileE1Score α k T (Y w)
    let ε := 3 * (nativeProfileDarkVariance α k T-nativeProfileDarkVariance α κ T)
    Integrable (fun w => W w * B w ^ 2) P ∧
    (∫ w, W w * B w ^ 2 ∂P) =
      ((∫ w, W w * (S w * S w) ∂P) + 2 * ε * (∫ w, W w * (S w * A w) ∂P) +
        ε ^ 2 * (∫ w, W w * (A w * A w) ∂P))/4 := by
  let Y (w : Ω) := Call34.observe (path.stateSegment H w)
  let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
  let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
  let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
  let S (w : Ω) := nativeProfileE1Score α κ T (Y w)
  let A (w : Ω) := nativeProfileTrapScoreOnPath α T (Y w)
  let B (w : Ω) := (1/2 : ℝ) * nativeProfileE1Score α k T (Y w)
  let ε := 3 * (nativeProfileDarkVariance α k T-nativeProfileDarkVariance α κ T)
  let f := nativeSpringReadoutQuarticCoeffs α κ T H
  let g := nativeSpringReadoutTrapCoeffs α T H
  have readS (w : Ω) : S w = (∑ i : Fin 7, f i * nativeSpringReadoutFeature (Y w) i) :=
    (native_spring_readout_feature_regular_scores α κ T (Y w)).2
  have readA (w : Ω) : A w = (∑ i : Fin 7, g i * nativeSpringReadoutFeature (Y w) i) :=
    (native_spring_readout_feature_regular_scores α κ T (Y w)).1
  have weighted (j l : Fin 7 → ℝ) :
      Integrable (fun w => W w * ((∑ i : Fin 7, j i * nativeSpringReadoutFeature (Y w) i)*
        (∑ i : Fin 7, l i * nativeSpringReadoutFeature (Y w) i))) P :=
    native_spring_actual_readout_score_product_weighted_integrable
      G h16 hα hκ hT path hind hH a b c p q r j l
  have iSS : Integrable (fun w => W w * (S w * S w)) P :=
    (weighted f f).congr (Eventually.of_forall fun w => by dsimp only; rw [readS])
  have iSA : Integrable (fun w => W w * (S w * A w)) P :=
    (weighted f g).congr (Eventually.of_forall fun w => by dsimp only; rw [readS, readA])
  have iAA : Integrable (fun w => W w * (A w * A w)) P :=
    (weighted g g).congr (Eventually.of_forall fun w => by dsimp only; rw [readA])
  let L (w : Ω) := W w * (S w * S w)
  let M (w : Ω) := (2 * ε) * (W w * (S w * A w))
  let N (w : Ω) := ε ^ 2 * (W w * (A w * A w))
  have iL : Integrable L P := iSS
  have iM : Integrable M P := iSA.const_mul (2 * ε)
  have iN : Integrable N P := iAA.const_mul (ε ^ 2)
  have point (w : Ω) : W w * B w ^ 2 = (L w + M w + N w)/4 := by
    have readB : B w = (1/2 : ℝ) * (S w + ε * A w) := by
      have e := nativeProfile_E1_score_shear (k := k) (κ := κ) hα.ne' hT.ne' (Y w)
      dsimp only [B, S, A, ε]
      linarith
    rw [readB]
    dsimp only [L, M, N]
    ring
  have iTotal : Integrable (fun w => (L w + M w + N w)/4) P :=
    ((iL.fun_add iM).fun_add iN).div_const 4
  have hIntegral :
      (∫ w, W w * B w ^ 2 ∂P) = ∫ w, (L w + M w + N w)/4 ∂P :=
    integral_congr_ae (Eventually.of_forall point)
  change Integrable (fun w => W w * B w ^ 2) P ∧
    (∫ w, W w * B w ^ 2 ∂P) =
      ((∫ w, W w * (S w * S w) ∂P) + 2 * ε * (∫ w, W w * (S w * A w) ∂P) +
        ε ^ 2 * (∫ w, W w * (A w * A w) ∂P))/4
  refine ⟨iTotal.congr (Eventually.of_forall fun w => (point w).symm), ?_⟩
  rw [hIntegral, integral_div, integral_add (iL.fun_add iM) iN, integral_add iL iM]
  dsimp only [L, M, N]
  rw [integral_const_mul, integral_const_mul]

end C173.SpringBridge
