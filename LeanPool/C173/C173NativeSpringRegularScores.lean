/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringRegularClock
import all LeanPool.C173.C173NativeProfileE1MomentAlgebra
import all LeanPool.C173.C173NativeProfileE1ExactWord
import all LeanPool.C173.C173NativeProfileE1LiteralShear
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Regular Scores -/

public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity C173.Call47

private def ZeroPair {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W f : Ω → ℝ) : Prop :=
  Integrable (fun w => W w * f w) P ∧ (∫ w, W w * f w ∂P) = 0

private theorem ZeroPair.const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → ℝ} (h : ZeroPair P W (fun _ => 1)) (c : ℝ) :
    ZeroPair P W (fun _ => c) := by
  have he (w : Ω) : W w * c = c * (W w * 1) := by ring
  have hI : Integrable (fun w => c * (W w * 1)) P := h.1.const_mul c
  refine ⟨hI.congr (Filter.Eventually.of_forall fun w => (he w).symm), ?_⟩
  simp_rw [he, integral_const_mul, h.2, mul_zero]

private theorem ZeroPair.scale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W f : Ω → ℝ} (h : ZeroPair P W f) (c : ℝ) :
    ZeroPair P W (fun w => c * f w) := by
  have he (w : Ω) : W w * (c * f w) = c * (W w * f w) := by ring
  have hI : Integrable (fun w => c * (W w * f w)) P := h.1.const_mul c
  refine ⟨hI.congr (Filter.Eventually.of_forall fun w => (he w).symm), ?_⟩
  simp_rw [he, integral_const_mul, h.2, mul_zero]

private theorem ZeroPair.add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W f g : Ω → ℝ} (h : ZeroPair P W f) (k : ZeroPair P W g) :
    ZeroPair P W (fun w => f w + g w) := by
  have he (w : Ω) : W w * (f w + g w) = W w * f w + W w * g w := mul_add _ _ _
  have hI : Integrable (fun w => W w * f w + W w * g w) P := h.1.add k.1
  refine ⟨hI.congr (Filter.Eventually.of_forall fun w => (he w).symm), ?_⟩
  simp_rw [he, integral_add h.1 k.1, h.2, k.2, add_zero]

/-- The actual native witness is orthogonal to *both* printed regular
scores, with each pairing absolutely integrable under the original
sixteen-site harmonic experiment. This uses the original E1/E2 scores,
not supplied linear or quadratic surrogate nuisance coordinates. -/
theorem actual_original_bridge_regular_scores_zero
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (a b c p q r : Horizon (H : ℝ))
    (hab : (a : ℝ) ≤ b) (hbc : (b : ℝ) ≤ c) (hsep : (c : ℝ) ≤ p)
    (hpq : (p : ℝ) ≤ q) (hqr : (q : ℝ) ≤ r) :
    let Y (w : Ω) := Call34.observe (path.stateSegment H w)
    let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
    let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
    let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
    (Integrable (fun w => W w * nativeProfileTrapScoreOnPath α T (Y w)) P ∧
      (∫ w, W w * nativeProfileTrapScoreOnPath α T (Y w) ∂P) = 0) ∧
    (Integrable (fun w => W w * nativeProfileE1Score α κ T (Y w)) P ∧
      (∫ w, W w * nativeProfileE1Score α κ T (Y w) ∂P) = 0) := by
  let Y (w : Ω) := Call34.observe (path.stateSegment H w)
  let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
  let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
  let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
  let s₀ : Horizon (H : ℝ) := ⟨0, le_rfl, H.coe_nonneg⟩
  let sH : Horizon (H : ℝ) := ⟨H, H.coe_nonneg, le_rfl⟩
  have hAt (s : Horizon (H : ℝ)) (n : ℕ) : ZeroPair P W (fun w => Y w s ^ n) :=
    actual_original_bridge_single_power_zero G h16 hα hκ hT path hind hH a b c p q r s
      hab hbc hsep hpq hqr n
  have hClk (n : ℕ) : ZeroPair P W (fun w => nativeProfileReadoutPower (Y w) n) :=
    actual_original_bridge_readout_power_zero G h16 hα hκ hT path hind hH a b c p q r
      hab hbc hsep hpq hqr n
  have hOne : ZeroPair P W (fun _ => 1) := by
    have h := hAt s₀ 0
    unfold ZeroPair at h ⊢
    simpa only [pow_zero] using h
  let v := nativeProfileDarkVariance α κ T
  have hTrap : ZeroPair P W (fun w => nativeProfileTrapScoreOnPath α T (Y w)) := by
    have h := ((hOne.const (1/(2 * α) + (H : ℝ)/2)).add
      (((hAt s₀ 2).add (hAt sH 2)).scale (-(1/(4 * 16 * T))))).add
      ((hClk 2).scale (-(α/(2 * 16 * T))))
    convert h using 1
    funext w
    unfold nativeProfileTrapScoreOnPath nativeProfileTrapScore
    change 1/(2 * α) + (H : ℝ)/2-(Y w s₀ ^ 2 + Y w sH ^ 2)/(4 * 16 * T)-
      α * nativeProfileReadoutPower (Y w) 2/(2 * 16 * T) = _
    ring
  have hQuartic : ZeroPair P W (fun w => nativeProfileE1Score α κ T (Y w)) := by
    have h := ((((hOne.const (3 * v/(2 * α) + 3 * T/(4 * 16 * α ^ 2) + 3 * v * (H : ℝ)/2)).add
      (((hAt s₀ 4).add (hAt sH 4)).scale (-(1/(8 * T * 16 ^ 3))))).add
      (((hAt s₀ 2).add (hAt sH 2)).scale (-(3 * v/(4 * T * 16))))).add
      ((hClk 2).scale (3/(2 * 16 ^ 2)-3 * α * v/(2 * T * 16)))).add
      ((hClk 4).scale (-(α/(2 * T * 16 ^ 3))))
    convert h using 1
    funext w
    unfold nativeProfileE1Score
    dsimp only [v, s₀, sH]
    ring
  exact ⟨hTrap, hQuartic⟩

end C173.SpringBridge
