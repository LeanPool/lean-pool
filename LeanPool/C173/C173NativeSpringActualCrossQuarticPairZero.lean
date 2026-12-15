/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringActualCrossQuarticPosterior
public import LeanPool.C173.C173NativeSpringRegularClock
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Actual Cross Quartic Pair Zero -/

public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ProbabilityTheory
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call38 C173.Call44 C173.Call47
open C173.StaticEq30 (pairSimpleGraph)

/-- The actual original mixed-action cross posterior expectation has zero
fixed two-bridge pairing. Native absolute integrability is retained. -/
theorem native_spring_actual_cross_quartic_posterior_pair_zero
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (G : PairGraph) {α κ k T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hk : 0 ≤ k) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph G) α κ) 0 0 T)
    (shifted : GibbsQuarticPath P' (pairStiffness G α k) 0 0 T)
    (hind : path.InitialNoiseIndependent) (hShifted : shifted.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H)
    (a b c p q r : Horizon (H : ℝ))
    (hab : (a : ℝ) ≤ b) (hbc : (b : ℝ) ≤ c) (hsep : (c : ℝ) ≤ p)
    (hpq : (p : ℝ) ≤ q) (hqr : (q : ℝ) ≤ r) :
    let D := P'.map (Call34.darkProject ∘ shifted.stateSegment H)
    let Y (w : Ω) := Call34.observe (path.stateSegment H w)
    let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
    let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
    let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
    let C (w : Ω) := ∫ x, nativeGraphActionCross (pairSimpleGraph G)
      H.coe_nonneg x T (0, 0, 1) (1, 0, 0) ∂Call34.shiftedDarkKernel D (Y w)
    Integrable (fun w => W w * C w) P ∧ (∫ w, W w * C w ∂P) = 0 := by
  let D := P'.map (Call34.darkProject ∘ shifted.stateSegment H)
  let Y (w : Ω) := Call34.observe (path.stateSegment H w)
  let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
  let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
  let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
  let C (w : Ω) := ∫ x, nativeGraphActionCross (pairSimpleGraph G)
    H.coe_nonneg x T (0, 0, 1) (1, 0, 0) ∂Call34.shiftedDarkKernel D (Y w)
  let v := nativeProfileDarkVariance α k T
  let τ := ∫ _ : Horizon (H : ℝ), (1 : ℝ) ∂Call40.vertexTimeMeasure H .force
  let c₄ : ℝ := -(16/(2 * T))/(16 : ℝ) ^ 4
  let c₂ : ℝ := -(16/(2 * T)) * (6 * v/16 ^ 2)
  let c₀ : ℝ := -(16/(2 * T)) * (3 * v ^ 2 * τ)
  let M (n : ℕ) (w : Ω) := W w * nativeProfileReadoutPower (Y w) n
  have h16 : Fintype.card Site = 16 := by norm_num [Site]
  have hM (n : ℕ) : Integrable (M n) P ∧ (∫ w, M n w ∂P) = 0 :=
    actual_original_bridge_readout_power_zero (pairSimpleGraph G) h16 hα hκ hT path hind hH
      a b c p q r hab hbc hsep hpq hqr n
  have wK : Integrable W P ∧ (∫ w, W w ∂P) = 0 := by
    simpa only [pow_zero, mul_one] using
      (actual_original_bridge_single_power_zero (pairSimpleGraph G) h16 hα hκ hT path hind hH
        a b c p q r a hab hbc hsep hpq hqr 0)
  have wr (w : Ω) : W w * C w = c₄ * M 4 w + c₂ * M 2 w + c₀ * W w := by
    have hr := (native_spring_actual_cross_quartic_posterior_one_slot
      G hα hk hT shifted hShifted hH (Y w)).2
    change C w = -(16/(2 * T)) * (nativeProfileReadoutPower (Y w) 4/16 ^ 4+
      (6 * v/16 ^ 2) * nativeProfileReadoutPower (Y w) 2 + 3 * v ^ 2 * τ) at hr
    rw [hr]
    dsimp only [M, c₄, c₂, c₀]
    ring
  have i₄ : Integrable (fun w => c₄ * M 4 w) P := (hM 4).1.const_mul c₄
  have i₂ : Integrable (fun w => c₂ * M 2 w) P := (hM 2).1.const_mul c₂
  have i₀ : Integrable (fun w => c₀ * W w) P := wK.1.const_mul c₀
  have i₄₂ : Integrable (fun w => c₄ * M 4 w + c₂ * M 2 w) P := i₄.fun_add i₂
  have iAll : Integrable (fun w => c₄ * M 4 w + c₂ * M 2 w + c₀ * W w) P := i₄₂.fun_add i₀
  change Integrable (fun w => W w * C w) P ∧ (∫ w, W w * C w ∂P) = 0
  refine ⟨iAll.congr (Eventually.of_forall fun w => (wr w).symm), ?_⟩
  have er : (∫ w, W w * C w ∂P) = ∫ w, c₄ * M 4 w + c₂ * M 2 w + c₀ * W w ∂P :=
    integral_congr_ae (Eventually.of_forall wr)
  rw [er, integral_add i₄₂ i₀, integral_add i₄ i₂]
  simp only [integral_const_mul, (hM 4).2, (hM 2).2, wK.2, mul_zero, add_zero]

end C173.SpringBridge
