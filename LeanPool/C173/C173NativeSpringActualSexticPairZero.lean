/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringSexticRemainder
public import LeanPool.C173.C173NativeSpringRegularClock
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Actual Sextic Pair Zero -/

public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call38 C173.Call40 C173.Call43 C173.Call47

/-- The original B5 sextic physical posterior term at native k
vanishes against fixed actual bright W at reference κ. This uses the
true polynomial moment clock, not a surrogate quartic score. -/
theorem native_spring_actual_sextic_weighted_pair_zero
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (G : PairGraph) {α κ k T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hk : 0 ≤ k) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix (C173.StaticEq30.pairSimpleGraph G) α κ) 0 0 T)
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
    let B (w : Ω) := ∫ x, physicalActionB T H (extendPath H.coe_nonneg x)
      ∂Call34.shiftedDarkKernel D (Y w)
    Integrable (fun w => W w * B w) P ∧ (∫ w, W w * B w ∂P) = 0 := by
  let Γ := C173.StaticEq30.pairSimpleGraph G
  let D := P'.map (Call34.darkProject ∘ shifted.stateSegment H)
  let Y (w : Ω) := Call34.observe (path.stateSegment H w)
  let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
  let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
  let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
  let B (w : Ω) := ∫ x, physicalActionB T H (extendPath H.coe_nonneg x)
    ∂Call34.shiftedDarkKernel D (Y w)
  let M (n : ℕ) (w : Ω) := W w * nativeProfileReadoutPower (Y w) n
  let v := nativeProfileDarkVariance α k T
  let τ := ∫ _ : Horizon (H : ℝ), (1 : ℝ) ∂vertexTimeMeasure H .sextic
  let c₆ := (4/T)/(16 : ℝ) ^ 6
  let c₄ := (4/T) * (15 * v/(16 : ℝ) ^ 4)
  let c₂ := (4/T) * (45 * v ^ 2/(16 : ℝ) ^ 2)
  let c₀ := (4/T) * (15 * v ^ 3 * τ)
  have h16 : Fintype.card Site = 16 := by norm_num [Site]
  have mk (n : ℕ) : Integrable (M n) P ∧ (∫ w, M n w ∂P) = 0 :=
    actual_original_bridge_readout_power_zero Γ h16 hα hκ hT path hind hH a b c p q r
      hab hbc hsep hpq hqr n
  have wK : Integrable W P ∧ (∫ w, W w ∂P) = 0 := by
    simpa only [pow_zero, mul_one] using
      (actual_original_bridge_single_power_zero Γ h16 hα hκ hT path hind hH a b c p q r a
        hab hbc hsep hpq hqr 0)
  have e (w : Ω) : W w * B w = c₆ * M 6 w + c₄ * M 4 w + c₂ * M 2 w + c₀ * W w := by
    have he := native_spring_sextic_action_one_slot G hα hk hT shifted hShifted hH (Y w)
    change B w = (4/T) * (nativeProfileReadoutPower (Y w) 6/16 ^ 6+
      (15 * v/16 ^ 4) * nativeProfileReadoutPower (Y w) 4+
      (45 * v ^ 2/16 ^ 2) * nativeProfileReadoutPower (Y w) 2 + 15 * v ^ 3 * τ) at he
    rw [he]
    dsimp only [c₆, c₄, c₂, c₀, M]
    ring
  have h₆ := (mk 6).1.const_mul c₆
  have h₄ := (mk 4).1.const_mul c₄
  have h₂ := (mk 2).1.const_mul c₂
  have h₀ := wK.1.const_mul c₀
  have h64 := h₆.fun_add h₄
  have h642 := h64.fun_add h₂
  change Integrable (fun w => W w * B w) P ∧ (∫ w, W w * B w ∂P) = 0
  simp_rw [e]
  refine ⟨h642.fun_add h₀, ?_⟩
  rw [integral_add h642 h₀, integral_add h64 h₂, integral_add h₆ h₄]
  simp only [integral_const_mul, (mk 6).2, (mk 4).2, (mk 2).2, wK.2, mul_zero, add_zero]

end C173.SpringBridge
