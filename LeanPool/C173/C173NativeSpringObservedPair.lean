/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringRegularScores
import all LeanPool.C173.C173NativeProfileE1MomentAlgebra
import all LeanPool.C173.C173NativeProfileE1ActionIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp

/-! # C173 Native Spring Observed Pair -/

public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity C173.Call40 C173.Call47

/-- Original three-date probe is continuous in the genuine scalar
path, in its compact-window continuous-map topology. -/
theorem continuous_brightBridgeOnObserved {H : ℝ≥0}
    (α : ℝ) (a b c : Horizon (H : ℝ)) :
    Continuous (brightBridgeOnObserved α a b c) := by
  unfold brightBridgeOnObserved measuredBrightBridge
  have h (t : Horizon (H : ℝ)) : Continuous (fun y : Call34.BrightPath H => y t) :=
    continuous_eval_const t
  fun_prop

private theorem measurable_readoutPower {H : ℝ≥0} (n : ℕ) :
    Measurable (fun y : Call34.BrightPath H => nativeProfileReadoutPower y n) := by
  have hc : Continuous (fun z : Call34.BrightPath H × Horizon (H : ℝ) => (z.1 z.2) ^ n) :=
    (continuous_fst.eval continuous_snd).pow n
  let _ : IsFiniteMeasure (vertexTimeMeasure H .trace) := C173.Call44.vertex_time_finite H .trace
  exact (hc.stronglyMeasurable.integral_prod_right' (ν := vertexTimeMeasure H .trace)).measurable

private theorem measurable_reg_scores {H : ℝ≥0} (α κ T : ℝ) :
    Measurable (nativeProfileTrapScoreOnPath (H := H) α T) ∧
    Measurable (nativeProfileE1Score (H := H) α κ T) := by
  have h (t : Horizon (H : ℝ)) : Measurable (fun y : Call34.BrightPath H => y t) :=
    ContinuousMap.measurable_eval t
  have h2 := measurable_readoutPower (H := H) 2
  have h4 := measurable_readoutPower (H := H) 4
  constructor
  · unfold nativeProfileTrapScoreOnPath nativeProfileTrapScore
    fun_prop
  · unfold nativeProfileE1Score
    fun_prop

/-- The original witness pairing and its absolute integrability are
preserved exactly on the measured observed-law pushforward. In
particular both centering constants are the observed variances, not
a prescribed variance or a different reference experiment. -/
theorem actual_spring_bridge_pair_pushforward
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ≥0} (Y : Ω → Call34.BrightPath H) (hY : AEMeasurable Y P)
    (α : ℝ) (a b c p q r : Horizon (H : ℝ)) (f : Call34.BrightPath H → ℝ) (hf : Measurable f) :
    let Q := P.map Y
    let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
    let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
    let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
    let D := springBridgeWitnessOnObserved Q α a b c p q r
    (Integrable (fun y => D y * f y) Q ↔ Integrable (fun w => W w * f (Y w)) P) ∧
    (∫ y, D y * f y ∂Q) = ∫ w, W w * f (Y w) ∂P := by
  let Q := P.map Y
  let U := brightBridgeOnObserved α a b c
  let V := brightBridgeOnObserved α p q r
  let Ua := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
  let Va := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
  let W (w : Ω) := (Ua w ^ 2-Var[Ua;P]) * (Va w ^ 2-Var[Va;P])
  let D := springBridgeWitnessOnObserved Q α a b c p q r
  have hmU : Measurable U := (continuous_brightBridgeOnObserved α a b c).measurable
  have hmV : Measurable V := (continuous_brightBridgeOnObserved α p q r).measurable
  have hvU : Var[U;Q] = Var[Ua;P] := variance_map hmU.aemeasurable hY
  have hvV : Var[V;Q] = Var[Va;P] := variance_map hmV.aemeasurable hY
  have hdm : Measurable D :=
    ((hmU.pow_const (2 : ℕ)).sub measurable_const).mul
      ((hmV.pow_const (2 : ℕ)).sub measurable_const)
  have he (w : Ω) : D (Y w) = W w := by
    change (U (Y w) ^ 2-Var[U;Q]) * (V (Y w) ^ 2-Var[V;Q]) = _
    rw [hvU, hvV]
    rfl
  have hm := (hdm.mul hf).aestronglyMeasurable (μ := Q)
  have A : Integrable (fun y => D y * f y) Q ↔ Integrable (fun w => D (Y w) * f (Y w)) P :=
    integrable_map_measure hm hY
  have B : (∫ y, D y * f y ∂Q) = ∫ w, D (Y w) * f (Y w) ∂P := integral_map hY hm
  simp only [he] at A B
  exact ⟨A, B⟩

/-- Both native regular-score pairings vanish on the same actual
observed probability measure used by the F6 span, with the test
centered in that measure. -/
theorem actual_observed_bridge_regular_scores_zero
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
    let Q := P.map Y
    let W := springBridgeWitnessOnObserved Q α a b c p q r
    (Integrable (fun y => W y * nativeProfileTrapScoreOnPath α T y) Q ∧
      (∫ y, W y * nativeProfileTrapScoreOnPath α T y ∂Q) = 0) ∧
    (Integrable (fun y => W y * nativeProfileE1Score α κ T y) Q ∧
      (∫ y, W y * nativeProfileE1Score α κ T y ∂Q) = 0) := by
  let Y (w : Ω) := Call34.observe (path.stateSegment H w)
  have hC : Continuous (Call34.observe : StatePath ι H → Call34.BrightPath H) :=
    ContinuousMap.continuous_postcomp C173.Pathwise.unweightedReadout
  have hY : AEMeasurable Y P := hC.measurable.comp_aemeasurable
    (path.stateSegment_aemeasurable (NNReal.coe_pos.mpr hH))
  obtain ⟨A, B⟩ := actual_original_bridge_regular_scores_zero G h16 hα hκ hT
    path hind hH a b c p q r hab hbc hsep hpq hqr
  have h := measurable_reg_scores (H := H) α κ T
  obtain ⟨AI, AE⟩ := actual_spring_bridge_pair_pushforward Y hY α a b c p q r
    (nativeProfileTrapScoreOnPath α T) h.1
  obtain ⟨BI, BE⟩ := actual_spring_bridge_pair_pushforward Y hY α a b c p q r
    (nativeProfileE1Score α κ T) h.2
  exact ⟨⟨AI.mpr A.1, AE.trans A.2⟩, ⟨BI.mpr B.1, BE.trans B.2⟩⟩

end C173.SpringBridge
