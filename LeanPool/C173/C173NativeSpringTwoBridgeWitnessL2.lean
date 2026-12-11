/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringObservedPair
public import LeanPool.C173.C173NativeSpringActualFubiniMoments
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # C173 Native Spring Two Bridge Witness L2 -/

public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity

/-- The original centered-square two-bridge witness really is L² on
the actual observed harmonic pushforward. All eighth moments are
from the original finite Gaussian window, not a supplied product law.
This supplies the bounded functional for the B6/F6 jet derivative. -/
theorem actual_original_two_bridge_witness_memLp
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (a b c p q r : Horizon (H : ℝ)) :
    let Y (w : Ω) := Call34.observe (path.stateSegment H w)
    let Q := P.map Y
    MemLp (springBridgeWitnessOnObserved Q α a b c p q r) 2 Q := by
  let Y (w : Ω) := Call34.observe (path.stateSegment H w)
  let Q := P.map Y
  let Ua := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
  let Va := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
  let S (w : Ω) := (Ua w ^ 2-Var[Ua;P]) * (Va w ^ 2-Var[Va;P])
  let A := brightBridgeOnObserved α a b c
  let B := brightBridgeOnObserved α p q r
  let W := springBridgeWitnessOnObserved Q α a b c p q r
  let d : Fin 6 → Horizon (H : ℝ) := ![a, b, c, p, q, r]
  obtain ⟨g, _⟩ := actual_bright_finite_window_covariance G h16 hα hκ hT path hind hH d
  have gUV := actual_bright_bridge_augmented_gaussian α (fun j => (d j : ℝ))
    (fun j w => Y w (d j)) 0 1 2 3 4 5 g
  have gU : HasGaussianLaw Ua P := by
    refine (gUV.eval (Sum.inl (0 : Fin 2))).congr ?_
    filter_upwards with w
    rfl
  have gV : HasGaussianLaw Va P := by
    refine (gUV.eval (Sum.inl (1 : Fin 2))).congr ?_
    filter_upwards with w
    rfl
  let _ : ENNReal.HolderTriple 8 8 4 := .of_toReal (by norm_num [Real.holderTriple_iff])
  let _ : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have u8 : MemLp Ua 8 P := gU.memLp (p := 8) (by norm_num)
  have v8 : MemLp Va 8 P := gV.memLp (p := 8) (by norm_num)
  have u4 : MemLp (fun w => Ua w ^ 2) 4 P := by
    simpa only [pow_two] using u8.fun_mul u8
  have v4 : MemLp (fun w => Va w ^ 2) 4 P := by
    simpa only [pow_two] using v8.fun_mul v8
  have uc : MemLp (fun w => Ua w ^ 2-Var[Ua;P]) 4 P :=
    u4.sub (memLp_const _)
  have vc : MemLp (fun w => Va w ^ 2-Var[Va;P]) 4 P :=
    v4.sub (memLp_const _)
  have hS : MemLp S 2 P := uc.fun_mul vc
  have hOC : Continuous (Call34.observe : StatePath ι H → Call34.BrightPath H) :=
    ContinuousMap.continuous_postcomp C173.Pathwise.unweightedReadout
  have hY : AEMeasurable Y P := hOC.measurable.comp_aemeasurable
    (path.stateSegment_aemeasurable (NNReal.coe_pos.mpr hH))
  have hA : Measurable A := (continuous_brightBridgeOnObserved α a b c).measurable
  have hB : Measurable B := (continuous_brightBridgeOnObserved α p q r).measurable
  have hvA : Var[A;Q] = Var[Ua;P] := variance_map hA.aemeasurable hY
  have hvB : Var[B;Q] = Var[Va;P] := variance_map hB.aemeasurable hY
  have hW : Measurable W :=
    ((hA.pow_const (2 : ℕ)).sub measurable_const).mul
      ((hB.pow_const (2 : ℕ)).sub measurable_const)
  have e (w : Ω) : W (Y w) = S w := by
    change (A (Y w) ^ 2-Var[A;Q]) * (B (Y w) ^ 2-Var[B;Q]) = _
    rw [hvA, hvB]
    rfl
  change MemLp W 2 Q
  exact (memLp_map_measure_iff hW.aestronglyMeasurable hY).mpr
    ((memLp_congr_ae (Eventually.of_forall fun w => (e w).symm)).mp hS)

end C173.SpringBridge
