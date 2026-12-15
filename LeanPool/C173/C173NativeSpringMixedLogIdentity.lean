/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringObservedSecondLog
import LeanPool.C173.C173NativeProfileCommonBaseline
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Mixed Log Identity -/

public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call38 C173.Call47
open C173.StaticEq30 (pairSimpleGraph)

/-- Exact centered normalized mixed log word on the original harmonic
B5 conditional law. This is not the mixed root word, and does not
discard its score product. Native moments are explicitly required
for this local step and supplied separately by the physical model. -/
theorem native_spring_actual_mixed_log_at_harmonic_reference
    (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    {H : ℝ≥0} (μ : Measure (StatePath Site H)) [IsFiniteMeasure μ]
    (y : Call34.BrightPath H) (v w : NativeGraphParams)
    (hInt :
      let Γ := pairSimpleGraph G
      let K := harmonicGraphMatrix Γ α κ
      let obs : StatePath Site H → Call34.BrightPath H := Call34.observe
      let η := condDistrib id obs μ y
      MemLp (fun x => nativeGraphActionSlope Γ H.coe_nonneg x K T (α, κ, 0) v) 2 η ∧
      MemLp (fun x => nativeGraphActionSlope Γ H.coe_nonneg x K T (α, κ, 0) w) 2 η ∧
      Integrable (fun x => nativeGraphActionCross Γ H.coe_nonneg x T w v) η) :
    let Γ := pairSimpleGraph G
    let K := harmonicGraphMatrix Γ α κ
    let obs : StatePath Site H → Call34.BrightPath H := Call34.observe
    let η := condDistrib id obs μ y
    let R q := nativeGraphConditionalMixedJet Γ H.coe_nonneg μ K T q (α, κ, 0) y
    let L (d : NativeGraphParams) (x : StatePath Site H) :=
      nativeGraphActionSlope Γ H.coe_nonneg x K T (α, κ, 0) d
    let Z q := nativeGraphPartitionRatio Γ T q (α, κ, 0)
    R [v, w]-R [v] * R [w] =
      (∫ x, nativeGraphActionCross Γ H.coe_nonneg x T w v ∂η)+
        cov[L v, L w;η]-(Z [v, w]-Z [v] * Z [w]) := by
  let Γ := pairSimpleGraph G
  let K := harmonicGraphMatrix Γ α κ
  let obs : StatePath Site H → Call34.BrightPath H := Call34.observe
  let η := condDistrib id obs μ y
  let R q := nativeGraphConditionalMixedJet Γ H.coe_nonneg μ K T q (α, κ, 0) y
  let L (d : NativeGraphParams) (x : StatePath Site H) :=
    nativeGraphActionSlope Γ H.coe_nonneg x K T (α, κ, 0) d
  let C (x : StatePath Site H) := nativeGraphActionCross Γ H.coe_nonneg x T w v
  let Z q := nativeGraphPartitionRatio Γ T q (α, κ, 0)
  let D (d : NativeGraphParams) (x : StatePath Site H) := L d x-Z [d]
  let z := Z [v, w]-Z [v] * Z [w]
  have hv : MemLp (L v) 2 η := hInt.1
  have hw : MemLp (L w) 2 η := hInt.2.1
  have hc : Integrable C η := hInt.2.2
  have hdv : MemLp (D v) 2 η := hv.sub (memLp_const _)
  have hdw : MemLp (D w) 2 η := hw.sub (memLp_const _)
  have hp (x : StatePath Site H) :
      nativeGraphPathDensity Γ H.coe_nonneg x K T (α, κ, 0) = 1 :=
    nativeGraphPathDensity_baseline_eq_one Γ H.coe_nonneg hα hκ hT x
  have atom (d : NativeGraphParams) :
      R [d] = ∫ x, D d x ∂η := by
    change (∫ x, nativeGraphPathDensity Γ H.coe_nonneg x K T (α, κ, 0) *
      nativeGraphPathMixedScore Γ H.coe_nonneg x K T [d] (α, κ, 0) ∂η) = _
    simp only [hp, one_mul, D, L, Z, nativeGraphPathMixedScore, NativeMixedScorePoly.score,
      NativeMixedScorePoly.diff, NativeMixedScorePoly.eval, zero_add, sub_eq_add_neg]
  have pair : R [v, w] = (∫ x, (D v * D w) x ∂η) + (∫ x, C x ∂η)-z := by
    change (∫ x, nativeGraphPathDensity Γ H.coe_nonneg x K T (α, κ, 0) *
      nativeGraphPathMixedScore Γ H.coe_nonneg x K T [v, w] (α, κ, 0) ∂η) = _
    have e (x : StatePath Site H) :
        nativeGraphPathMixedScore Γ H.coe_nonneg x K T [v, w] (α, κ, 0) =
        (D v * D w) x + C x-z := by
      simp only [D, L, C, Z, z, nativeGraphPathMixedScore, NativeMixedScorePoly.score,
        NativeMixedScorePoly.diff, NativeMixedScorePoly.eval, Pi.mul_apply]
      ring
    simp only [hp, one_mul, e]
    have hprod : Integrable (D v * D w) η := hdv.integrable_mul hdw
    have hsum : Integrable (fun x => (D v * D w) x + C x) η := by
      exact hprod.fun_add hc
    rw [integral_sub hsum (integrable_const z),
      integral_add hprod hc, integral_const, probReal_univ, one_smul]
  have cv : cov[D v, D w;η] = cov[L v, L w;η] := by
    change cov[fun x => L v x-Z [v], fun x => L w x-Z [w];η] = _
    rw [covariance_sub_const_left (hv.integrable (by simp)),
      covariance_sub_const_right (hw.integrable (by simp))]
  change R [v, w]-R [v] * R [w] = (∫ x, C x ∂η) + cov[L v, L w;η]-z
  rw [← cv, covariance_eq_sub hdv hdw, pair, atom v, atom w]
  ring

end C173.SpringBridge
