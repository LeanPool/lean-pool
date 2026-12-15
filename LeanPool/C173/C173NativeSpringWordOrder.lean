/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringRawWord
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Word Order -/

public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory Topology

namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity C173.Call47

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (G : SimpleGraph ι) [DecidableRel G.Adj]

private theorem partition_pair (T : ℝ) (θ a b : NativeGraphParams) :
    nativeGraphPartitionRatio G T [a, b] θ = nativeGraphPartitionRatio G T [b, a] θ := by
  unfold nativeGraphPartitionRatio nativeGraphMixedPartitionJet
  apply congrArg (fun s : ℝ => s / _)
  apply integral_congr_ae
  filter_upwards with x
  simp only [nativeGraphPartitionMultiplier, mul_one, mul_comm
    (-nativeGraphPotential G a x/T) (-nativeGraphPotential G b x/T)]

private theorem partition_triple (T : ℝ) (θ a b c : NativeGraphParams) :
    nativeGraphPartitionRatio G T [a, b, c] θ = nativeGraphPartitionRatio G T [c, b, a] θ := by
  unfold nativeGraphPartitionRatio nativeGraphMixedPartitionJet
  apply congrArg (fun s : ℝ => s / _)
  apply integral_congr_ae
  filter_upwards with x
  simp only [nativeGraphPartitionMultiplier, mul_one]
  ring

/-- The actual two and three inserted words of the physical normalized
density can be reversed pointwise. This is a finite identity of the
original signed action and partition jets, not analytic Schwarz. -/
theorem native_spring_density_word_order {H : ℝ} (hH : 0 ≤ H)
    (μ : Measure (StatePath ι H)) [IsFiniteMeasure μ] (K₀ : ι → ι → ℝ) (T : ℝ)
    (θ a b c : NativeGraphParams) (y : Call34.BrightPath H) :
    let R w := nativeGraphConditionalMixedJet G hH μ K₀ T w θ y
    R [a, b] = R [b, a] ∧ R [a, b, c] = R [c, b, a] := by
  dsimp only
  unfold nativeGraphConditionalMixedJet
  constructor <;> apply integral_congr_ae <;> filter_upwards with x
  · simp only [nativeGraphPathMixedScore, NativeMixedScorePoly.score, NativeMixedScorePoly.diff,
      NativeMixedScorePoly.eval]
    rw [nativeGraphActionCross_swap G hH x T a b, partition_pair G T θ a b]
    ring
  · simp only [nativeGraphPathMixedScore, NativeMixedScorePoly.score, NativeMixedScorePoly.diff,
      NativeMixedScorePoly.eval]
    rw [nativeGraphActionCross_swap G hH x T a b,
      nativeGraphActionCross_swap G hH x T a c,
      nativeGraphActionCross_swap G hH x T b c,
      partition_pair G T θ a b, partition_pair G T θ a c, partition_pair G T θ b c,
      partition_triple G T θ a b c]
    ring

/-- Exact order transport on the native observed square-root
coefficients at the same reference, model and chart point. -/
theorem native_spring_root_word_order {H : ℝ} (hH : 0 ≤ H)
    (μ : Measure (StatePath ι H)) [IsFiniteMeasure μ] (K₀ : ι → ι → ℝ) (T : ℝ)
    (θ a b c : NativeGraphParams) (y : Call34.BrightPath H) :
    let F w := nativeGraphConditionalMixedRootJet G hH μ K₀ T w θ y
    F [a, b] = F [b, a] ∧ F [a, b, c] = F [c, b, a] := by
  let R w := nativeGraphConditionalMixedJet G hH μ K₀ T w θ y
  let F w := nativeGraphConditionalMixedRootJet G hH μ K₀ T w θ y
  have ab : R [a, b] = R [b, a] := (native_spring_density_word_order G hH μ K₀ T θ a b c y).1
  have ac : R [a, c] = R [c, a] := (native_spring_density_word_order G hH μ K₀ T θ a c b y).1
  have bc : R [b, c] = R [c, b] := (native_spring_density_word_order G hH μ K₀ T θ b c a y).1
  have abc : R [a, b, c] = R [c, b, a] := (native_spring_density_word_order G hH μ K₀ T θ a b c y).2
  have expansion (w : List NativeGraphParams) : F w =
      √(R []) * (NativeMixedScorePoly.observedScore w).eval (fun _ => 0) (fun _ _ => 0)
        (fun v => R v/R []) := rfl
  change F [a, b] = F [b, a] ∧ F [a, b, c] = F [c, b, a]
  constructor
  · simp only [expansion, NativeMixedScorePoly.observedScore, NativeMixedScorePoly.diff,
      NativeMixedScorePoly.eval, ab]
    ring
  · simp only [expansion, NativeMixedScorePoly.observedScore, NativeMixedScorePoly.diff,
      NativeMixedScorePoly.eval, ab, ac, bc, abc]
    ring

end C173.SpringBridge
