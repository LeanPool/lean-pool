/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringRawWord
public import LeanPool.C173.C173PhysicalActionVariables
public import LeanPool.C173.C173NativeMixedScoreGrowth
public import LeanPool.C173.C173Call38Projectors
public import LeanPool.C173.C173StaticEq30ScalarKernel
import all LeanPool.C173.C173NativeProfileE1ScoreSeat
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # C173 Native Spring Second Quartic Word -/

public section
noncomputable section
open Matrix MeasureTheory
open scoped NNReal BigOperators Topology

namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity C173.Call47 C173.Call38
open C173.StaticEq30 (pairSimpleGraph)

private theorem native_quartic_cross_eq_actionB (G : PairGraph)
    {T : ℝ} {H : ℝ≥0} (x : StatePath Site H) :
    nativeGraphActionCross (pairSimpleGraph G) H.coe_nonneg x T (0, 0, 1) (0, 0, 1) =
      -2 * physicalActionB T H (extendPath H.coe_nonneg x) := by
  let z := extendPath H.coe_nonneg x
  have hc : Continuous z := x.continuous.comp continuous_projIcc
  have hI (i : Site) : Continuous (fun t : ℝ => z t i ^ 6) :=
    ((continuous_apply i).comp hc).pow _
  have hS : (∫ t in 0..(H : ℝ), ∑ i : Site, z t i ^ 6) = ∑ i : Site, ∫ t in 0..(H : ℝ), z t i ^ 6 :=
    intervalIntegral.integral_finsetSum (fun i _ => (hI i).intervalIntegrable _ _)
  have hzero : harmonicGraphMatrix (pairSimpleGraph G) 0 0 = 0 := by
    simp [harmonicGraphMatrix]
  unfold nativeGraphActionCross
  change (-(∫ t in 0..(H : ℝ), ∑ i : Site,
    mixedDirectionalForce (harmonicGraphMatrix (pairSimpleGraph G) 0 0) 1 (z t) i *
    mixedDirectionalForce (harmonicGraphMatrix (pairSimpleGraph G) 0 0) 1 (z t) i))/(2 * T) = _
  rw [hzero]
  simp only [mixedDirectionalForce, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
    zero_add, one_mul]
  simp_rw [← pow_add, Nat.reduceAdd]
  rw [hS]
  unfold physicalActionB
  change -_/(2 * T) = -2 * (_/(4 * T))
  rw [show (4 : ℝ) * T = 2 * (2 * T) by ring]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

/-- The actual normalized B5 second quartic word contains the original
A and B, and the exact signed Gibbs partition curvature. Both clock
weights are literal; this is a path-level identity before any
conditional averages, not an assumed observed-score decomposition. -/
theorem native_spring_second_quartic_full_path_word (G : PairGraph)
    (α κ : ℝ) {T : ℝ} (hT : 0 < T) {H : ℝ≥0} (x : StatePath Site H) :
    let Γ := pairSimpleGraph G
    let K := harmonicGraphMatrix Γ α κ
    let z := extendPath H.coe_nonneg x
    let A := physicalActionA K T H z
    let B := physicalActionB T H z
    let Z₁ := nativeGraphPartitionRatio Γ T [(0, 0, 1)] (α, κ, 0)
    let Z₂ := nativeGraphPartitionRatio Γ T [(0, 0, 1), (0, 0, 1)] (α, κ, 0)
    nativeGraphPathMixedScore Γ H.coe_nonneg x K T [(0, 0, 1), (0, 0, 1)] (α, κ, 0) =
      (A + Z₁) ^ 2-2 * B-(Z₂-Z₁ ^ 2) := by
  dsimp only
  simp only [nativeGraphPathMixedScore, NativeMixedScorePoly.score, NativeMixedScorePoly.diff,
    NativeMixedScorePoly.eval, nativeProfile_quartic_slope_eq_neg_action G α κ hT x,
    native_quartic_cross_eq_actionB]
  ring

/-- At the harmonic center the actual actions A and B are jointly
bounded by the already checked original endpoint-plus-clock envelope. -/
theorem native_spring_physical_AB_energy_bound (G : PairGraph)
    (α κ : ℝ) {T : ℝ} (hT : 0 < T) (H : ℝ≥0) :
    let K := harmonicGraphMatrix (pairSimpleGraph G) α κ
    ∃ C ≥ 0, ∀ x : StatePath Site H,
      |physicalActionA K T H (extendPath H.coe_nonneg x)|+
        |physicalActionB T H (extendPath H.coe_nonneg x)| ≤ C * (1 + physicalEnergyPower H 3
          x) := by
  let Γ := pairSimpleGraph G
  let K := harmonicGraphMatrix Γ α κ
  let D := harmonicGraphMatrix Γ 0 0
  obtain ⟨C, hC, h⟩ := native_action_affine_scores_le_sixth_energy K K D hT 0 1 H
  refine ⟨C, hC, fun x => ?_⟩
  have hh := h x
  have hA := nativeProfile_quartic_slope_eq_neg_action G α κ hT x
  change mixedActionLinearScore K K D T 0 1 H (extendPath H.coe_nonneg x) =
    -physicalActionA K T H (extendPath H.coe_nonneg x) at hA
  have hB := native_quartic_cross_eq_actionB G (T := T) x
  have hCross : nativeGraphActionCross Γ H.coe_nonneg x T (0, 0, 1) (0, 0, 1) =
      2 * mixedActionQuadraticScore D T 1 H (extendPath H.coe_nonneg x) := by
    unfold nativeGraphActionCross mixedActionQuadraticScore
    simp only [pow_two, D, Γ]
    rw [show (4 : ℝ) * T = 2 * (2 * T) by ring]
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  have hB' : mixedActionQuadraticScore D T 1 H (extendPath H.coe_nonneg x) =
      -physicalActionB T H (extendPath H.coe_nonneg x) := by
    rw [hCross] at hB
    linarith
  change |mixedActionLinearScore K K D T 0 1 H (extendPath H.coe_nonneg x)|+
    |mixedActionQuadraticScore D T 1 H (extendPath H.coe_nonneg x)| ≤ _ at hh
  rw [hA, hB', abs_neg, abs_neg] at hh
  exact hh

end C173.SpringBridge
