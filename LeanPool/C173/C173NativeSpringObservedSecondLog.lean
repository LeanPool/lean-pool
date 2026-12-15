/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringSecondQuarticWord
import all LeanPool.C173.C173NativeProfileE1ScoreSeat
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Observed Second Log -/

public section
noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ProbabilityTheory Topology

namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity C173.Call47 C173.Call38
open C173.StaticEq30 (pairSimpleGraph)

/-- At its own harmonic reference the actual normalized B5 observed
second log coefficient is exactly minus the posterior sextic action
plus half its quartic variance minus half the normalized Gibbs log
curvature. The explicit moment premises refer to the original
conditional law (not a substituted score or regularity assertion). -/
theorem native_spring_observed_second_log_at_own_reference (G : PairGraph)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    {H : ℝ≥0} (μ : Measure (StatePath Site H)) [IsFiniteMeasure μ]
    (y : Call34.BrightPath H)
    (hInt :
      let obs : StatePath Site H → Call34.BrightPath H := Call34.observe
      let η := condDistrib id obs μ y
      let K := harmonicGraphMatrix (pairSimpleGraph G) α κ
      MemLp (fun x => physicalActionA K T H (extendPath H.coe_nonneg x)) 2 η ∧
      Integrable (fun x => physicalActionB T H (extendPath H.coe_nonneg x)) η) :
    let Γ := pairSimpleGraph G
    let K := harmonicGraphMatrix Γ α κ
    let obs : StatePath Site H → Call34.BrightPath H := Call34.observe
    let η := condDistrib id obs μ y
    let A (x : StatePath Site H) := physicalActionA K T H (extendPath H.coe_nonneg x)
    let B (x : StatePath Site H) := physicalActionB T H (extendPath H.coe_nonneg x)
    let Z₁ := nativeGraphPartitionRatio Γ T [(0, 0, 1)] (α, κ, 0)
    let Z₂ := nativeGraphPartitionRatio Γ T [(0, 0, 1), (0, 0, 1)] (α, κ, 0)
    let R w := nativeGraphConditionalMixedJet Γ H.coe_nonneg μ K T w (α, κ, 0) y
    (R [(0, 0, 1), (0, 0, 1)]-(R [(0, 0, 1)]) ^ 2)/2 =
      -(∫ x, B x ∂η) + (1/2) * Var[A;η]-(1/2) * (Z₂-Z₁ ^ 2) := by
  let Γ := pairSimpleGraph G
  let K := harmonicGraphMatrix Γ α κ
  let obs : StatePath Site H → Call34.BrightPath H := Call34.observe
  let η := condDistrib id obs μ y
  let A (x : StatePath Site H) := physicalActionA K T H (extendPath H.coe_nonneg x)
  let B (x : StatePath Site H) := physicalActionB T H (extendPath H.coe_nonneg x)
  let Z₁ := nativeGraphPartitionRatio Γ T [(0, 0, 1)] (α, κ, 0)
  let Z₂ := nativeGraphPartitionRatio Γ T [(0, 0, 1), (0, 0, 1)] (α, κ, 0)
  let D (x : StatePath Site H) := A x + Z₁
  let R w := nativeGraphConditionalMixedJet Γ H.coe_nonneg μ K T w (α, κ, 0) y
  have hA : MemLp A 2 η := hInt.1
  have hB : Integrable B η := hInt.2
  have hD : MemLp D 2 η := hA.add (memLp_const _)
  have hD₂ : Integrable (fun x => (D x) ^ 2) η := by
    simp only [pow_two]
    change Integrable (D * D) η
    exact hD.integrable_mul hD
  have hp (x : StatePath Site H) :
      nativeGraphPathDensity Γ H.coe_nonneg x K T (α, κ, 0) = 1 :=
    nativeGraphPathDensity_baseline_eq_one Γ H.coe_nonneg hα hκ hT x
  have h₁ (x : StatePath Site H) :
      nativeGraphPathMixedScore Γ H.coe_nonneg x K T [(0, 0, 1)] (α, κ, 0) = -D x := by
    have hS := nativeProfile_quartic_slope_eq_neg_action G α κ hT x
    change nativeGraphActionSlope Γ H.coe_nonneg x K T (α, κ, 0) (0, 0, 1) = -A x at hS
    simp only [nativeGraphPathMixedScore, NativeMixedScorePoly.score, NativeMixedScorePoly.diff,
      NativeMixedScorePoly.eval, zero_add, one_mul, hS]
    dsimp only [D, Z₁]
    ring
  have R₁ : R [(0, 0, 1)] = -(∫ x, D x ∂η) := by
    change (∫ x, nativeGraphPathDensity Γ H.coe_nonneg x K T (α, κ, 0) *
      nativeGraphPathMixedScore Γ H.coe_nonneg x K T [(0, 0, 1)] (α, κ, 0) ∂η) = _
    simp only [hp, one_mul, h₁, integral_neg]
  have R₂ : R [(0, 0, 1), (0, 0, 1)] =
      (∫ x, D x ^ 2 ∂η)-2 * (∫ x, B x ∂η)-(Z₂-Z₁ ^ 2) := by
    change (∫ x, nativeGraphPathDensity Γ H.coe_nonneg x K T (α, κ, 0) *
      nativeGraphPathMixedScore Γ H.coe_nonneg x K T [(0, 0, 1), (0, 0, 1)] (α, κ, 0) ∂η) = _
    have h₂ (x : StatePath Site H) :
        nativeGraphPathDensity Γ H.coe_nonneg x K T (α, κ, 0) *
          nativeGraphPathMixedScore Γ H.coe_nonneg x K T [(0, 0, 1), (0, 0, 1)] (α, κ, 0) =
        D x ^ 2-2 * B x-(Z₂-Z₁ ^ 2) := by
      rw [hp, one_mul]
      exact native_spring_second_quartic_full_path_word G α κ hT x
    simp only [h₂]
    have I₀ : (∫ x, D x ^ 2-2 * B x-(Z₂-Z₁ ^ 2) ∂η) =
        (∫ x, D x ^ 2-2 * B x ∂η)-∫ _ : StatePath Site H, Z₂-Z₁ ^ 2 ∂η :=
      integral_sub (hD₂.sub (hB.const_mul 2)) (integrable_const _)
    have I₁ : (∫ x, D x ^ 2-2 * B x ∂η) = (∫ x, D x ^ 2 ∂η)-∫ x, 2 * B x ∂η :=
      integral_sub hD₂ (hB.const_mul 2)
    rw [I₀, I₁, integral_const_mul, integral_const, probReal_univ, one_smul]
  have hv : Var[A;η] = (∫ x, D x ^ 2 ∂η)-(∫ x, D x ∂η) ^ 2 := by
    calc
      _ = cov[A, A;η] := (covariance_self hA.aemeasurable).symm
      _ = cov[D, D;η] := by
        change cov[A, A;η] = cov[fun x => A x + Z₁, fun x => A x + Z₁;η]
        rw [covariance_add_const_left (hA.integrable (by simp)),
          covariance_add_const_right (hA.integrable (by simp))]
      _ = _ := by rw [covariance_eq_sub hD hD]; simp only [Pi.mul_apply, pow_two]
  change (R [(0, 0, 1), (0, 0, 1)]-R [(0, 0, 1)] ^ 2)/2 = _
  rw [R₂, R₁, hv]
  ring

end C173.SpringBridge
