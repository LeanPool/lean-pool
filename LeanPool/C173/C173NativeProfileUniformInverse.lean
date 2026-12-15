/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileIFTChart
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Fixed-neighborhood inverse Lipschitz estimate for the same-spring score comparisons -/
@[expose] public section
noncomputable section

open Filter Set
open scoped NNReal Topology

namespace C173.Call47

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Uniform inverse Lipschitz bound for arbitrary competitors in one
fixed neighborhood, compared at the same original spring. The bound is
on the sum of trap and quartic coordinate errors, as required in
Appendix F. It does not assume that either point was constructed on a
smooth recovery curve. -/
theorem nativeRegularMatching_uniform_same_spring {f : NativeGraphParams → F}
    {D : NativeGraphParams →L[ℝ] F} {b : NativeGraphParams} (x y : F)
    (hf : ContDiffAt ℝ 5 f b) (hD : HasFDerivAt f D b)
    (hx : D (nativeGraphBasis 0) = x) (hy : D (nativeGraphBasis 2) = y)
    (hRank : ∀ a b : ℝ, a • x + b • y = 0 → a = 0 ∧ b = 0) :
    ∃ ε L : ℝ, 0 < ε ∧ 0 < L ∧
      ∀ a ∈ Metric.closedBall b ε, ∀ a' ∈ Metric.closedBall b ε, a.2.1 = a'.2.1 →
      |a.1-a'.1|+|a.2.2-a'.2.2| ≤
        L*‖nativeRegularReadout x y (f a)-nativeRegularReadout x y (f a')‖ := by
  let Φ := nativeRegularMatching x y f
  let DΦ := nativeRegularMatchingDeriv x y D
  let A := innerSL ℝ ((2 : ℝ) • x)
  let B := innerSL ℝ ((2 : ℝ) • y)
  have hI : Function.Injective DΦ := nativeRegularMatchingDeriv_injective hx hy hRank
  have hS : Function.Surjective DΦ :=
    (LinearMap.injective_iff_surjective (f := DΦ.toLinearMap)).1 hI
  let e : NativeGraphParams ≃L[ℝ] NativeGraphParams :=
    (LinearEquiv.ofBijective DΦ.toLinearMap ⟨hI, hS⟩).toContinuousLinearEquiv
  have hΦ : ContDiffAt ℝ 5 Φ b :=
    ((A.contDiff.contDiffAt.comp b hf).prodMk
      ((nativeGraphCoord 1).contDiff.contDiffAt.prodMk (B.contDiff.contDiffAt.comp b hf)))
  have hΦ' : HasFDerivAt Φ (e : NativeGraphParams →L[ℝ] NativeGraphParams) b :=
    (A.hasFDerivAt.comp b hD).prodMk ((nativeGraphCoord 1).hasFDerivAt.prodMk
      (B.hasFDerivAt.comp b hD))
  have hStr := hΦ.hasStrictFDerivAt hΦ' (by decide)
  obtain ⟨U, hb, hU, hApprox⟩ := hStr.approximates_deriv_on_open_nhds
  have hAnti := hApprox.antilipschitzWith
    (e.subsingleton_or_nnNorm_symm_pos.imp id
      (fun h ↦ NNReal.half_lt_self (inv_ne_zero h.ne')))
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hb)
  set K : ℝ≥0 := ((‖(e.symm : NativeGraphParams →L[ℝ] NativeGraphParams)‖₊⁻¹) -
    (‖(e.symm : NativeGraphParams →L[ℝ] NativeGraphParams)‖₊⁻¹ / 2))⁻¹
  refine ⟨r/2, 2 * (K : ℝ) + 1, by positivity, by positivity, ?_⟩
  intro a ha a' ha' hk
  have haU : a ∈ U := hrU ((Metric.mem_closedBall.1 ha).trans_lt (by linarith))
  have haU' : a' ∈ U := hrU ((Metric.mem_closedBall.1 ha').trans_lt (by linarith))
  have hDist : dist a a' ≤ (K : ℝ) * dist (Φ a) (Φ a') := hAnti.le_mul_dist ⟨a, haU⟩ ⟨a', haU'⟩
  have hA : |a.1-a'.1| ≤ dist a a' := by
    rw [← Real.dist_eq, Prod.dist_eq]
    exact le_max_left _ _
  have hB : |a.2.2-a'.2.2| ≤ dist a a' := by
    rw [← Real.dist_eq, Prod.dist_eq, Prod.dist_eq]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hEqDist : dist (Φ a) (Φ a') =
      ‖nativeRegularReadout x y (f a)-nativeRegularReadout x y (f a')‖ := by
    rw [← dist_eq_norm]
    simp only [Φ, nativeRegularMatching, Prod.dist_eq, hk, dist_self, max_eq_right dist_nonneg]
  have hK : (K : ℝ) ≤ (K : ℝ) + 1/2 := by linarith
  calc
    |a.1-a'.1|+|a.2.2-a'.2.2| ≤ 2 * dist a a' := by linarith
    _ ≤ 2 * ((K : ℝ) * dist (Φ a) (Φ a')) := mul_le_mul_of_nonneg_left hDist (by positivity)
    _ ≤ (2 * (K : ℝ) + 1)*‖nativeRegularReadout x y (f a)-nativeRegularReadout x y (f a')‖ := by
      rw [← hEqDist]
      nlinarith only [hK, mul_nonneg (show 0 ≤ (1/2 : ℝ) by norm_num) (dist_nonneg (x := Φ
        a) (y := Φ a'))]

end C173.Call47
