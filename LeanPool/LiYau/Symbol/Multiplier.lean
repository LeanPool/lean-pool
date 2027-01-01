/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Product

/-! # Smooth compact multipliers are bounded for the graph norm -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable [MeasurableSpace X] {μ : Measure X}
variable {A} [BorelSpace X] [IsFiniteMeasureOnCompacts μ]
namespace Test
variable (u v : A.Test μ)

theorem graph_integrable :
    Integrable (fun x => u.val x ^ 2 + A.pair u.val u.val x) μ := by
  simp_rw [sq]
  exact ((u.smooth.continuous.mul u.smooth.continuous).integrable_of_hasCompactSupport
    u.compact.mul_right).add (u.integrable u)

theorem product_bound : ∃ C : ℝ, ∀ v : A.Test μ, ‖u.product v‖ ≤ C * ‖v‖ := by
  obtain ⟨B,h⟩ := u.compact.exists_bound_of_continuous u.smooth.continuous
  obtain ⟨M,j⟩ := (A.pair_support _ u.compact).exists_bound_of_continuous
    (A.pair_continuous u.smooth u.smooth)
  let C := 2 * B^2 + 2 * |M|
  have p : 0 ≤ C := by unfold C; positivity
  refine ⟨√C,fun w => le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow,Real.sq_sqrt p,norm_sq,w.norm_sq,← integral_const_mul]
  apply integral_mono (graph_integrable _) ((graph_integrable w).const_mul C)
  intro x
  have b : u.val x ^ 2 ≤ B ^ 2 := sq_le_sq.mpr ((h x).trans (le_abs_self B))
  have a : A.pair u.val u.val x ≤ |M| :=
    (le_abs_self _).trans ((j x).trans (le_abs_self M))
  simp only [product_val,Pi.mul_apply,mul_pow,C]
  have z := A.pair_product u.smooth w.smooth x
  have y := A.pair_nonneg w.val x
  linarith only [z, mul_le_mul_of_nonneg_right b y,
    mul_le_mul_of_nonneg_right b (sq_nonneg (w.val x)),
    mul_le_mul_of_nonneg_right a (sq_nonneg (w.val x)),mul_nonneg (abs_nonneg M) y,
    mul_nonneg (sq_nonneg B) (sq_nonneg (w.val x))]

open UniformSpace

theorem multiplier :
    ∃ T : A.Space μ →L[ℝ] A.Space μ, ∀ v : A.Test μ, T v = u.product v := by
  obtain ⟨C,j⟩ := u.product_bound
  let L : A.Test μ →L[ℝ] A.Space μ :=
    Completion.toComplL.comp (u.product.mkContinuous C j)
  exact ⟨L.extend Completion.toComplL,fun w =>
    L.extend_eq (e:=Completion.toComplL) Completion.denseRange_coe
      (Completion.isUniformInducing_coe _) w⟩

end Test
end DiffusionSymbol
end
end LiYau
