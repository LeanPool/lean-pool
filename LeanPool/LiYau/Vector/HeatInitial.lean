/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.RowTest
public import LeanPool.LiYau.Form.GeneratorFlow

/-! # Uniform convergence of heat averages for smooth compact data -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] {V : ι → Field I X} {A : ι → X → ℝ}
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] [μ.IsOpenPosMeasure]
  {f : X → ℝ} {r : ℝ}
open FormData.IsDirichlet
variable (B : ∀ i, Adjoint μ (V i) (A i))
  {p : ℝ → X → X → ℝ} (K : (dirichlet μ V (adjointsOf B)).Kernel p)
  [I.Boundaryless] {s t : ℝ}
local notation "H₂" => Lp ℝ 2 μ
local notation "D₁" => (dirichlet μ V (adjointsOf B))
local notation "d₁" => (dominant (adjointsOf B))
variable {T : ℝ} {u : ℝ → X → ℝ} {v : ℝ → Lp ℝ 2 μ}
local notation "L" => Ioo (0:ℝ) T
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "J" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (I.prod I)
variable {w : ℝ → X → ℝ} {x : X}
include B K

omit [I.Boundaryless] in
theorem heat_initial (c : CMDiff ∞ f) (k : HasCompactSupport f) :
    ∃ C : ℝ, 0 < C ∧ ∀ t > 0, ∀ x, |(∫ y, p t x y * f y ∂μ) - f x| ≤ C * t := by
  have a := generator V A B c k
  have b : HasCompactSupport (laplace V A f) :=
    HasCompactSupport.of_support_subset_isCompact k.isCompact fun _ i =>
      by_contra fun j => i (laplace_off V A j)
  obtain ⟨C,m⟩ := b.exists_bound_of_continuous (laplace_continuous B c)
  have l := c.continuous.memLp_of_hasCompactSupport (μ:=μ) (p:=2) k
  refine ⟨max C 1,by positivity,fun t j x => ?_⟩
  have h : ∀ᵐ z ∂μ, |(∫ y, p t z y * f y ∂μ) - f z| ≤ max C 1 * t := by
    filter_upwards [K.laplacian_ftc a j] with z hz
    rw [hz,sub_sub_cancel,← Real.norm_eq_abs]
    have r := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=fun s => ∫ y, p s z y * laplace V A f y ∂μ) (a:=0) (b:=t) (C:=max C 1)
    rw [sub_zero,abs_of_pos j] at r
    apply r
    intro s hs
    rw [uIoc_of_le j.le] at hs
    exact K.pair_bound (laplace_mem V A B c k)
      (fun y => (m y).trans (le_max_left _ _)) hs.1 z
  exact closure_minimal Subset.rfl (isClosed_le
    ((K.pair_continuous j l.coeFn_toLp).sub c.continuous).abs continuous_const)
      (Measure.dense_of_ae h x)

end
end LiYau.VectorForm
