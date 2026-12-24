/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.HeatCaloric

/-! # A quantitative diagonal lower bound from one bump function -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.Varying
open VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] {V : ι → VectorForm.Field I X} {A : ι → X → ℝ}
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
theorem heat_error (c : CMDiff ∞ f) (k : HasCompactSupport f)
    {C : ℝ} (m : ∀ y, ‖laplace V A f y‖ ≤ C) :
    ∀ t > 0, ∀ x, |(∫ y, p t x y * f y ∂μ) - f x| ≤ C * t := by
  have a := generator V A B c k
  have l := c.continuous.memLp_of_hasCompactSupport (μ:=μ) (p:=2) k
  intro t j x
  have h : ∀ᵐ z ∂μ, |(∫ y, p t z y * f y ∂μ) - f z| ≤ C * t := by
    filter_upwards [K.laplacian_ftc a j] with z hz
    rw [hz,sub_sub_cancel,← Real.norm_eq_abs]
    have r := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=fun s => ∫ y, p s z y * laplace V A f y ∂μ) (a:=0) (b:=t) (C:=C)
    rw [sub_zero,abs_of_pos j] at r
    apply r
    intro s hs
    rw [uIoc_of_le j.le] at hs
    exact K.pair_bound (laplace_mem V A B c k)
      m hs.1 z
  exact closure_minimal Subset.rfl (isClosed_le
    ((K.pair_continuous j l.coeFn_toLp).sub c.continuous).abs continuous_const)
      (Measure.dense_of_ae h x)


omit [I.Boundaryless] in
theorem diagonal_lower (c : CMDiff ∞ f) (k : HasCompactSupport f)
    {C : ℝ} (m : ∀ y, ‖laplace V A f y‖ ≤ C) (x : X) (e : f x = 1)
    (j : 0 < t) (l : C * t ≤ 1 / 2) :
    let a := c.continuous.memLp_of_hasCompactSupport (μ:=μ) (p:=2) k
    1/4 ≤ (‖a.toLp f‖^2 + 1) * p (t+t) x x := by
  intro a
  have g := heat_error B K c k m t j x
  rw [e,K.pair_eq j x a.coeFn_toLp] at g
  have q : 1/2 ≤ ‖a.toLp f‖ * ‖K.row t x‖ :=
    le_trans (by linarith [(abs_le.mp g).1]) (real_inner_le_norm _ _)
  rw [← K.row_inner j j,real_inner_self_eq_norm_sq,add_mul,← mul_pow]
  nlinarith [sq_nonneg ‖K.row t x‖]

end
end LiYau.Varying
