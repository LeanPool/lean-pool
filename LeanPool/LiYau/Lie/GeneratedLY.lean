/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Generation
public import LeanPool.LiYau.Lie.Reachable

/-! # Graded heat theorems from infinitesimal generation and a single dilation -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
namespace Horizontal
variable [I.Boundaryless] [IsTopologicalGroup X] [FiniteDimensional ℝ E]
  [LocallyCompactSpace X] [SecondCountableTopology X] [μ.IsHaarMeasure]
variable {J : Set ℝ} {U W K : Set X} {u : ℝ → X → ℝ} {t : ℝ}
open FormData.IsDirichlet FormData.IsDirichlet.Kernel FormData.IsDirichlet.HorizontalForm
variable {κ : Type*} [Fintype κ] {Q : ℕ}
variable (G : Grading V κ) [PreconnectedSpace X] (h : Generates V)
include h G


omit [MeasurableSpace X] [BorelSpace X] in
theorem Grading.generated_local (o : IsOpen J) (p : IsOpen U)
    (c : ∀ s ∈ J, ∀ y ∈ U, ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ u.uncurry (s, y))
    (d : ∀ s ∈ J, ∀ y ∈ U, timeD u s y =
      ∑ i, horizontal (V i) (horizontal (V i) (u s)) y)
    {R : ℝ} (hR : 0 < R) (k : (Icc (t - R ^ 2) t ×ˢ {y | duration V y x
      ≤ R}) ⊆ J ×ˢ U) (n : ∀ z ∈ (Icc (t - R ^ 2) t ×ˢ {y | duration V y x ≤ R}), 0 < u z.1 z.2) :
    horizontalPair V (log ∘ u t) (log ∘ u t) x -
      dimensionDelta G.dimension * timeD (fun r => log ∘ u r) t x ≤
      dimensionC G.dimension / R^2 := by
  have e : duration V = dual V := by
    funext y z
    exact (h.dual_duration y z).symm
  rw [e] at k n
  exact G.reachable_local h.reachable o p c d hR k n

theorem Grading.generated_kernel (μ : Measure X) [μ.IsHaarMeasure] :
    let Q := G.dimension
    let : MetricSpace X := h.metric
    Estimates μ V (4 * dimensionC Q) 0 (dimensionDelta Q) := by
  have a := h.control
  have b := G.first
  have c := G.smooth
  have d := G.inverse
  have v := G.volume μ
  let T := G.T
  intro Q mX
  have bb : Scales V T.toMulEquiv 2 := b
  have A : ControlDistance V := a
  apply A.dimension _ v
  intro x
  have i : dist (T x) (T 1) = 2 * dist x 1 := bb.distance c d (by norm_num) A.metric x 1
  rwa [map_one] at i

theorem Grading.generated_gradient (μ : Measure X) [μ.IsHaarMeasure] :
    let Q := G.dimension
    let : MetricSpace X := h.metric
    ∃ p, (dirichlet μ V).Kernel p ∧ ∀ t > 0, ∀ f : X → ℝ, CMDiff ∞ f →
      HasCompactSupport f → ∀ x, horizontalNorm V (fun z => ∫ y, p t z y * f y ∂μ) x ≤
        homogeneousCost Q * ∫ y, p t x y * horizontalNorm V f y ∂μ := by
  have a := h.control
  have b := G.first
  have c := G.smooth
  have d := G.inverse
  have v := G.volume μ
  let T := G.T
  intro Q mX
  have bb : Scales V T.toMulEquiv 2 := b
  have A : ControlDistance V := a
  let : IsIsometricSMul X X := A.isometric
  apply dimension_gradient A.metric μ _ v
  intro x
  have i : dist (T x) (T 1) = 2 * dist x 1 := bb.distance c d (by norm_num) A.metric x 1
  rwa [map_one] at i

end Horizontal
end
end LiYau
