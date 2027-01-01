/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Grading

/-! # Li–Yau for the sum of squares with a single graded automorphism -/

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

namespace Grading
variable (G : Grading V κ) (A : ControlDistance V)
include G A

theorem solution (μ : Measure X) [μ.IsHaarMeasure]
    (c : ∀ s ∈ J, ∀ y ∈ U, ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ u.uncurry (s, y))
    (d : ∀ s ∈ J, ∀ y ∈ U, timeD u s y =
      ∑ i, horizontal (V i) (horizontal (V i) (u s)) y) :
    Solution μ V J U u := by
  have : μ.IsMulRightInvariant := G.unimodular A μ
  exact ⟨c,fun s i y j => (d s i y j).trans (laplace_eq_sum μ V (u s) y).symm⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem local_LY (o : IsOpen J) (p : IsOpen U)
    (c : ∀ s ∈ J, ∀ y ∈ U, ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ u.uncurry (s, y))
    (d : ∀ s ∈ J, ∀ y ∈ U, timeD u s y =
      ∑ i, horizontal (V i) (horizontal (V i) (u s)) y)
    {R : ℝ} (hR : 0 < R) (k : cyl t x R ⊆ J ×ˢ U) (n : ∀ z ∈ cyl t x R, 0 < u z.1 z.2) :
    horizontalPair V (log ∘ u t) (log ∘ u t) x -
      dimensionDelta G.dimension * timeD (fun r => log ∘ u r) t x ≤
      dimensionC G.dimension / R^2 := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : IsIsometricSMul X X := A.isometric
  exact (G.solution A Measure.haar c d).dimension_LY A.metric o p (G.scale A)
    (G.volume Measure.haar) hR k n

theorem gradient (μ : Measure X) [μ.IsHaarMeasure] :
    ∃ p, (dirichlet μ V).Kernel p ∧ ∀ t > 0, ∀ f : X → ℝ, CMDiff ∞ f →
      HasCompactSupport f → ∀ x, horizontalNorm V (fun z => ∫ y, p t z y * f y ∂μ) x ≤
        homogeneousCost G.dimension * ∫ y, p t x y * horizontalNorm V f y ∂μ := by
  let : IsIsometricSMul X X := A.isometric
  exact dimension_gradient A.metric μ (G.scale A) (G.volume μ)

omit A [I.Boundaryless] [IsTopologicalGroup X] [FiniteDimensional ℝ E]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [LieGroup I ∞ X] [Fintype ι] in
theorem constants :
    0 < dimensionC G.dimension ∧ 1 ≤ dimensionDelta G.dimension ∧
      1 ≤ homogeneousCost G.dimension := by
  have q := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=G.dimension)
  exact ⟨reverseCost_pos q _,localGroupDelta_one q,groupCost_one q⟩

end Grading
end Horizontal
end
end LiYau
