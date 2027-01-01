/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.DualSpace
public import LeanPool.LiYau.Lie.GradedLY

/-! # Heat estimates in the canonical dual metric from horizontal reachability -/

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
variable (G : Grading V κ) (h : Reachable V)
include h G

theorem Grading.geometry (μ : Measure X) [μ.IsHaarMeasure] :
    let Q := G.dimension
    let : MetricSpace X := h.metric G
    IsIsometricSMul X X ∧ HorizontalMetric V ∧ CompleteSpace X ∧ ProperSpace X ∧
      GeodesicSpace X ∧ μ.IsMulRightInvariant ∧ ∀ r > 0, VolumeBound μ r (2^Q) := by
  have i := h.isometric G
  have l := h.horizontal G
  have v := G.volume μ
  let T := G.T
  have b := G.first
  have c := G.smooth
  have d := G.inverse
  intro Q mX
  have bb : Scales V T.toMulEquiv 2 := b
  let : IsIsometricSMul X X := i
  let : CompleteSpace X := complete_left X
  have m := (identify μ V).intrinsic (dirichlet μ V) l
  have q : ∀ x, dist (T x) 1 = 2 * dist x 1 := by
    intro x
    have y : dist (T x) (T 1) = 2 * dist x 1 := Scales.distance bb c d (by norm_num) l x 1
    rwa [map_one] at y
  have t := fun r (_ : 0 < r) => dilation_doubling q v r
  exact ⟨i,l,inferInstance,(dirichlet μ V).intrinsic_proper _ m,
    (dirichlet μ V).intrinsic_geodesic _ m,
    right_of_doubling ((dirichlet μ V).intrinsic_ball_finite _ m 1) t,t⟩

theorem Grading.reachable_kernel (μ : Measure X) [μ.IsHaarMeasure] :
    let Q := G.dimension
    let : MetricSpace X := h.metric G
    Estimates μ V (4 * dimensionC Q) 0 (dimensionDelta Q) := by
  have i := G.geometry h μ
  have v := G.volume μ
  let T := G.T
  have b := G.first
  have c := G.smooth
  have d := G.inverse
  have z := h.horizontal G
  intro Q mX
  have bb : Scales V T.toMulEquiv 2 := b
  let : IsIsometricSMul X X := i.1
  let : CompleteSpace X := i.2.2.1
  have m := (identify μ V).intrinsic (dirichlet μ V) z
  have q : ∀ x, dist (T x) 1 = 2 * dist x 1 := by
    intro x
    have y : dist (T x) (T 1) = 2 * dist x 1 := Scales.distance bb c d (by norm_num) z x 1
    rwa [map_one] at y
  obtain ⟨p,K,L⟩ := (identify μ V).kernel_dimension _ m q v
  have a := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=Q)
  refine ⟨⟨p,K,L⟩,(K.weak_LY_iff _ m (localGroupA_pos a) le_rfl
    (zero_lt_one.trans_le (localGroupDelta_one a))).mp L,fun _ _ s n _ j x => ?_⟩
  rw [zero_add]
  exact s.global_LY z n a i.2.2.2.2.2.2 j x

omit [MeasurableSpace X] [BorelSpace X] in
theorem Grading.reachable_local (o : IsOpen J) (p : IsOpen U)
    (c : ∀ s ∈ J, ∀ y ∈ U, ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ u.uncurry (s, y))
    (d : ∀ s ∈ J, ∀ y ∈ U, timeD u s y =
      ∑ i, horizontal (V i) (horizontal (V i) (u s)) y)
    {R : ℝ} (hR : 0 < R) (k : (Icc (t - R ^ 2) t ×ˢ {y | dual V y x
      ≤ R}) ⊆ J ×ˢ U) (n : ∀ z ∈ (Icc (t - R ^ 2) t ×ˢ {y | dual V y x ≤ R}), 0 < u z.1 z.2) :
    horizontalPair V (log ∘ u t) (log ∘ u t) x -
      dimensionDelta G.dimension * timeD (fun r => log ∘ u r) t x ≤
      dimensionC G.dimension / R^2 := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let μ := (Measure.haar : Measure X)
  have i := G.geometry h μ
  have v := G.volume μ
  let T := G.T
  have b := G.first
  have c₁ := G.smooth
  have d₁ := G.inverse
  have z := h.horizontal G
  let : MetricSpace X := h.metric G
  have bb : Scales V T.toMulEquiv 2 := b
  let : IsIsometricSMul X X := i.1
  have l : HorizontalMetric V := z
  have q : ∀ x, dist (T x) 1 = 2 * dist x 1 := by
    intro y
    have e : dist (T y) (T 1) = 2 * dist y 1 := bb.distance c₁ d₁ (by norm_num) l y 1
    rwa [map_one] at e
  let : μ.IsMulRightInvariant := i.2.2.2.2.2.1
  have e : Solution μ V J U u :=
    ⟨c,fun s j y w => (d s j y w).trans (laplace_eq_sum μ V (u s) y).symm⟩
  exact e.dimension_LY l o p q v hR k n

theorem Grading.reachable_gradient (μ : Measure X) [μ.IsHaarMeasure] :
    let Q := G.dimension
    let : MetricSpace X := h.metric G
    ∃ p, (dirichlet μ V).Kernel p ∧ ∀ t > 0, ∀ f : X → ℝ, CMDiff ∞ f →
      HasCompactSupport f → ∀ x, horizontalNorm V (fun z => ∫ y, p t z y * f y ∂μ) x ≤
        homogeneousCost Q * ∫ y, p t x y * horizontalNorm V f y ∂μ := by
  have i := G.geometry h μ
  have v := G.volume μ
  let T := G.T
  have b := G.first
  have c₁ := G.smooth
  have d₁ := G.inverse
  have z := h.horizontal G
  intro Q mX
  have bb : Scales V T.toMulEquiv 2 := b
  let : IsIsometricSMul X X := i.1
  have l : HorizontalMetric V := z
  have q : ∀ x, dist (T x) 1 = 2 * dist x 1 := by
    intro y
    have e : dist (T y) (T 1) = 2 * dist y 1 := bb.distance c₁ d₁ (by norm_num) l y 1
    rwa [map_one] at e
  exact dimension_gradient l μ q v

end Horizontal
end
end LiYau
