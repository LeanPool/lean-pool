/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Blow.General
public import LeanPool.LiYau.Lie.Solvable

/-! # Global Li–Yau and H.-Q. Li estimates on connected Lie groups of polynomial growth -/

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
variable [PreconnectedSpace X] (h : Hormander V) (μ : Measure X) [μ.IsHaarMeasure]
include h
namespace Hormander

local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
local instance : LieGroup I (minSmoothness ℝ 3) X := LieGroup.of_le (n:=∞) (by simp)
local notation "𝔤" => GroupLieAlgebra I X

theorem polynomial_doubling :
    let : MetricSpace X := h.generates.metric
    PolynomialGrowth μ 1 → ∃ c ≥ 1, ∀ r > 0, VolumeBound μ r c := by
  have k := h.polynomial_flag μ
  have b := h.generates.control
  obtain ⟨R₀,p,c,hc,Dbl⟩ := h.doubling μ
  intro _ j
  have a : ControlDistance V := b
  let : IsIsometricSMul X X := a.isometric
  let : CompleteSpace X := complete_left X
  let : ProperSpace X := (dirichlet μ V).intrinsic_proper _
    ((identify μ V).intrinsic (dirichlet μ V) a.metric)
  have t := k j
  obtain ⟨D,K,B,q,g,d⟩ := levi_section t
  have i : BallIntersection X := fun x y => (dirichlet μ V).intrinsic_balls _
    ((identify μ V).intrinsic (dirichlet μ V) a.metric) x y
  obtain ⟨B₀,e⟩ := Blow.section_volume d t a i μ
  exact global_doubling e p hc Dbl

theorem polynomial_estimates :
    let : MetricSpace X := h.generates.metric
    PolynomialGrowth μ 1 → ∃ a δ, 0 < a ∧ 1 ≤ δ ∧ Estimates μ V a 0 δ := by
  have b := h.generates.control
  have j := h.polynomial_doubling μ
  intro _ p
  obtain ⟨c,q,w⟩ := j p
  have a : ControlDistance V := b
  exact ⟨_,_,localGroupA_pos q,localGroupDelta_one q,a.estimates_zero q w⟩

theorem polynomial_gradient :
    let : MetricSpace X := h.generates.metric
    PolynomialGrowth μ 1 → ∃ C ≥ (1:ℝ), GradientEstimate μ V (fun _ => C) :=
  fun p => h.gradient_global μ (h.polynomial_doubling μ p)

theorem polynomial_iff :
    let : MetricSpace X := h.generates.metric
    (PolynomialGrowth μ 1 ↔ ∃ a δ, 0 < a ∧ 1 ≤ δ ∧ KernelEstimate μ V a 0 δ) ∧
    (PolynomialGrowth μ 1 ↔ ∃ a δ, 0 < a ∧ 1 ≤ δ ∧ WeakEstimate μ V a 0 δ) := by
  have k := h.polynomial_doubling μ
  have s := h.scale_iff μ
  have g := h.polynomial μ
  intro
  refine ⟨⟨fun p => s.1.mp (k p),?_⟩,⟨fun p => s.2.mp (k p),?_⟩⟩
  · rintro ⟨a,δ,j,d,e⟩
    exact g a δ j (by linarith) (.inl e)
  · rintro ⟨a,δ,j,d,e⟩
    exact g a δ j (by linarith) (.inr e)

end Hormander
end Horizontal
end
end LiYau
