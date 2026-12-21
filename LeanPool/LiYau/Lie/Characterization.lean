/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.SmoothIff

/-! # The Lie group theorem with polynomial growth and arbitrary positive time coefficient -/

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
variable {J : Set ℝ} {U W : Set X} {u : ℝ → X → ℝ} {t : ℝ}
open FormData.IsDirichlet FormData.IsDirichlet.Kernel FormData.IsDirichlet.HorizontalForm

variable [PreconnectedSpace X] (h : Hormander V) (μ : Measure X) [μ.IsHaarMeasure]
include h
namespace Hormander

theorem smooth_polynomial_iff :
    let : MetricSpace X := h.generates.metric
    PolynomialGrowth μ 1 ↔ ∃ a δ, 0 < a ∧ 1 ≤ δ ∧ SmoothEstimate μ V a 0 δ := by
  have e := h.smooth_iff μ
  have g := h.polynomial_iff μ
  intro
  rw [g.1]
  exact exists_congr fun a => exists_congr fun δ =>
    and_congr_right fun i => and_congr_right fun j => e a 0 δ i le_rfl (by linarith)

/-- A positive coefficient suffices for necessity. In each sufficient direction we
can choose the coefficient at least one, simultaneously for all three estimates. -/
theorem characterization :
    let : MetricSpace X := h.generates.metric
    (PolynomialGrowth μ 1 ↔ ∃ a δ, 0 < a ∧ 1 ≤ δ ∧ Estimates μ V a 0 δ) ∧
    (PolynomialGrowth μ 1 ↔ ∃ a δ, 0 < a ∧ 0 < δ ∧ KernelEstimate μ V a 0 δ) ∧
    (PolynomialGrowth μ 1 ↔ ∃ a δ, 0 < a ∧ 0 < δ ∧ WeakEstimate μ V a 0 δ) ∧
    (PolynomialGrowth μ 1 ↔ ∃ a δ, 0 < a ∧ 0 < δ ∧ SmoothEstimate μ V a 0 δ) := by
  have e := h.smooth_iff μ
  have k := h.polynomial_estimates μ
  have g := h.polynomial μ
  intro
  refine ⟨⟨k,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨a,δ,i,j,l⟩
    exact g a δ i (by linarith) (.inl l.1)
  · intro l
    obtain ⟨a,δ,i,j,m⟩ := k l
    exact ⟨a,δ,i,by linarith,m.1⟩
  · rintro ⟨a,δ,i,j,l⟩
    exact g a δ i j (.inl l)
  · intro l
    obtain ⟨a,δ,i,j,m⟩ := k l
    exact ⟨a,δ,i,by linarith,m.2.1⟩
  · rintro ⟨a,δ,i,j,l⟩
    exact g a δ i j (.inr l)
  · intro l
    obtain ⟨a,δ,i,j,m⟩ := k l
    exact ⟨a,δ,i,by linarith,m.2.2⟩
  · rintro ⟨a,δ,i,j,l⟩
    exact g a δ i j (.inl ((e a 0 δ i le_rfl j).mpr l))

theorem smooth_entropy :
    let : MetricSpace X := h.generates.metric
    ∀ a b δ, 0 < a → 0 ≤ b → 0 < δ →
      SmoothEstimate μ V a b δ → 0 ≤ entropyRate μ 1 ∧ (entropyRate μ 1)^2 ≤ b := by
  have e := h.smooth_iff μ
  have g := h.entropy μ
  intro _ a b δ i j k l
  exact g a b δ i j k (.inl ((e a b δ i j k).mpr l))

end Hormander

end Horizontal
end
end LiYau
