/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.LocalPower

/-! # Li–Yau on a connected group from bracket generation alone -/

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

theorem doubling :
    let : MetricSpace X := h.generates.metric
    ∃ R > 0, ∃ c ≥ 1, VolumeBound μ R c := by
  have b := h.generates.control
  have g := h.generates
  intro
  have a : Generates V := g
  exact Weighted.local_doubling μ a.hormander b

/-- Part (a) of thm:Lie-groups, including the weak-solution statement. -/
theorem estimates :
    let : MetricSpace X := h.generates.metric
    ∃ a b δ, 0 < a ∧ 0 ≤ b ∧ 1 ≤ δ ∧ Estimates μ V a b δ := by
  have b := h.generates.control
  have p := h.power μ
  intro
  have a : ControlDistance V := b
  obtain ⟨d,k⟩ := p
  exact a.small_volume k

theorem strip :
    ∃ a b δ : ℝ, 0 < a ∧ 0 ≤ b ∧ 1 ≤ δ ∧
      ∀ T : ℝ, ∀ u, Solution μ V (Ioo 0 T) univ u →
        (∀ r ∈ Ioo 0 T, ∀ x, 0 < u r x) →
        ∀ t ∈ Ioo 0 T, ∀ x, horizontalPair V (log ∘ u t) (log ∘ u t) x -
          δ * timeD (fun r => log ∘ u r) t x ≤ b + a/t := by
  obtain ⟨a,b,δ,p,q,j,_,_,l⟩ := h.estimates μ
  exact ⟨a,b,δ,p,q,j,l⟩

theorem local_cylinder :
    ∃ R₀ A δ : ℝ, 0 < R₀ ∧ 0 < A ∧ 1 ≤ δ ∧
      ∀ J U u, Solution μ V J U u → IsOpen J → IsOpen U →
      ∀ t x R, 0 < R → R ≤ R₀ →
      Icc (t-R^2) t ×ˢ {y | duration V y x ≤ R} ⊆ J ×ˢ U →
      (∀ z ∈ Icc (t-R^2) t ×ˢ {y | duration V y x ≤ R}, 0 < u z.1 z.2) →
      horizontalPair V (log ∘ u t) (log ∘ u t) x -
        δ * timeD (fun r => log ∘ u r) t x ≤ A / R^2 := by
  have b := h.generates.control
  obtain ⟨r,p,c,q,d⟩ := h.doubling μ
  let : MetricSpace X := h.generates.metric
  have a : ControlDistance V := b
  let : IsIsometricSMul X X := a.isometric
  refine ⟨r,localGroupA q / 4,localGroupDelta q,p,div_pos (localGroupA_pos q) (by norm_num),
    localGroupDelta_one q,?_⟩
  intro J U u s o k t x R l i z n
  have y : Solution μ V J U u := s
  exact y.local_LY a.metric o k q (fun w v m j => d w v m (j.trans i)) l z n

end Hormander
end Horizontal
end
end LiYau
