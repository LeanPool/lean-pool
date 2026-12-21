/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Blow.Full
public import LeanPool.LiYau.Lie.GroupGrowth
public import LeanPool.LiYau.Lie.LargeCover
public import LeanPool.LiYau.Group.GlobalDoubling
public import LeanPool.LiYau.Lie.GroupGradient

/-! # Global Li–Yau and H.-Q. Li estimates on connected solvable Lie groups of polynomial growth -/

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



open Rotation

theorem modified_doubling {U Y : Submodule ℝ E} {R : E →L[ℝ] E →L[ℝ] E} {N : ℕ}
    (m : Modification (adjointDerivative I X) R U Y)
    (s : ∀ v ∈ U, ∀ w ∈ U, adjointDerivative I X v w ∈ U)
    (nil : Blow.tower (shadow (adjointDerivative I X) R) (N + 1) = ⊥) :
    let : MetricSpace X := h.generates.metric
    ∃ c ≥ 1, ∀ r > 0, VolumeBound μ r c := by
  have b := h.generates.control
  obtain ⟨R₀,p,c,hc,Dbl⟩ := h.doubling μ
  intro
  have a : ControlDistance V := b
  let : IsIsometricSMul X X := a.isometric
  let : CompleteSpace X := complete_left X
  let : ProperSpace X := (dirichlet μ V).intrinsic_proper _
    ((identify μ V).intrinsic (dirichlet μ V) a.metric)
  obtain ⟨W⟩ := Blow.weights (shadow (adjointDerivative I X) R) N
  obtain ⟨F,ρ,C,H⟩ := Blow.atlas W a m rfl nil s
  obtain ⟨B,e⟩ := H.volume a μ
  exact global_doubling e p hc Dbl

variable [LieAlgebra.IsSolvable (GroupLieAlgebra I X)]

theorem solvable_doubling :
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
  obtain ⟨U,R,m,s,l⟩ := nilshadow t
  obtain ⟨W⟩ := Blow.weights (shadow (adjointDerivative I X) R) (Module.finrank ℝ E)
  obtain ⟨F,ρ,C,H⟩ := Blow.atlas W a m rfl (Blow.tower_nil (m.nil _ rfl t l)) s
  obtain ⟨B,e⟩ := H.volume a μ
  exact global_doubling e p hc Dbl

theorem solvable_estimates :
    let : MetricSpace X := h.generates.metric
    PolynomialGrowth μ 1 → ∃ a δ, 0 < a ∧ 1 ≤ δ ∧ Estimates μ V a 0 δ := by
  have b := h.generates.control
  have j := h.solvable_doubling μ
  intro _ p
  obtain ⟨c,q,w⟩ := j p
  have a : ControlDistance V := b
  exact ⟨_,_,localGroupA_pos q,localGroupDelta_one q,a.estimates_zero q w⟩

theorem solvable_gradient :
    let : MetricSpace X := h.generates.metric
    PolynomialGrowth μ 1 → ∃ C ≥ (1:ℝ), GradientEstimate μ V (fun _ => C) :=
  fun p => h.gradient_global μ (h.solvable_doubling μ p)

theorem solvable_iff :
    let : MetricSpace X := h.generates.metric
    (PolynomialGrowth μ 1 ↔ ∃ a δ, 0 < a ∧ 1 ≤ δ ∧ KernelEstimate μ V a 0 δ) ∧
    (PolynomialGrowth μ 1 ↔ ∃ a δ, 0 < a ∧ 1 ≤ δ ∧ WeakEstimate μ V a 0 δ) := by
  have k := h.solvable_doubling μ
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
