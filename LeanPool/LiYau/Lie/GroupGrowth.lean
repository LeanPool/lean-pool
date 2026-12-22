/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.GroupTheorem

/-! # Weak and kernel estimates with identical constants and the group entropy bound -/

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

theorem weak_iff :
    let : MetricSpace X := h.generates.metric
    ∀ a b δ, 0 < a → 0 ≤ b → 0 < δ →
      (KernelEstimate μ V a b δ ↔ WeakEstimate μ V a b δ) := by
  have b := h.generates.control
  obtain ⟨r,p,c,q,d⟩ := h.doubling μ
  intro
  have a : ControlDistance V := b
  exact fun _ _ _ => a.weak_iff q d p

/-- Part (c) of thm:Lie-groups, also for weak estimates. -/
theorem entropy :
    let : MetricSpace X := h.generates.metric
    ∀ a b δ, 0 < a → 0 ≤ b → 0 < δ →
      (KernelEstimate μ V a b δ ∨ WeakEstimate μ V a b δ) →
      0 ≤ entropyRate μ 1 ∧ (entropyRate μ 1)^2 ≤ b := by
  have k := h.generates.control
  have l := h.weak_iff μ
  intro _ a b δ p q i j
  have m : ControlDistance V := k
  exact m.entropy p q i (j.elim id (l a b δ p q i).mpr)

theorem scale_iff :
    let : MetricSpace X := h.generates.metric
    ((∃ c ≥ 1, ∀ r > 0, VolumeBound μ r c) ↔
      ∃ a δ, 0 < a ∧ 1 ≤ δ ∧ KernelEstimate μ V a 0 δ) ∧
    ((∃ c ≥ 1, ∀ r > 0, VolumeBound μ r c) ↔
      ∃ a δ, 0 < a ∧ 1 ≤ δ ∧ WeakEstimate μ V a 0 δ) := by
  have b := h.generates.control
  obtain ⟨r,p,c,q,d⟩ := h.doubling μ
  intro
  have a : ControlDistance V := b
  exact ⟨a.doubling_iff μ,a.weak_scale_iff q d p⟩

theorem polynomial :
    let : MetricSpace X := h.generates.metric
    ∀ a δ, 0 < a → 0 < δ → (KernelEstimate μ V a 0 δ ∨ WeakEstimate μ V a 0 δ) →
      PolynomialGrowth μ 1 := by
  have k := h.generates.control
  have l := h.weak_iff μ
  intro _ a δ p i j
  have m : ControlDistance V := k
  exact m.polynomial p i (j.elim id (l a 0 δ p le_rfl i).mpr)

theorem power_at_infinity :
    let : MetricSpace X := h.generates.metric
    ∀ D, PowerVolume μ atTop D → ∃ a δ, 0 < a ∧ 1 ≤ δ ∧ Estimates μ V a 0 δ := by
  have b := h.generates.control
  obtain ⟨d,k⟩ := h.power μ
  intro
  have a : ControlDistance V := b
  exact fun _ => a.power_volume k

end Hormander
end Horizontal
end
end LiYau
