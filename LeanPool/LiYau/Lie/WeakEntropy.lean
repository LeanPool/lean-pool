/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.WeakGrowth

/-! # Volume entropy obstructions for positive weak solutions on a generated group -/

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
variable {R c : ℝ} (A : ControlDistance V)
include A




theorem ControlDistance.weak_entropy {a b δ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 < δ)
    (k : ∃ p, (dirichlet μ V).Kernel p) (l : WeakEstimate μ V a b δ) :
    0 ≤ entropyRate μ 1 ∧ (entropyRate μ 1)^2 ≤ b :=
  A.entropy ha hb hd ((A.weak_kernel ha hb hd).mpr ⟨k,l⟩)

theorem ControlDistance.weak_scale_iff (hc : 1 ≤ c) (Dbl : VolumeBound μ R c) (p : 0 < R) :
    (∃ C ≥ 1, ∀ r > 0, VolumeBound μ r C) ↔
      ∃ a δ, 0 < a ∧ 1 ≤ δ ∧ WeakEstimate μ V a 0 δ := by
  obtain ⟨k,_⟩ := (A.weak_local μ).mp ⟨R,p,c,hc,Dbl⟩
  rw [A.weak_global μ,and_iff_right k]

omit A
variable [PreconnectedSpace X] (h : Generates V)
include h

theorem Generates.entropy (μ : Measure X) [μ.IsHaarMeasure] :
    let : MetricSpace X := h.metric
    ∀ a b δ, 0 < a → 0 ≤ b → 0 < δ →
      (KernelEstimate μ V a b δ ∨ ((∃ p, (dirichlet μ V).Kernel p) ∧ WeakEstimate μ V a b δ)) →
      0 ≤ entropyRate μ 1 ∧ (entropyRate μ 1)^2 ≤ b := by
  have l := h.control
  intro
  have k : ControlDistance V := l
  intro a b δ ha hb hd i
  exact k.entropy ha hb hd (i.elim id (k.weak_kernel ha hb hd).mpr)

theorem Generates.polynomial (μ : Measure X) [μ.IsHaarMeasure] :
    let : MetricSpace X := h.metric
    ∀ a δ, 0 < a → 0 < δ → KernelEstimate μ V a 0 δ → PolynomialGrowth μ 1 := by
  have l := h.control
  intro
  have k : ControlDistance V := l
  exact fun _ _ => k.polynomial

end Horizontal
end
end LiYau
