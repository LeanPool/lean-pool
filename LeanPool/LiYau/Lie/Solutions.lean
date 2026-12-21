/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.LocalPath

/-! # Smooth differential solutions satisfy the form definition of local solution -/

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

/-- The ordinary smooth heat equation on an open rectangle. -/
def Solution (μ : Measure X) [μ.IsHaarMeasure] (V : ι → GroupLieAlgebra I X)
    (J : Set ℝ) (U : Set X) (u : ℝ → X → ℝ) : Prop :=
  (∀ s ∈ J, ∀ y ∈ U, ContMDiffAt (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞ u.uncurry (s,y)) ∧
  ∀ s ∈ J, ∀ y ∈ U, timeD u s y = laplace μ V (u s) y

theorem Solution.classical (h : Solution μ V J U u) (o : IsOpen J) (p : IsOpen U) :
    (form μ V).ClassicalOn J U u (timeD u) := by
  refine ⟨?_,fun _ w k l => caloric μ V o p w k l h.1 h.2⟩
  let a : ℕ → ℝ → X → ℝ := Nat.rec u (fun _ => timeD)
  have c (n) (t) (i : t ∈ J) (x) (j : x ∈ U) :
      ContMDiffAt (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞ (a n).uncurry (t,x) := by
    induction n with
    | zero => exact h.1 t i x j
    | succ n ih => exact timeD_smooth ih
  refine ⟨a,rfl,rfl,fun n => ⟨?_,fun t i x j => timeD_has (c n t i x j)⟩⟩
  rintro ⟨t,x⟩ ⟨i,j⟩
  exact (c n t i x j).continuousAt.continuousWithinAt

theorem Solution.localSol (h : Solution μ V J U u) (o : IsOpen J) (p : IsOpen U)
    {B : Set (ℝ × X)} (b : B ⊆ J ×ˢ U) :
    (form μ V).LocalSol B u (timeD u) :=
  ⟨J,U,o,p,b,h.classical o p⟩

end Horizontal
end
end LiYau
