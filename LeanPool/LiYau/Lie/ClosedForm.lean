/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Clamp
public import LeanPool.LiYau.Lie.Density
public import LeanPool.LiYau.Lie.Uniform

/-! # The regular strongly local Dirichlet form of a finite family of Lie derivatives -/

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

theorem markov [IsFiniteMeasureOnCompacts μ] (a : Space μ V) :
    ∃ b : Space μ V, (∀ᵐ x ∂μ, (form μ V).j b x = min 1 (max 0 ((form μ V).j a x))) ∧
      (form μ V).energy b b ≤ (form μ V).energy a a := by
  obtain ⟨u, inCore, tends⟩ := seq a
  exact (form μ V).markov_of_core graph_norm tends (fun n => core_contract (u n) (inCore n))

variable [I.Boundaryless] [IsTopologicalGroup X] [FiniteDimensional ℝ E]
  [LocallyCompactSpace X] [SecondCountableTopology X]

/-- No spanning, bracket generation, metric identity, or volume bound is needed here. -/
theorem dirichlet (μ : Measure X) [μ.IsHaarMeasure] (V : ι → GroupLieAlgebra I X) :
    (form μ V).IsDirichlet := by
  refine ⟨injective μ V,dense μ V,?_,?_,graph_norm,markov,?_,?_,
    fun _ o _ t _ r e => local_energy o t r e⟩
  · intro a b
    rw [energy,energy]
    exact Finset.sum_congr rfl fun _ _ => real_inner_comm _ _
  · intro a
    rw [energy_self]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · apply (identify μ V).dense.mono
    rintro a ⟨f,c,k,r⟩
    exact ⟨f,c.continuous,k,r⟩
  · intro f c k ε p
    obtain ⟨a,g,d,l,r,s⟩ := uniform μ V c k p
    exact ⟨a,g,d.continuous,l,r,s⟩

end Horizontal
end
end LiYau
