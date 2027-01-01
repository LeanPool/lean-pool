/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Geometry.Manifold.SmoothApprox
public import LeanPool.LiYau.Vector.Clamp
public import LeanPool.LiYau.Vector.Density

/-! # The regular strongly local Dirichlet form of a finite family of smooth vector fields -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

theorem markov [IsFiniteMeasureOnCompacts μ] (a : Space μ V) :
    ∃ b : Space μ V, (∀ᵐ x ∂μ, (form μ V).j b x = min 1 (max 0 ((form μ V).j a x))) ∧
      (form μ V).energy b b ≤ (form μ V).energy a a := by
  obtain ⟨u, inCore, tends⟩ := seq a
  exact (form μ V).markov_of_core graph_norm tends (fun n => core_contract (u n) (inCore n))

variable [FiniteDimensional ℝ E]
  [LocallyCompactSpace X] [SecondCountableTopology X]

/-- No spanning, bracket generation, metric identity, or volume bound is needed here. -/
theorem dirichlet (μ : Measure X) [IsLocallyFiniteMeasure μ] (V : ι → Field I X)
  (D : HasAdjoints μ V) :
    (form μ V).IsDirichlet := by
  refine ⟨injective μ V D,dense μ V,?_,?_,graph_norm,markov,?_,?_,
    fun _ o _ t _ r e => local_energy D o t r e⟩
  · intro a b
    rw [energy,energy]
    exact Finset.sum_congr rfl fun _ _ => real_inner_comm _ _
  · intro a
    rw [energy_self]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · intro a
    obtain ⟨u,m,t⟩ := seq a
    apply mem_closure_of_tendsto t
    filter_upwards with n
    obtain ⟨f,c,k,r⟩ := m n
    exact ⟨f,c.continuous,k,r none⟩
  · intro f c k ε p
    obtain ⟨g,t,s⟩ := c.exists_contMDiff_approx I ⊤ (ε:=fun _ => ε) continuous_const (fun _ => p)
    have l : HasCompactSupport (g : X → ℝ) :=
      HasCompactSupport.of_support_subset_isCompact k.isCompact (s.trans subset_closure)
    obtain ⟨a,r⟩ := smooth_mem μ V g.contMDiff l
    exact ⟨a,g,g.contMDiff.continuous,l,r none,fun x => by simpa [Real.dist_eq] using t x⟩

end VectorForm
end
end LiYau
