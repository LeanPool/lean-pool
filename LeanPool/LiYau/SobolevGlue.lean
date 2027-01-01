/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.SobolevLocal
public import LeanPool.LiYau.Vector.Bump

/-! # Gluing local smooth functions across exceptional sets -/

@[expose] public section

open Set MeasureTheory TemperedDistribution Filter Topology
open scoped ContDiff SchwartzMap
namespace LiYau.Regularity
noncomputable section
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ν : Measure X} [ν.IsAddHaarMeasure] {U : Set X} {u : X → ℝ}
  {e : E ≃L[ℝ] X}
local notation "μ" => (volume : Measure E)

open scoped Manifold

theorem glue (o : IsOpen U)
    (l : ∀ x ∈ U, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∃ g : X → ℝ, ContDiff ℝ ∞ g ∧ u =ᵐ[ν.restrict V] g) :
    ∃ g : X → ℝ, u =ᵐ[ν.restrict U] g ∧ ∀ x ∈ U, ContDiffAt ℝ ∞ g x := by
  classical
  choose V p j g d a using fun x : U => l x x.property
  let f := fun x => if h : x ∈ U then g ⟨x,h⟩ x else 0
  have eq (x : U) : EqOn f (g x) (U ∩ V x) := by
    intro y i
    let z : U := ⟨y,i.1⟩
    have m : g z =ᵐ[ν.restrict (V z ∩ V x)] g x :=
      EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left (a z).symm :
        g z =ᵐ[ν.restrict (V z ∩ V x)] u)
        (ae_restrict_of_ae_restrict_of_subset inter_subset_right (a x))
    rw [show f y = g z y from dite_eq_left i.1]
    exact Measure.eqOn_of_ae_eq m (d z).continuous.continuousOn (d x).continuous.continuousOn
      (by rw [((p z).inter (p x)).interior_eq]; exact subset_closure) ⟨j z,i.2⟩
  refine ⟨f,?_,?_⟩
  · obtain ⟨J,c,b⟩ := TopologicalSpace.isOpen_iUnion_countable V p
    have r : U ⊆ ⋃ x ∈ J, V x := by
      rw [b]
      exact fun x i => mem_iUnion.mpr ⟨⟨x,i⟩,j ⟨x,i⟩⟩
    rw [Filter.EventuallyEq,ae_restrict_iff' o.measurableSet]
    have h : ∀ᵐ y ∂ν, ∀ x ∈ J, y ∈ V x → u y = g x y := by
      apply (ae_ball_iff c).mpr
      exact fun x _ => (ae_restrict_iff' (p x).measurableSet).mp (a x)
    filter_upwards [h] with y m i
    obtain ⟨x,k,t⟩ := mem_iUnion₂.mp (r i)
    exact (m x k t).trans (eq x ⟨i,t⟩).symm
  intro x i
  let z : U := ⟨x,i⟩
  exact (d z).contDiffAt.congr_of_eventuallyEq
    (((o.inter (p z)).eventually_mem ⟨i,j z⟩).mono fun _ m => eq z m)

theorem local_rep (ν : Measure X) [ν.IsAddHaarMeasure] (o : IsOpen U)
    (a : ∀ s, LocalOrder e s U u) {x : X} (i : x ∈ U) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∃ g : X → ℝ, ContDiff ℝ ∞ g ∧ u =ᵐ[ν.restrict V] g := by
  obtain ⟨φ,c,k,j,_,m⟩ := VectorForm.bump 𝓘(ℝ,X) (isCompact_singleton (x := x)) o
    (singleton_subset_iff.mpr i)
  obtain ⟨g,d,q⟩ := cutoff_smooth ν a (contMDiff_iff_contDiff.mp c) k j
  obtain ⟨V,b,p,t⟩ := mem_nhds_iff.mp (m x rfl)
  refine ⟨V,p,t,g,d,?_⟩
  filter_upwards [ae_restrict_mem p.measurableSet,ae_restrict_of_ae q] with y l h
  simpa [show φ y = 1 from b l] using h

end
end LiYau.Regularity
