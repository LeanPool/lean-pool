/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ChartRegularity

/-! # Pasting locally smooth representatives on any space-time open set -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
namespace LiYau.VectorForm
noncomputable section
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ν : Measure E} [ν.IsAddHaarMeasure] {e : OpenPartialHomeomorph X E} {ρ : E → ℝ}
variable [LocallyCompactSpace X] [SecondCountableTopology X]
  [IsLocallyFiniteMeasure μ]
local notation "τ" => (volume : Measure ℝ)
local notation "Ω" => (Measure.prod τ μ)
local notation "Λ" => (Measure.prod τ ν)
local notation "S₀" => (Set.prod (univ : Set ℝ) e.source)
local notation "T₀" => (Set.prod (univ : Set ℝ) e.target)
local notation "J" => 𝓘(ℝ,E)
local notation "S" => 𝓘(ℝ,ℝ)
local notation "P" => ModelWithCorners.prod S I
local notation "Q" => ModelWithCorners.prod S J
variable {ι : Type*} [Fintype ι] {V : ι → Field I X} {Y : ι → Field 𝓘(ℝ, E) E}
  {A : ι → X → ℝ} {w : ℝ → E → ℝ} {v u : ℝ → X → ℝ} {T : ℝ}



omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [LocallyCompactSpace X]
    [IsManifold I ∞ X] in
theorem open_glue [μ.IsOpenPosMeasure] {W : Set (ℝ × X)}
    (l : ∀ z ∈ W, ∃ U : Set (ℝ × X), IsOpen U ∧ z ∈ U ∧ U ⊆ W ∧ ∃ v : ℝ → X → ℝ,
      v.uncurry =ᵐ[(Ω).restrict U] u.uncurry ∧
      ∀ p ∈ U, ContMDiffAt P S ∞ v.uncurry p) :
    ∃ v : ℝ → X → ℝ, (∀ᵐ z ∂Ω, z ∈ W → v z.1 z.2 = u z.1 z.2) ∧
      ∀ z ∈ W, ContMDiffAt P S ∞ v.uncurry z := by
  classical
  choose D o j r g m c using fun z : W => l z.val z.property
  have C (x) : ContinuousOn (g x).uncurry (D x) :=
    fun z i => (c x z i).continuousAt.continuousWithinAt
  let v := fun t x => if h : (t,x) ∈ W then g ⟨(t,x),h⟩ t x else 0
  have e (x) : EqOn v.uncurry (g x).uncurry (D x) := by
    intro z b
    let y : W := ⟨z,r x b⟩
    have d : (g y).uncurry =ᵐ[(Ω).restrict (D y ∩ D x)] (g x).uncurry :=
      EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left (m y) :
        (g y).uncurry =ᵐ[(Ω).restrict (D y ∩ D x)] u.uncurry)
        (ae_restrict_of_ae_restrict_of_subset inter_subset_right (m x).symm)
    simp only [v,Function.uncurry_def,dite_eq_left (r x b)]
    exact Measure.eqOn_of_ae_eq d ((C _).mono inter_subset_left) ((C x).mono inter_subset_right)
      (by rw [((o y).inter (o x)).interior_eq]; exact subset_closure) ⟨j y,b⟩
  refine ⟨v,?_,?_⟩
  · obtain ⟨J',p,s⟩ := TopologicalSpace.isOpen_iUnion_countable D o
    have a : v.uncurry =ᵐ[(Ω).restrict (⋃ x ∈ J', D x)] u.uncurry := by
      apply (ae_restrict_biUnion_iff D p _).mpr
      intro x _
      filter_upwards [ae_restrict_mem (o x).measurableSet,m x] with z i k
      exact (e x i).trans k
    unfold Filter.EventuallyEq at a
    rw [s,ae_restrict_iff' (isOpen_iUnion o).measurableSet] at a
    exact a.mono fun z k b => k (mem_iUnion.mpr ⟨⟨z,b⟩,j _⟩)
  intro z b
  let y : W := ⟨z,b⟩
  exact (c y z (j y)).congr_of_eventuallyEq (((o y).eventually_mem (j y)).mono fun _ m => e y m)

end
end LiYau.VectorForm
