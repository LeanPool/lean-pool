/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Interface

/-! # Local Borel representatives of form elements -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {U V : Set X} {f g : X → ℝ}

/-- Near each point of `U`, extending the restriction of `f` by zero is measurable. -/
def BorelNear (U : Set X) (f : X → ℝ) : Prop :=
  ∀ x ∈ U, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ Measurable (V.indicator f)

omit [OpensMeasurableSpace X] [SecondCountableTopology X] in
lemma BorelNear.of_measurable (a : Measurable f) : BorelNear U f :=
  fun _ _ => ⟨univ,isOpen_univ,mem_univ _,by simpa⟩

omit [OpensMeasurableSpace X] [SecondCountableTopology X] in
lemma BorelNear.of_open (o : IsOpen U) (a : Measurable (U.indicator f)) : BorelNear U f :=
  fun _ hx => ⟨U,o,hx,a⟩

lemma BorelNear.indicator (a : BorelNear U f) (o : IsOpen U) : Measurable (U.indicator f) := by
  choose V b c d using fun x : U => a x x.property
  obtain ⟨S,j,e⟩ := TopologicalSpace.isOpen_iUnion_countable V b
  intro T hT
  have i : (U.indicator f) ⁻¹' T ∩ U =
      ⋃ x ∈ S, (V x).indicator f ⁻¹' T ∩ V x ∩ U := by
    ext y
    simp only [mem_inter_iff,mem_preimage,mem_iUnion]
    constructor
    · rintro ⟨hy,h⟩
      have l : y ∈ ⋃ x ∈ S, V x := by rw [e]; exact mem_iUnion.mpr ⟨⟨y,h⟩,c _⟩
      obtain ⟨x,hx,k⟩ := mem_iUnion₂.mp l
      rw [indicator_of_mem h] at hy
      exact ⟨x,hx,⟨by rwa [indicator_of_mem k],k⟩,h⟩
    rintro ⟨x,_,⟨hy,k⟩,h⟩
    rw [indicator_of_mem k] at hy
    exact ⟨by rwa [indicator_of_mem h],h⟩
  have t : MeasurableSet ((U.indicator f) ⁻¹' T ∩ U) := by
    rw [i]
    exact MeasurableSet.biUnion j fun x _ =>
      (((d x) hT).inter (b x).measurableSet).inter o.measurableSet
  rw [← inter_union_compl ((U.indicator f) ⁻¹' T) U]
  apply t.union
  convert (measurable_const (a := (0:ℝ)) hT).inter o.measurableSet.compl using 1
  ext x
  by_cases hx : x ∈ U <;> simp [hx]

lemma BorelNear.measurable (a : BorelNear univ f) : Measurable f := by
  simpa using a.indicator isOpen_univ

omit [SecondCountableTopology X] in
lemma BorelNear.linear (a : BorelNear U f) (b : BorelNear U g) (r s : ℝ) :
    BorelNear U (fun x => r * f x + s * g x) := by
  intro x hx
  obtain ⟨V,o,i,j⟩ := a x hx
  obtain ⟨W,k,l,m⟩ := b x hx
  refine ⟨V ∩ W,o.inter k,⟨i,l⟩,?_⟩
  convert (((measurable_const (a := r)).mul j).add ((measurable_const (a := s)).mul m)).indicator
    (o.inter k).measurableSet using 1
  ext y
  by_cases h : y ∈ V ∩ W
  · simp [h.1,h.2]
  rw [indicator_of_notMem h,indicator_of_notMem h]

end
end LiYau
