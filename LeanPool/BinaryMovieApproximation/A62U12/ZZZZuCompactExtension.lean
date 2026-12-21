/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZsStationarySkeleton
public import Mathlib.Probability.ProductMeasure

/-! Extension on a finite alphabet for a completely arbitrary (in
particular, uncountable and two-sided) index set. Tychonoff compactness
forces an empty decreasing sequence of cylinders to be eventually empty.
Only the evaluation sigma-algebra is used for the law. -/

@[expose] public section
noncomputable section

namespace A62U12.Path
open MeasureTheory Set Filter
open scoped ENNReal Topology
variable {I S : Type*} [Finite S] [MeasurableSpace S]
theorem finite_state_extension (P : (i : Finset I) → Measure (i → S)) [∀ i,
    IsProbabilityMeasure (P i)]
    (h : IsProjectiveMeasureFamily (α := fun _ : I => S) P) :
    ∃ μ : Measure (I→S),IsProbabilityMeasure μ ∧ IsProjectiveLimit (α:=fun _ :
      I => S) μ P ∧ ∀ ν,IsProjectiveLimit (α:=fun _ : I => S) ν P→ν=μ := by
  classical
  let : TopologicalSpace S := ⊥
  let : DiscreteTopology S := ⟨rfl⟩
  have closed (B : Set (I→S)) (hB : B∈measurableCylinders fun _ : I => S) : IsClosed B := by
    obtain ⟨i,E,_,rfl⟩ := (mem_measurableCylinders _).1 hB
    exact (isClosed_discrete E).preimage (Finset.continuous_restrict i)
  let C := projectiveFamilyContent h
  have ss : C.IsSigmaSubadditive := by
    apply isSigmaSubadditive_of_addContent_iUnion_eq_tsum isSetRing_measurableCylinders
    intro f hf hu hd
    apply addContent_iUnion_eq_sum_of_tendsto_zero isSetRing_measurableCylinders C
      (fun s _ => projectiveFamilyContent_ne_top h) _ hf hu hd
    intro B hB anti empty
    have ex : ∃ n,B n=∅ := by
      by_contra! neg
      have ne := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed B
        (fun i => anti (Nat.le_succ i)) neg
        ((closed _ (hB 0)).isCompact) (fun i => closed _ (hB i))
      simp [empty] at ne
    obtain ⟨n,hn⟩ := ex
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with j hj
    have e : B j=∅ := subset_empty_iff.mp (hn ▸ anti hj)
    simp [e]
  let μ := C.measure isSetSemiring_measurableCylinders generateFrom_measurableCylinders.ge ss
  have lim : IsProjectiveLimit (α:=fun _ : I => S) μ P := by
    intro i; ext E mE
    rw [Measure.map_apply (Finset.measurable_restrict i) mE]
    change C.measure _ _ ss (MeasureTheory.cylinder i E)=_
    rw [AddContent.measure_eq]
    rotate_left
    · exact generateFrom_measurableCylinders.symm
    · exact cylinder_mem_measurableCylinders _ _ mE
    exact projectiveFamilyContent_cylinder h mE
  have mass : IsProbabilityMeasure μ := by
    constructor
    have e := congrArg (fun m : Measure ((∅ : Finset I) → S) => m univ) (lim ∅)
    simpa [Measure.map_apply (Finset.measurable_restrict _) MeasurableSet.univ] using e
  exact ⟨μ,mass,lim,fun ν hν => (lim.unique hν).symm⟩
end A62U12.Path
