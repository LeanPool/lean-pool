/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Probability.Distributions.SetBernoulli

/-! # Bernoulli configurations on a subtype and its ambient set -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace AhlbergHoffman.Strict.Percolation

/-- Restricting a random set to a subtype is measurable coordinate by coordinate. -/
theorem measurable_subtype_preimage {ι : Type*} (E : Set ι) :
    Measurable (fun S => Subtype.val ⁻¹' S : Set ι → Set E) :=
  measurable_set_iff.2 fun i => measurable_set_mem (i : ι)

/-- Restricting Bernoulli configurations to the active coordinates gives independent
Bernoulli coordinates on the subtype. -/
theorem setBernoulli_map_subtype_preimage {ι : Type*} (E : Set ι) (p : unitInterval) :
    (setBernoulli E p).map (fun S => Subtype.val ⁻¹' S : Set ι → Set E) =
      setBernoulli (Set.univ : Set E) p := by
  have hcomm : (fun S => Subtype.val ⁻¹' S : Set ι → Set E) ∘
      (fun χ : ι → Prop => {i | χ i}) =
      (fun χ : E → Prop => {i | χ i}) ∘ E.domRestrict := rfl
  rw [setBernoulli_eq_map, setBernoulli_eq_map,
    Measure.map_map (measurable_subtype_preimage E) measurable_setOfPred, hcomm,
    ← Measure.map_map measurable_setOfPred (by fun_prop), Measure.infinitePi_map_restrict']
  congr 2
  funext i
  simp only [i.property, Set.mem_univ]

/-- Extending a set of subtype elements to the ambient type is measurable. -/
theorem measurable_subtype_image {ι : Type*} (E : Set ι) :
    Measurable (fun S : Set E => Subtype.val '' S) := by
  classical
  refine measurable_set_iff.2 fun i => ?_
  by_cases hi : i ∈ E
  · have heq : (fun S : Set E => i ∈ Subtype.val '' S) =
        fun S => (⟨i, hi⟩ : E) ∈ S := by
      funext S
      apply propext
      constructor
      · rintro ⟨j, hj, hji⟩
        have heq : j = ⟨i, hi⟩ := Subtype.ext hji
        simpa only [heq] using hj
      · intro h
        exact ⟨⟨i, hi⟩, h, rfl⟩
    rw [heq]
    exact measurable_set_mem _
  · have heq : (fun S : Set E => i ∈ Subtype.val '' S) = fun _ => False := by
      funext S
      exact propext (by simp [hi])
    rw [heq]
    exact measurable_const

/-- Extending Bernoulli configurations on a subtype closes every inactive coordinate,
exactly giving the ambient Bernoulli law. -/
theorem setBernoulli_map_subtype_image {ι : Type*} [Countable ι]
    (E : Set ι) (p : unitInterval) :
    (setBernoulli (Set.univ : Set E) p).map (fun S => Subtype.val '' S) =
      setBernoulli E p := by
  rw [← setBernoulli_map_subtype_preimage E p,
    Measure.map_map (measurable_subtype_image E) (measurable_subtype_preimage E)]
  calc
    (setBernoulli E p).map ((fun S : Set E => Subtype.val '' S) ∘
      (fun S : Set ι => Subtype.val ⁻¹' S)) = (setBernoulli E p).map id := by
        apply Measure.map_congr
        filter_upwards [setBernoulli_ae_subset (u := E) (p := p)] with S hS
        apply Set.image_preimage_eq_of_subset
        intro i hi
        exact ⟨⟨i, hS hi⟩, rfl⟩
    _ = setBernoulli E p := Measure.map_id

end AhlbergHoffman.Strict.Percolation
