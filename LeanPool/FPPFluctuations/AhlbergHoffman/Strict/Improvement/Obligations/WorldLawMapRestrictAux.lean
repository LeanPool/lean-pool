/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World

/-!
# Auxiliary lemmas for `worldLaw_map_restrict`

Restricting a product law along an injection of the index sets gives the product law of the
restricted family
(`infinitePi_map_restrict_comp`); with the physical factor this is the statement for world laws
(`worldLaw_map_restrict_aux`).
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.Strict.Improvement

/-- Restricting an infinite product law along an injection `e : Λ → Λ'` of the index sets gives the
product law of
the family `μ ∘ e`. -/
theorem infinitePi_map_restrict_comp {Λ Λ' X : Type*} [MeasurableSpace X] (μ : Λ' → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (e : Λ → Λ') (he : Function.Injective e) :
    (Measure.infinitePi μ).map (fun (x : Λ' → X) (ℓ : Λ) => x (e ℓ)) =
      Measure.infinitePi (fun ℓ => μ (e ℓ)) := by
  classical
  have hmeas : Measurable (fun (x : Λ' → X) (ℓ : Λ) => x (e ℓ)) :=
    measurable_pi_iff.2 fun ℓ => measurable_pi_apply (e ℓ)
  refine Measure.eq_infinitePi (fun ℓ => μ (e ℓ)) fun s t ht => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  let t' : Λ' → Set X := Function.extend e t (fun _ => Set.univ)
  have ht' : ∀ j, MeasurableSet (t' j) := by
    intro j
    by_cases h : ∃ ℓ, e ℓ = j
    · obtain ⟨ℓ, rfl⟩ := h
      simpa [t', he.extend_apply] using ht ℓ
    · simp only [t', Function.extend_apply' _ _ _ h]
      exact MeasurableSet.univ
  have hpre : (fun (x : Λ' → X) (ℓ : Λ) => x (e ℓ)) ⁻¹' (↑s : Set Λ).pi t =
      (↑(s.image e) : Set Λ').pi t' := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro h j ⟨ℓ, hℓ, rfl⟩
      simpa [t', he.extend_apply] using h ℓ hℓ
    · intro h ℓ hℓ
      simpa [t', he.extend_apply] using h (e ℓ) ⟨ℓ, hℓ, rfl⟩
  rw [hpre, Measure.infinitePi_pi μ fun j _ => ht' j, Finset.prod_image fun a _ b _ h => he h]
  refine Finset.prod_congr rfl fun ℓ _ => ?_
  simp [t', he.extend_apply]

/-- The world law over a larger label set restricts to the world law over a smaller one. -/
theorem worldLaw_map_restrict_aux
    (P : Measure Config) [IsProbabilityMeasure P] (U : PrivateField) {Λ Λ' : Type}
    (e : Λ → Λ') (he : Function.Injective e) :
    letI := worldMeasurableSpace U Λ
    letI := worldMeasurableSpace U Λ'
    (worldLaw P U Λ').map (fun x : World U Λ' => ((x.1, fun ℓ => x.2 (e ℓ)) : World U Λ)) =
      worldLaw P U Λ := by
  let := U.sampleMeasurable
  let : ∀ i, IsProbabilityMeasure (U.law i) := U.probability
  have hmeas : Measurable (fun y : Λ' → LabelInput U => fun ℓ => y (e ℓ)) :=
    measurable_pi_iff.2 fun ℓ => measurable_pi_apply (e ℓ)
  have h1 := infinitePi_map_restrict_comp
    (fun _ : Λ' => (Measure.infinitePi U.law).prod P) e he
  have h2 := Measure.map_prod_map P (Measure.infinitePi fun _ : Λ' => (Measure.infinitePi
  U.law).prod P)
    (measurable_id : Measurable (id : Config → Config)) hmeas
  rw [Measure.map_id, h1] at h2
  exact h2.symm

end AhlbergHoffman.Strict.Improvement
