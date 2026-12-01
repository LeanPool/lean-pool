/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import Mathlib.MeasureTheory.Integral.Pi

/-!
# One coordinate of a product of probability measures

Let `μ i` (`i ∈ ι`, finite) be probability measures and `Measure.pi μ` their product.

* **Resampling a coordinate** (`MeasureTheory.measurePreserving_update_pi`): replacing the
  coordinate `i` of `x ∼ ∏ⱼ μⱼ` by an independent `y ∼ μᵢ` keeps the law, that is,
  `(x, y) ↦ Function.update x i y` maps `(∏ⱼ μⱼ) ⊗ μᵢ` to `∏ⱼ μⱼ`.
* **Fubini in one coordinate** (`MeasureTheory.integral_pi_eq_integral_update`): for `F`
  integrable against `∏ⱼ μⱼ`, `∫ F d∏ⱼ μⱼ = ∫ (∫ F(update x i y) dμᵢ(y)) d∏ⱼ μⱼ(x)`.

**Proof sketch.** The preimage of a box `∏ⱼ sⱼ` is `(∏ⱼ s'ⱼ) × sᵢ`, with `s'ᵢ = univ` and
`s'ⱼ = sⱼ` otherwise, of measure `∏_{j ≠ i} μⱼ(sⱼ) · μᵢ(sᵢ)`, and boxes determine the product
measure. Fubini's theorem on `(∏ⱼ μⱼ) ⊗ μᵢ` then gives the integral.
-/

@[expose] public section

open Set

namespace MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]

variable (μ) in
/-- **Resampling a coordinate**: `(x, y) ↦ Function.update x i y` is measure preserving from
`(∏ⱼ μⱼ) ⊗ μᵢ` to `∏ⱼ μⱼ`. -/
theorem measurePreserving_update_pi (i : ι) :
    MeasurePreserving (fun p : (∀ j, X j) × X i ↦ Function.update p.1 i p.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  refine ⟨measurable_update', (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  have e : (fun p : (∀ j, X j) × X i ↦ Function.update p.1 i p.2) ⁻¹' univ.pi s =
      univ.pi (Function.update s i univ) ×ˢ s i := by
    ext p
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    refine ⟨fun h ↦ ⟨fun j ↦ ?_, by simpa using h i⟩, fun h j ↦ ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · simp
      · simpa [Function.update_of_ne hj] using h j
    · rcases eq_or_ne j i with rfl | hj
      · simpa using h.2
      · simpa [Function.update_of_ne hj] using h.1 j
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs), e, Measure.prod_prod,
    Measure.pi_pi, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self, measure_univ,
    mul_one]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- **Fubini in one coordinate**: for `F` integrable against `∏ⱼ μⱼ`,
`∫ F d∏ⱼ μⱼ = ∫ (∫ F(update x i y) dμᵢ(y)) d∏ⱼ μⱼ(x)`. -/
theorem integral_pi_eq_integral_update {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (∀ j, X j) → E} (hF : Integrable F (Measure.pi μ)) (i : ι) :
    ∫ x, F x ∂Measure.pi μ = ∫ x, ∫ y, F (Function.update x i y) ∂μ i ∂Measure.pi μ := by
  have h := measurePreserving_update_pi μ i
  have e := integral_map (f := F) h.measurable.aemeasurable
    (by rw [h.map_eq]; exact hF.aestronglyMeasurable)
  rw [h.map_eq] at e
  exact e.trans (integral_prod _ ((h.integrable_comp hF.aestronglyMeasurable).2 hF))

end MeasureTheory
