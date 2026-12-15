/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Kullback–Leibler divergence under almost surely invertible maps

The data processing inequality `InformationTheory.klDiv_map_le` says that pushing two measures
forward by a measurable map can only decrease their Kullback–Leibler divergence. This file proves
the equality case for maps with a measurable left inverse almost everywhere, and the resulting
entropy identities for a map transporting one measure onto another (as a Girsanov transform
does).

## Main results

* `InformationTheory.klDiv_map_eq_of_ae_leftInverse`: `KL(Y_* μ ‖ Y_* ν) = KL(μ ‖ ν)` when `Y` has
  a measurable left inverse almost everywhere for both `μ` and `ν`. The domain and codomain
  may be different measurable spaces.
* `InformationTheory.klDiv_map_le_of_map_eq`: if a measurable self-map `Y` satisfies
  `ν.map Y = μ`, then `KL(Y_* μ ‖ μ) ≤ KL(μ ‖ ν)`, with equality (`klDiv_map_eq_of_map_eq`)
  when `Y` is almost surely left invertible.
-/

@[expose] public section

open MeasureTheory

namespace InformationTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

section Invertible

variable {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Equality case of the data processing inequality: if `Y` has a measurable left inverse `Z`
almost everywhere for both `μ` and `ν`, then `KL(Y_* μ ‖ Y_* ν) = KL(μ ‖ ν)`. -/
theorem klDiv_map_eq_of_ae_leftInverse {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {Y : Ω → Ω'} {Z : Ω' → Ω} (hY : Measurable Y) (hZ : Measurable Z)
    (hμ : ∀ᵐ ω ∂μ, Z (Y ω) = ω) (hν : ∀ᵐ ω ∂ν, Z (Y ω) = ω) :
    klDiv (μ.map Y) (ν.map Y) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν hY) ?_
  have h {m : Measure Ω} (hm : ∀ᵐ ω ∂m, Z (Y ω) = ω) : (m.map Y).map Z = m := by
    rw [Measure.map_map hZ hY, Measure.map_congr (f := Z ∘ Y) (g := id) hm, Measure.map_id]
  simpa only [h hμ, h hν] using klDiv_map_le (μ.map Y) (ν.map Y) hZ

variable {Y Z : Ω → Ω}

/-- Abstract form of the entropy inequality for a map `Y` which transports a measure `ν` onto the
reference measure `μ` (as a Girsanov transform does): `KL(Y_* μ ‖ μ) ≤ KL(μ ‖ ν)`. -/
theorem klDiv_map_le_of_map_eq (hY : Measurable Y) (h : ν.map Y = μ) :
    klDiv (μ.map Y) μ ≤ klDiv μ ν := by
  subst h
  exact klDiv_map_le _ ν hY

/-- Equality case of `klDiv_map_le_of_map_eq`: if `Y` is almost surely left invertible (for `μ`
and `ν`), then `KL(Y_* μ ‖ μ) = KL(μ ‖ ν)`. -/
theorem klDiv_map_eq_of_map_eq (hY : Measurable Y) (hZ : Measurable Z) (h : ν.map Y = μ)
    (hμ : ∀ᵐ ω ∂μ, Z (Y ω) = ω) (hν : ∀ᵐ ω ∂ν, Z (Y ω) = ω) :
    klDiv (μ.map Y) μ = klDiv μ ν := by
  nth_rewrite 2 [← h]
  exact klDiv_map_eq_of_ae_leftInverse hY hZ hμ hν

end Invertible

end InformationTheory
