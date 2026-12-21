/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! Transport of independent sigma-algebras along a law-preserving map. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws

/-- Pulling back both sigma-algebras along a measure-preserving map
preserves independence, as used in [BI-4.2] and `b419`. -/
theorem indep_comap_measurePreserving
    {Ω Ω' : Type*} {m₁ m₂ mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} {f : Ω' → Ω}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hf : MeasurePreserving f Q P)
    (hi : Indep m₁ m₂ P) :
    Indep (m₁.comap f) (m₂.comap f) Q := by
  -- Pull back measurable events and evaluate their probabilities in the original law.
  rw [Indep_iff] at hi ⊢
  rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
  rw [← Set.preimage_inter, hf.measure_preimage ((hm₁ _ hs).inter (hm₂ _ ht)).nullMeasurableSet,
    hf.measure_preimage (hm₁ _ hs).nullMeasurableSet, hf.measure_preimage (hm₂ _
      ht).nullMeasurableSet]
  exact hi s t hs ht

end PathLaws
