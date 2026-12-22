/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-! # Congruence and finite sampling for Poisson laws -/

@[expose] public section

namespace MeasureTheory.Measure

open TauCeti.Probability

variable {X : Type*} [MeasurableSpace X]

/-- Equal intensities give equal Poisson laws (the σ-finiteness instances may differ). -/
theorem poissonLaw_congr {Λ₁ Λ₂ : Measure X} [SigmaFinite Λ₁] [SigmaFinite Λ₂] (h : Λ₁ = Λ₂) :
    Λ₁.poissonLaw = Λ₂.poissonLaw := by
  subst h; rfl

/-- For a finite intensity, the countable construction and the finite sampling law agree. -/
theorem poissonLaw_eq_finitePoissonLawOf (Λ : Measure X) [IsFiniteMeasure Λ] :
    Λ.poissonLaw = Λ.finitePoissonLawOf := by
  have h : IsPoissonRandomMeasure Λ.finitePoissonLawOf id Λ :=
    isPoissonRandomMeasure_of_laplaceFunctional measurable_id
      fun _ hf => laplaceFunctional_finitePoissonLawOf Λ hf
  have := h.hasLaw_poissonLaw.map_eq
  rwa [Measure.map_id, eq_comm] at this

end MeasureTheory.Measure
