/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorAdditiveLift
public import Mathlib.Analysis.Normed.Group.AddCircle

/-! # The actual Haar/native-Brownian selector circle

The selector is not supplied as an invariant process. It is constructed
from normalized Haar start and the native scalar Brownian path law.
-/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set TopologicalSpace
open scoped NNReal

namespace C201.AppendixB.Selector

instance selectorPeriod_pos : Fact (0 < (1 : ℝ)) :=
  ⟨zero_lt_one⟩

scoped instance scalarPath_second : SecondCountableTopology ScalarBrownianPath :=
  (Topology.IsInducing.subtypeVal (t := {g : C(ℝ≥0, ℝ) | g 0 = 0})).secondCountableTopology

/-- Defines the additive selector circle as the reals modulo one. -/
abbrev SelectorCircle :=
  AddCircle (1 : ℝ)
/-- Pairs the selector position with its scalar Brownian path. -/
abbrev SelectorState :=
  SelectorCircle × ScalarBrownianPath

/-- Chooses the entire compact selector circle to normalize Haar measure. -/
def selectorPositiveCompacts : PositiveCompacts SelectorCircle :=
  ⟨⟨univ, isCompact_univ⟩, by simp⟩

/-- Gives normalized additive Haar measure on the selector circle. -/
def selectorHaar : Measure SelectorCircle :=
  addHaarMeasure selectorPositiveCompacts

instance selectorHaar_probability : IsProbabilityMeasure selectorHaar :=
  ⟨by
    unfold selectorHaar
    exact addHaarMeasure_self (K₀ := selectorPositiveCompacts)⟩

instance selectorHaar_leftInvariant : selectorHaar.IsAddLeftInvariant := by
  unfold selectorHaar
  infer_instance

/-- Positive gamma is only needed for ellipticity, not stationarity. -/
def selectorQuotient (gamma : ℝ) : ℝ →+ SelectorCircle
    where
  toFun r := (Real.sqrt (2 * gamma) * r : ℝ)
  map_zero' := by simp
  map_add' r s := by simp [mul_add]

theorem selectorQuotient_continuous (gamma : ℝ) : Continuous (selectorQuotient gamma) :=
  (AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id)

/-- Advances the circle position by scaled Brownian displacement and shifts the noise. -/
def selectorFlow (gamma : ℝ) : Flow ℝ≥0 SelectorState :=
  halfLinePhysicalFlow (selectorQuotient gamma) (selectorQuotient_continuous gamma)

/-- Pairs a Haar selector position with an independent scalar Brownian path. -/
def selectorLaw : Measure SelectorState :=
  selectorHaar.prod nativeScalarBrownianPathLaw

instance selectorLaw_probability : IsProbabilityMeasure selectorLaw := by
  unfold selectorLaw
  infer_instance

/-- Literal selector position with its original unmodified Brownian path. -/
@[simp]
theorem selectorFlow_position (gamma : ℝ) (t : ℝ≥0) (p : SelectorState) :
    (selectorFlow gamma t p).1 =
      p.1 + ((Real.sqrt (2 * gamma) * p.2.1 t : ℝ) : SelectorCircle) :=
  rfl

theorem measurePreserving_selectorFlow (gamma : ℝ) (s : ℝ≥0) :
    MeasurePreserving (selectorFlow gamma s) selectorLaw selectorLaw := by
  let f (w : ScalarBrownianPath) := selectorQuotient gamma (w.1 s)
  have hf : Measurable f :=
    (selectorQuotient_continuous gamma).measurable.comp
      ((ContinuousMap.measurable_eval s).comp measurable_subtype_coe)
  have ht :=
    measurePreserving_independentHaarTranslate selectorHaar nativeScalarBrownianPathLaw hf
  have hw := measurePreserving_basedBrownianShift nativeScalarBrownianPathLaw_isPreBrownian s
  have hs :
    MeasurePreserving (Prod.map id (halfLineIncrementShift s)) selectorLaw selectorLaw := by
    refine ⟨measurable_id.prodMap hw.measurable, ?_⟩
    rw [selectorLaw, ← Measure.map_prod_map _ _ measurable_id hw.measurable, Measure.map_id,
      hw.map_eq]
  exact hs.comp ht

/-- A genuine continuous circle coefficient induces an actual rate along
the entire retained selector state. -/
def selectorRate (a : C(SelectorCircle, ℝ)) : C(SelectorState, ℝ) :=
  a.comp ⟨Prod.fst, continuous_fst⟩

variable {ι κ E T : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace T] [AddCommGroup T] [IsTopologicalAddGroup T]

/-- Integrates a component's selector rate along the flow with its assigned weight. -/
def selectorClock (gamma : ℝ) (a : ι → C(SelectorCircle, ℝ)) (ha : ∀ i s, 0 ≤ a i s)
    (w : ι → ℝ≥0) : ι → ℝ≥0 → SelectorState → ℝ≥0 := fun i =>
  weightedOccupationClock (selectorFlow gamma) (selectorRate (a i)) (fun p => ha i p.1) (w i)

theorem selectorClock_continuous (gamma : ℝ) (a : ι → C(SelectorCircle, ℝ))
    (ha : ∀ i s, 0 ≤ a i s) (w : ι → ℝ≥0) (i : ι) :
    Continuous (Function.uncurry (selectorClock gamma a ha w i)) :=
  (weightedOccupationClock_continuous (selectorFlow gamma) (selectorRate (a i))
        (fun p => ha i p.1)).comp
    (continuous_const.prodMk continuous_id)

@[simp]
theorem selectorClock_zero (gamma : ℝ) (a : ι → C(SelectorCircle, ℝ)) (ha : ∀ i s, 0 ≤ a i s)
    (w : ι → ℝ≥0) (i : ι) (p : SelectorState) : selectorClock gamma a ha w i 0 p = 0 :=
  weightedOccupationClock_zero _ _ _ _ _

theorem selectorClock_add (gamma : ℝ) (a : ι → C(SelectorCircle, ℝ)) (ha : ∀ i s, 0 ≤ a i s)
    (w : ι → ℝ≥0) (i : ι) (s t : ℝ≥0) (p : SelectorState) :
    selectorClock gamma a ha w i (t + s) p =
      selectorClock gamma a ha w i s p +
        selectorClock gamma a ha w i t (selectorFlow gamma s p) :=
  weightedOccupationClock_add _ _ _ _ _ _ _

variable [Fintype ι] [Fintype κ]

/-- The finite mixture's operational torus process, constructed from the
native selector and native independent Brownian blocks. -/
def selectorOperationalFlow (gamma : ℝ) (a : ι → C(SelectorCircle, ℝ)) (ha : ∀ i s, 0 ≤ a i s)
    (w : ι → ℝ≥0) (J : ι → E) (σ : ι → κ → E) (q : E →+ T) (hq : Continuous q) :
    Flow ℝ≥0 (T × (SelectorState × BlockNoise ι κ)) :=
  clockedTorusFlow (selectorFlow gamma) (selectorClock gamma a ha w)
    (selectorClock_continuous gamma a ha w) (selectorClock_zero gamma a ha w)
    (selectorClock_add gamma a ha w) J σ q hq

variable [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]

/-- This law is defined before and independently of every weight. -/
def selectorOperationalLaw (η : Measure T) : Measure (T × (SelectorState × BlockNoise ι κ)) :=
  η.prod (selectorLaw.prod blockNoiseLaw)

theorem measurePreserving_selectorOperationalFlow (gamma : ℝ) (a : ι → C(SelectorCircle, ℝ))
    (ha : ∀ i s, 0 ≤ a i s) (w : ι → ℝ≥0) (J : ι → E) (σ : ι → κ → E) (q : E →+ T)
    (hq : Continuous q) (η : Measure T) [IsProbabilityMeasure η] [η.IsAddRightInvariant]
    (s : ℝ≥0) :
    MeasurePreserving (selectorOperationalFlow gamma a ha w J σ q hq s)
      (selectorOperationalLaw (ι := ι) (κ := κ) η) (selectorOperationalLaw η) :=
  measurePreserving_clockedTorusFlow _ _ _ _ _ _ _ _ _ η selectorLaw
    (measurePreserving_selectorFlow gamma) s

end C201.AppendixB.Selector
