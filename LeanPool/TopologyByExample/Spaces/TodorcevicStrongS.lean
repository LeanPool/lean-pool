/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.TodorcevicPart02
public import LeanPool.TopologyByExample.Theorems.BoundingScale
public import LeanPool.TopologyByExample.Theorems.FullNormalSeparable
public import LeanPool.TopologyByExample.Theorems.Metacompactness
public import LeanPool.TopologyByExample.Theorems.CountableChainCondition

/-!
# Todorčević's strong S-space under b = aleph one

Choose an actual strictly increasing unbounded omega-one scale from the
bounding-number hypothesis and apply the recursive meeting-set topology.
The carrier and topology are fixed definitions. Every result using the scale
explicitly retains the bounding-number hypothesis. All finite powers are
hereditarily separable and perfectly normal.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Cardinal

namespace TopologyByExample

namespace TodorcevicStrongS

/-- A fixed scale supplied by b = aleph one, with a total definition outside that hypothesis. -/
def chosenScale : OmegaOne → ℕ → ℕ :=
  if hb : CardinalCharacteristics.boundingNumber = aleph 1 then
    (CardinalCharacteristics.exists_omegaOne_bounding_scale hb).choose else fun _ _ ↦ 0

/-- Under its hypothesis the selected family is an actual strictly increasing unbounded scale. -/
theorem chosenScale_spec (hb : CardinalCharacteristics.boundingNumber = aleph 1) :
    (∀ a, StrictMono (chosenScale a)) ∧
      (∀ a b, a < b → ∀ᶠ n in atTop, chosenScale a n < chosenScale b n) ∧
        CardinalCharacteristics.IsUnbounded (range chosenScale) := by
  simp only [chosenScale, dite_eq_left hb]
  exact (CardinalCharacteristics.exists_omegaOne_bounding_scale hb).choose_spec

/-- CH supplies the exact bounding-number hypothesis used in the construction. -/
theorem boundingNumber_eq_aleph_one_of_ch (hCH : continuum.{0} = aleph 1) :
    CardinalCharacteristics.boundingNumber = aleph 1 :=
  (CardinalCharacteristics.bounding_dominating_eq_of_ch hCH).1.trans hCH

/-- The bounding number lies between aleph one and the continuum. -/
theorem boundingNumber_bounds : aleph 1 ≤ CardinalCharacteristics.boundingNumber ∧
    CardinalCharacteristics.boundingNumber ≤ continuum :=
  ⟨CardinalCharacteristics.aleph_one_le_boundingNumber,
    CardinalCharacteristics.boundingNumber_le_continuum⟩

end TodorcevicStrongS

/-- Todorčević's recursively defined strong S-space. -/
abbrev TodorcevicStrongSSpace :=
  TodorcevicStrongS.Space TodorcevicStrongS.chosenScale TodorcevicStrongS.chosenScale

namespace TodorcevicStrongSSpace

open TodorcevicStrongS

/-- The carrier has cardinality aleph one. -/
theorem cardinality : #TodorcevicStrongSSpace = aleph 1 := Space.cardinality _ _

/-- The carrier is uncountable. -/
theorem not_countable : ¬Countable TodorcevicStrongSSpace := _root_.not_countable

/-- Every point has a countable open neighbourhood. -/
theorem exists_countable_open_nhds (x : TodorcevicStrongSSpace) :
    ∃ U : Set TodorcevicStrongSSpace, U.Countable ∧ IsOpen U ∧ x ∈ U :=
  Space.exists_countable_open_nhds _ _ x

/-- The uncountable locally countable space is not Lindelöf. -/
theorem not_lindelofSpace : ¬LindelofSpace TodorcevicStrongSSpace := Space.not_lindelofSpace _ _

/-- The left-separated recursive basis makes the space scattered. -/
theorem scatteredSpace : ScatteredSpace TodorcevicStrongSSpace := Space.scatteredSpace _ _

/-- Every point has a countable neighbourhood basis. -/
theorem firstCountableTopology : FirstCountableTopology TodorcevicStrongSSpace := inferInstance

variable (hb : CardinalCharacteristics.boundingNumber = aleph 1)

include hb

/-- The injective scale separates points. -/
theorem t2Space : T2Space TodorcevicStrongSSpace :=
  Space.t2Space _ _ (injective_of_eventually_increasing _ (chosenScale_spec hb).2.1)

/-- The basic neighbourhoods are compact, giving local compactness. -/
theorem locallyCompactSpace : LocallyCompactSpace TodorcevicStrongSSpace :=
  Space.locallyCompactSpace _ _ (injective_of_eventually_increasing _ (chosenScale_spec hb).2.1)

/-- The compact basic neighbourhoods form a clopen basis. -/
theorem zeroDimensionalSpace : ZeroDimensionalSpace TodorcevicStrongSSpace :=
  Space.zeroDimensionalSpace _ _ (injective_of_eventually_increasing _ (chosenScale_spec hb).2.1)

/-- The original Baire scale gives a coarser metrizable topology. -/
theorem submetrizableSpace : SubmetrizableSpace TodorcevicStrongSSpace :=
  Space.submetrizableSpace _ _ (injective_of_eventually_increasing _ (chosenScale_spec hb).2.1)

/-- Every finite power is perfectly normal. -/
theorem perfectlyNormalSpace_finite_power (n : ℕ) :
    PerfectlyNormalSpace (Fin n → TodorcevicStrongSSpace) :=
  Space.perfectlyNormalSpace_finite_power _ (chosenScale_spec hb).1
    (chosenScale_spec hb).2.1 (chosenScale_spec hb).2.2

/-- Every subspace of every finite power is separable. -/
theorem separableSpace_finite_power_subtype (n : ℕ) (S : Set (Fin n → TodorcevicStrongSSpace)) :
    SeparableSpace S :=
  Space.separableSpace_finite_power_subtype _ (chosenScale_spec hb).1
    (chosenScale_spec hb).2.1 (chosenScale_spec hb).2.2 S

/-- The one-dimensional space is perfectly normal. -/
theorem perfectlyNormalSpace : PerfectlyNormalSpace TodorcevicStrongSSpace :=
  Space.perfectlyNormalSpace _ (chosenScale_spec hb).1
    (chosenScale_spec hb).2.1 (chosenScale_spec hb).2.2

/-- Every subspace is separable. -/
theorem separableSpace_subtype (S : Set TodorcevicStrongSSpace) : SeparableSpace S :=
  Space.separableSpace_subtype _ (chosenScale_spec hb).1
    (chosenScale_spec hb).2.1 (chosenScale_spec hb).2.2 S

/-- In particular the whole space is separable. -/
theorem separableSpace : SeparableSpace TodorcevicStrongSSpace := by
  let : SeparableSpace (Set.univ : Set TodorcevicStrongSSpace) := separableSpace_subtype hb _
  exact (Homeomorph.Set.univ TodorcevicStrongSSpace).surjective.denseRange.separableSpace
    (Homeomorph.Set.univ TodorcevicStrongSSpace).continuous

/-- Hereditary separability gives countable extent. -/
theorem countableExtent :
    ∀ S : Set TodorcevicStrongSSpace, ¬S.Countable → ∃ x, AccPt x (𝓟 S) :=
  Space.countableExtent _ (chosenScale_spec hb).1
    (chosenScale_spec hb).2.1 (chosenScale_spec hb).2.2

/-- Unboundedness of the continuous Baire code rules out pseudocompactness. -/
theorem not_pseudocompactSpace : ¬PseudocompactSpace TodorcevicStrongSSpace :=
  Space.not_pseudocompactSpace _ (chosenScale_spec hb).2.2

/-- Separable metacompact spaces would be Lindelöf. -/
theorem not_metacompactSpace : ¬MetacompactSpace TodorcevicStrongSSpace := by
  intro h
  let := separableSpace hb
  exact not_lindelofSpace lindelofSpace_of_separableSpace_of_metacompactSpace

/-- The uncountable separable space is not discrete. -/
theorem not_discreteTopology : ¬DiscreteTopology TodorcevicStrongSSpace := by
  intro h
  exact not_countable (separableSpace_iff_countable.1 (separableSpace hb))

/-- A point-star refinement would reduce every cover to countably many members. -/
theorem not_fullyT4Space : ¬FullyT4Space TodorcevicStrongSSpace := by
  intro h
  let := separableSpace hb
  exact not_lindelofSpace lindelofSpace_of_separableSpace_of_fullyT4Space

end TodorcevicStrongSSpace

end TopologyByExample
