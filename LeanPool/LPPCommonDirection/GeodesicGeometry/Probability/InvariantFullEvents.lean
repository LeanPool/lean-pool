/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Process.ShiftTopology
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Measurable invariant cores of process events

Intersecting all lattice-shift preimages of a measurable full event gives a measurable invariant
event of full measure. This helper supplies invariant events as required in Theorem A.4 of
arXiv:1908.09040v3.
-/

@[expose] public section

open MeasureTheory LPP.Busemann LPPDifferentiability

namespace LPP.GeodesicGeometry

/-- Intersect all lattice-shift preimages of an event. This helper supports the
invariant events in Theorem A.4 of arXiv:1908.09040v3. -/
def processShiftInvariantCore (A : Set ProcessSample) : Set ProcessSample :=
  ⋂ z : Lattice, (processShift z) ⁻¹' A

/-- The invariant core is measurable by countability of the lattice; this is
a measurability helper for the invariant events in
Theorem A.4 of arXiv:1908.09040v3. -/
theorem measurableSet_processShiftInvariantCore (A : Set ProcessSample)
    (hA : MeasurableSet A) : MeasurableSet (processShiftInvariantCore A) := by
  classical
  change MeasurableSet (⋂ z : Lattice, (processShift z) ⁻¹' A)
  exact MeasurableSet.iInter fun z => hA.preimage (measurable_processShift z)

/-- The zero shift places the invariant core inside the original event; this
is a containment helper for the invariant events in
Theorem A.4 of arXiv:1908.09040v3. -/
theorem processShiftInvariantCore_subset (A : Set ProcessSample) :
    processShiftInvariantCore A ⊆ A := by
  intro s hs
  simp only [processShiftInvariantCore, Set.mem_iInter, Set.mem_preimage] at hs
  have hzero := hs 0
  simpa only [processShift_zero] using hzero

/-- The lattice group law makes the invariant core unchanged by every shift;
this is an invariance helper for the events in Theorem A.4
of arXiv:1908.09040v3. -/
theorem processShiftInvariantCore_shift_iff (A : Set ProcessSample)
    (w : Lattice) (s : ProcessSample) :
    processShift w s ∈ processShiftInvariantCore A ↔
      s ∈ processShiftInvariantCore A := by
  simp only [processShiftInvariantCore, Set.mem_iInter, Set.mem_preimage]
  constructor
  · intro hs z
    have hz := hs (z - w)
    rw [← processShift_add] at hz
    simpa only [sub_add_cancel] using hz
  · intro hs z
    have hz := hs (z + w)
    rw [processShift_add] at hz
    exact hz

/-- If an event has probability one and every process shift preserves the
measure, its invariant core also has probability one. This is the full-measure
helper for the invariant events in Theorem A.4 of arXiv:1908.09040v3. -/
theorem measure_processShiftInvariantCore_eq_one
    (P : Measure ProcessSample) [IsProbabilityMeasure P]
    (A : Set ProcessSample) (hAmeas : MeasurableSet A) (hA : P A = 1)
    (hShift : ∀ z : Lattice, MeasurePreserving (processShift z) P P) :
    P (processShiftInvariantCore A) = 1 := by
  -- Express the original probability-one event as an almost-everywhere fact.
  have hAae : ∀ᵐ s ∂P, s ∈ A :=
    (mem_ae_iff_prob_eq_one hAmeas).mpr hA
  -- Countability and measure preservation make every shifted event hold together almost surely.
  have hCoreAe : ∀ᵐ s ∂P, s ∈ processShiftInvariantCore A := by
    simp only [processShiftInvariantCore, Set.mem_iInter, Set.mem_preimage]
    apply ae_all_iff.mpr
    intro z
    exact (hShift z).quasiMeasurePreserving.ae hAae
  -- Measurability converts the almost-everywhere statement back to probability one.
  exact (mem_ae_iff_prob_eq_one
    (measurableSet_processShiftInvariantCore A hAmeas)).mp hCoreAe

end LPP.GeodesicGeometry
