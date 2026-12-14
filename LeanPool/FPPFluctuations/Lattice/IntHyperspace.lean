/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntHyperspace.Laws
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Sets.VietorisTopology
public import Mathlib.Topology.Order.Real
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.MetricSpace.Bounded

/-!
The space of nonempty compact sets in the one-point compactification of real triples,
with its Vietoris topology and scoped Borel measurable structure.
-/

public section

open MeasureTheory Set TopologicalSpace

namespace FPPLattice

private theorem int_secondCountable_onePoint_of_proper (X : Type*) [PseudoMetricSpace X]
    [SecondCountableTopology X] [ProperSpace X] (x₀ : X) :
    SecondCountableTopology (OnePoint X) := by
  let c : X → OnePoint X := (↑)
  let aroundInfinity : ℕ → Set (OnePoint X) := fun j => (c '' Metric.closedBall x₀ j)ᶜ
  let family : Set (Set (OnePoint X)) :=
    (fun s : Set X => c '' s) '' countableBasis X ∪ range aroundInfinity
  have hc : family.Countable :=
    ((countable_countableBasis X).image _).union (countable_range _)
  apply IsTopologicalBasis.secondCountableTopology _ hc
  apply isTopologicalBasis_of_isOpen_of_nhds
  · intro U hU
    rcases hU with ⟨V, hV, rfl⟩ | ⟨n, rfl⟩
    · exact OnePoint.isOpen_image_coe.mpr ((isBasis_countableBasis X).isOpen hV)
    · exact OnePoint.isOpen_compl_image_coe.mpr
        ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
  · intro z U hz hU
    induction z using OnePoint.rec with
    | infty =>
        have hK := ((OnePoint.isOpen_iff_of_mem hz).mp hU).2
        obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall x₀
        obtain ⟨n, hn⟩ := exists_nat_ge r
        refine ⟨aroundInfinity n, Or.inr ⟨n, rfl⟩, OnePoint.infty_notMem_image_coe, ?_⟩
        intro w hw
        induction w using OnePoint.rec with
        | infty => exact hz
        | coe x =>
            by_contra hmiss
            exact hw ⟨x, Metric.closedBall_subset_closedBall hn (hr hmiss), rfl⟩
    | coe x =>
        have hV : IsOpen (c ⁻¹' U) := hU.preimage OnePoint.continuous_coe
        obtain ⟨V, hVb, hxV, hsub⟩ := (isBasis_countableBasis X).mem_nhds_iff.mp
          (hV.mem_nhds hz)
        refine ⟨c '' V, Or.inl ⟨V, hVb, rfl⟩, ⟨x, hxV, rfl⟩, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        exact hsub hy

/-- The compactification of the real triples has a countable basis. -/
instance int_secondCountable_onePoint_real_triple :
    SecondCountableTopology (OnePoint (ℝ × ℝ × ℝ)) :=
  int_secondCountable_onePoint_of_proper (ℝ × ℝ × ℝ) 0

/-- The hyperspace used for epigraphs with the point at infinity included. -/
abbrev intEpiSpace :=
  TopologicalSpace.NonemptyCompacts (OnePoint (ℝ × ℝ × ℝ))

/-- Borel measurable structure on the hyperspace of compact epigraphs. -/
noncomputable scoped instance intEpiMeasurableSpace : MeasurableSpace intEpiSpace :=
  borel intEpiSpace

scoped instance intEpiBorelSpace : BorelSpace intEpiSpace :=
  ⟨rfl⟩

/-- The epigraph hyperspace is second countable in its Vietoris topology. -/
theorem intEpiSpace_secondCountable : SecondCountableTopology intEpiSpace :=
  inferInstance

end FPPLattice
