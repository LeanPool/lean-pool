/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.ClosureComplementSubsets
public import LeanPool.TopologyByExample.Theorems.SeparatedRealSubsets
public import LeanPool.TopologyByExample.Theorems.HomeomorphInvariance
public import LeanPool.TopologyByExample.Theorems.Connectedness
public import LeanPool.TopologyByExample.Operators.Sum
public import LeanPool.TopologyByExample.Spaces.UnitInterval
public import LeanPool.TopologyByExample.Theorems.ChartCardinality

/-!
# The compact closure in the fourteen-set example

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Topology TopologicalSpace
namespace TopologyByExample.ClosureComplementSubsets

/-- The closure of the original real subset. -/
abbrev ClosureSpace := ↥(closure original)

/-- The compact components other than the reciprocal sequence and its limit. -/
def remainder : Set ℝ := {9 / 2} ∪ Icc 7 8 ∪ (Icc 2 4 ∪ Icc 5 6)

/-- The sequence component is separated from the remaining compact pieces. -/
def closureSplit : ClosureSpace ≃ₜ FortSpaces.harmonicSet ⊕ remainder := by
  have he : closure original = FortSpaces.harmonicSet ∪ remainder := by
    rw [closure_original]
    unfold remainder
    ext x
    simp only [mem_union]
    tauto
  refine (Homeomorph.setCongr he).trans
    (SeparatedRealSubsets.cutHomeomorph _ _ (3 / 2) ?_ ?_)
  · rintro x (hx | ⟨n, rfl⟩)
    · have hx' : x = 0 := hx
      rw [hx']
      norm_num
    · have h := ReciprocalSubsets.reciprocal_le_one n
      change 1 / ((n : ℝ) + 1) < 3 / 2
      change 1 / ((n : ℝ) + 1) ≤ 1 at h
      linarith
  · rintro x ((hx | hx) | (hx | hx))
    · have hx' : x = 9 / 2 := hx
      rw [hx']; norm_num
    · change (3 : ℝ) / 2 < x
      linarith [hx.1]
    · change (3 : ℝ) / 2 < x
      linarith [hx.1]
    · change (3 : ℝ) / 2 < x
      linarith [hx.1]

/-- The closure is compact, as a finite union of compact components. -/
theorem compact_closure : CompactSpace ClosureSpace := by
  apply isCompact_iff_compactSpace.mp
  rw [closure_original]
  exact ((FortSpaces.isCompact_harmonicSet.union isCompact_singleton).union
    isCompact_Icc).union (isCompact_Icc.union isCompact_Icc)

/-- The closure inherits a metric from the real line. -/
theorem metrizable_closure : MetrizableSpace ClosureSpace := inferInstance

/-- The convergent-sequence component is not locally connected. -/
theorem harmonic_not_locallyConnected : ¬LocallyConnectedSpace FortSpaces.harmonicSet := by
  intro h
  obtain ⟨e, _⟩ := FortSpaces.exists_homeomorph_harmonicSet (X := ℕ)
  have : LocallyConnectedSpace (OnePoint ℕ) := (Homeomorph.locallyConnectedSpace_iff e).mpr h
  have : DiscreteTopology (OnePoint ℕ) := discreteTopology_of_locallyConnectedSpace
  have : Finite (OnePoint ℕ) := finite_of_compact_of_discrete
  exact Infinite.not_finite this

/-- Local connectedness fails on the open convergent-sequence component. -/
theorem not_locallyConnected_closure : ¬LocallyConnectedSpace ClosureSpace := by
  intro h
  have : LocallyConnectedSpace (FortSpaces.harmonicSet ⊕ remainder) :=
    (Homeomorph.locallyConnectedSpace_iff closureSplit).mp h
  exact harmonic_not_locallyConnected
    ((show IsOpenEmbedding (Sum.inl : FortSpaces.harmonicSet →
      FortSpaces.harmonicSet ⊕ remainder) from IsOpenEmbedding.inl).locallyConnectedSpace)

/-- The interval `[5, 6]` lies in the closure. -/
theorem add_five_mem_closure (t : unitInterval) : (t : ℝ) + 5 ∈ closure original :=
  subset_closure (Or.inr (Or.inr
    ⟨by linarith [t.property.1], by linarith [t.property.2]⟩))

/-- A compact interval inside the closure. -/
def closureInterval (t : unitInterval) : ClosureSpace :=
  ⟨(t : ℝ) + 5, add_five_mem_closure t⟩

/-- The interval parametrization is continuous. -/
theorem continuous_closureInterval : Continuous closureInterval :=
  (continuous_subtypeVal.add_const 5).subtype_mk _

/-- The compact closure is nonempty. -/
theorem nonempty_closure : Nonempty ClosureSpace := ⟨closureInterval 0⟩

/-- The separated sequence component witnesses disconnectedness. -/
theorem not_preconnected_closure : ¬PreconnectedSpace ClosureSpace := by
  intro h
  have : Nonempty FortSpaces.harmonicSet := ⟨⟨0, Or.inl rfl⟩⟩
  have : Nonempty remainder := ⟨⟨9 / 2, Or.inl (Or.inl rfl)⟩⟩
  exact not_preconnectedSpace_sum ((Homeomorph.preconnectedSpace_iff closureSplit).mp h)

/-- The interval component contains a nonconstant path. -/
theorem not_totallyPathDisconnected_closure : ¬TotallyPathDisconnectedSpace ClosureSpace := by
  intro h
  have he := TotallyPathDisconnectedSpace.eq_of_joined _ _
    ((UnitInterval.joined 0 1).map continuous_closureInterval)
  have := congrArg Subtype.val he
  norm_num [closureInterval] at this

/-- The closure has continuum cardinality. -/
theorem cardinality_closure : CardinalityContinuum ClosureSpace := by
  apply le_antisymm
  · simpa only [Cardinal.mk_real] using Cardinal.mk_subtype_le (fun x : ℝ ↦ x ∈ closure original)
  · have hi : Function.Injective closureInterval := fun _ _ h ↦
      Subtype.ext (add_right_cancel (congrArg Subtype.val h))
    simpa only [Cardinal.mk_unitInterval] using Cardinal.mk_le_of_injective hi

end TopologyByExample.ClosureComplementSubsets
