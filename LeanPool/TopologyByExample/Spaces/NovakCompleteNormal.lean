/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.NovakScattered
import LeanPool.TopologyByExample.Theorems.Separation

/-!
# A continuum-sized discrete subspace of Novak's space

The binary-branch coding is supplied by `StoneCechNaturals`; here the points
are selected by Novak's recursion rather than by a fixed free ultrafilter.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Filter Cardinal Topology TopologicalSpace
namespace TopologyByExample.NovakSpace
open NovakAccumulation StoneCechNaturals

/-- A selected nonprincipal ultrafilter contains no finite set. -/
theorem selected_notMem_finite {p : Ultrafilter ℕ} (hp : p ∈ selected)
    {A : Set ℕ} (hA : A.Finite) : A ∉ p := by
  intro hm
  obtain ⟨n, _, hn⟩ := Ultrafilter.eq_pure_of_finite_mem hA hm
  exact disjoint_left.mp selected_disjoint_principals hp ⟨n, hn.symm⟩

/-- The countable set of principal points coding the initial segments of a branch. -/
def branchFamily (f : ℕ → Bool) : Family :=
  ⟨range (fun n ↦ (pure (branchCode f n) : Ultrafilter ℕ)), countable_range _,
    infinite_range_of_injective (Ultrafilter.pure_injective.comp (branchCode_injective f))⟩

/-- A selected accumulation point of the principal points coding a branch. -/
def branchPoint (f : ℕ → Bool) : Carrier :=
  ⟨(meets_accumulation (branchFamily f)).choose,
    Or.inr (meets_accumulation (branchFamily f)).choose_spec.1⟩

/-- The branch point belongs to the selected range. -/
theorem branchPoint_selected (f : ℕ → Bool) : (branchPoint f).val ∈ selected :=
  (meets_accumulation (branchFamily f)).choose_spec.1

/-- The branch support belongs to its chosen accumulation point. -/
theorem branchPoint_mem (f : ℕ → Bool) : range (branchCode f) ∈ (branchPoint f).val := by
  have hs : (branchFamily f).val ⊆ {u : Ultrafilter ℕ | range (branchCode f) ∈ u} := by
    rintro _ ⟨n, rfl⟩
    exact mem_range_self n
  exact closure_minimal hs (ultrafilter_isClosed_basic _)
    (meets_accumulation (branchFamily f)).choose_spec.2.1

/-- Among the branch points, a branch support selects exactly its own point. -/
theorem branchPoint_mem_iff {f g : ℕ → Bool} :
    range (branchCode f) ∈ (branchPoint g).val ↔ f = g := by
  constructor
  · intro h
    by_contra hfg
    exact selected_notMem_finite (branchPoint_selected g) (finite_range_branchCode_inter hfg)
      (inter_mem h (branchPoint_mem g))
  · rintro rfl
    exact branchPoint_mem f

/-- Distinct branches give distinct points of Novak's space. -/
theorem branchPoint_injective : Function.Injective branchPoint := by
  intro f g h
  exact branchPoint_mem_iff.mp (h ▸ branchPoint_mem f)

/-- The branch points form a discrete subspace of Novak's space. -/
instance : DiscreteTopology (range branchPoint) := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  rintro ⟨_, f, rfl⟩
  refine isOpen_induced_iff.mpr ⟨{x : Carrier | range (branchCode f) ∈ x.val},
    (ultrafilter_isOpen_basic _).preimage continuous_subtype_val, ?_⟩
  ext ⟨_, g, rfl⟩
  simp [branchPoint_mem_iff, Subtype.ext_iff, branchPoint_injective.eq_iff, eq_comm]

/-- The discrete branch subspace has cardinality continuum. -/
theorem cardinal_branchPoints : #(range branchPoint) = continuum := by
  rw [mk_range_eq _ branchPoint_injective]
  simp

/-- Novak's space contains a discrete subspace of cardinality continuum. -/
theorem exists_discrete_continuum :
    ∃ S : Set Carrier, DiscreteTopology S ∧ Cardinal.mk S = continuum :=
  ⟨range branchPoint, inferInstance, cardinal_branchPoints⟩

/-- Novak's space is not completely normal. -/
theorem not_completelyNormalSpace : ¬CompletelyNormalSpace Carrier := by
  have := NovakSpace.separableSpace
  exact not_completelyNormalSpace_of_continuum_le_mk cardinal_branchPoints.ge

end TopologyByExample.NovakSpace
