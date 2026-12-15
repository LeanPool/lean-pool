/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.SwingleComposants
public import LeanPool.TopologyByExample.Theorems.MillerCHRecursion

/-!
# A metrizable widely connected space

In the bucket-handle continuum, start with a countable dense set. For each closed
connected planar separator missing this set, select a point on it in a distinct
composant. The resulting subspace meets every separator and is connected. It has
at most countably many points in each composant, so its nondegenerate connected
subsets are dense.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace Cardinal

namespace TopologyByExample.Swingle

open MillerPlane MillerCH

/-- An assignment of distinct composants to the separators missing the seed. -/
def assignment : GoodSeparator ↪ indecomposable_carrier.Composants :=
  ((Cardinal.le_def _ _).mp (cardinal_goodSeparator.trans
    (continuum_le_composants indecomposable_carrier))).some

/-- Each separator meets its assigned composant. -/
theorem exists_point (B : GoodSeparator) :
    ∃ p : carrier, p.val ∈ B.val ∧
      Quotient.mk indecomposable_carrier.composantSetoid p = assignment B := by
  let q : carrier := (assignment B).out
  obtain ⟨p, hp, hq⟩ := B.property.2.2.1.inter_nonempty
    (MillerTheory.isPreconnected_composant q) (dense_composant q)
  exact ⟨p, hp, (Quotient.sound (s := indecomposable_carrier.composantSetoid) hq).symm.trans
    (Quotient.out_eq _)⟩

/-- The point where a separator meets its assigned composant. -/
def point (B : GoodSeparator) : carrier := (exists_point B).choose

/-- A countable dense seed together with one point from each chosen separator. -/
def underlyingSet : Set carrier := seed ∪ range point

/-- The widely connected subspace of the bucket-handle continuum. -/
abbrev Space := underlyingSet

private theorem countable_inter (q : carrier) : (underlyingSet ∩ composant q).Countable := by
  rw [underlyingSet, union_inter_distrib_right]
  refine (seed_countable.mono inter_subset_left).union ?_
  apply Set.Subsingleton.countable
  rintro _ ⟨⟨A, rfl⟩, hA⟩ _ ⟨⟨B, rfl⟩, hB⟩
  have heq := Quotient.sound (s := indecomposable_carrier.composantSetoid)
    (indecomposable_carrier.mem_composant_trans (mem_composant_symm hA) hB)
  exact congrArg point (assignment.injective
    ((exists_point A).choose_spec.2.symm.trans (heq.trans (exists_point B).choose_spec.2)))

private theorem preconnected : IsPreconnected underlyingSet := by
  apply isPreconnected_of_inter_closed_connected_separators isCompact_carrier
  intro B hBc hBp hBs
  by_cases hdis : Disjoint B seedPlane
  · let S : GoodSeparator := ⟨B, hBc, hBp, hBs, hdis⟩
    exact ⟨point S, Or.inr (mem_range_self S), (exists_point S).choose_spec.1⟩
  · rw [not_disjoint_iff] at hdis
    obtain ⟨_, hp, p, hseed, rfl⟩ := hdis
    exact ⟨p, Or.inl hseed, hp⟩

instance instWidelyConnected : WidelyConnectedSpace Space :=
  widelyConnectedSpace_of_countable_composant_intersections preconnected countable_inter

instance instNontrivial : Nontrivial Space := by
  apply Set.nontrivial_coe_sort.mpr
  apply Set.not_subsingleton_iff.mp
  intro hs
  have hd : Dense underlyingSet := seed_dense.mono subset_union_left
  have hc := subsingleton_closure.mpr hs
  rw [hd.closure_eq] at hc
  exact Set.nontrivial_univ.not_subsingleton hc

end TopologyByExample.Swingle
