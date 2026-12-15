/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.OrderedCovering
public import Mathlib.Topology.Separation.GDelta

/-!
# Perfect normality of complete dense ccc orders

Every open order-connected set is a countable union of compact intervals.
Open connected components give a countable decomposition of an arbitrary
open set, so all open sets are sigma compact. Taking complements proves
that closed sets are G-delta.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology

namespace TopologyByExample

variable {X : Type*} [LinearOrder X] [DenselyOrdered X]
  [TopologicalSpace X] [OrderTopology X] [NoMinOrder X] [NoMaxOrder X]
  [CompactIccSpace X]

/-- An open order-connected subset of a ccc order is sigma compact. -/
theorem isSigmaCompact_open_ordConnected_of_ccc
    (hccc : ∀ S : Set (Set X), (∀ U ∈ S, IsOpen U ∧ U.Nonempty) →
      S.PairwiseDisjoint id → S.Countable)
    {U : Set X} (ho : IsOpen U) (hc : U.OrdConnected) : IsSigmaCompact U := by
  have hright : ∀ b ∈ U, ∃ d ∈ U, b < d := by
    intro b hb
    obtain ⟨l, r, ⟨hlb, hbr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hb)
    obtain ⟨d, hbd, hdr⟩ := exists_between hbr
    exact ⟨d, hsub ⟨hlb.trans hbd, hdr⟩, hbd⟩
  have hleft : ∀ b ∈ U, ∃ d ∈ U, d < b := by
    intro b hb
    obtain ⟨l, r, ⟨hlb, hbr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hb)
    obtain ⟨d, hld, hdb⟩ := exists_between hlb
    exact ⟨d, hsub ⟨hld, hdb.trans hbr⟩, hdb⟩
  obtain ⟨R, hRU, hRc, hR⟩ := exists_countable_cofinal_subset_of_ccc hccc U hright
  obtain ⟨L, hLU, hLc, hL⟩ :=
    exists_countable_cofinal_subset_of_ccc (X := Xᵒᵈ) hccc U hleft
  let : Countable R := hRc.to_subtype
  let : Countable L := hLc.to_subtype
  let K (p : L × R) : Set X := Icc p.1.val p.2.val
  have he : (⋃ p, K p) = U := by
    apply Subset.antisymm
    · exact iUnion_subset fun p ↦ hc.out (hLU p.1.property) (hRU p.2.property)
    · intro x hx
      obtain ⟨l, hl, hlx⟩ := hL x hx
      obtain ⟨r, hr, hxr⟩ := hR x hx
      exact mem_iUnion.mpr ⟨(⟨l, hl⟩, ⟨r, hr⟩), hlx, hxr⟩
  exact he ▸ isSigmaCompact_iUnion_of_isCompact K (fun _ ↦ isCompact_Icc)

/-- Open sets in locally connected ccc orders with compact intervals are sigma compact. -/
theorem isSigmaCompact_open_of_ccc_order [LocallyConnectedSpace X]
    (hccc : ∀ S : Set (Set X), (∀ U ∈ S, IsOpen U ∧ U.Nonempty) →
      S.PairwiseDisjoint id → S.Countable)
    {U : Set X} (ho : IsOpen U) : IsSigmaCompact U := by
  let C : Set (Set X) := {V | ∃ x ∈ U, V = connectedComponentIn U x}
  have hCo : ∀ V ∈ C, IsOpen V ∧ V.Nonempty := by
    rintro V ⟨x, hx, rfl⟩
    exact ⟨ho.connectedComponentIn, ⟨x, mem_connectedComponentIn hx⟩⟩
  have hCd : C.PairwiseDisjoint id := by
    rintro V ⟨x, hx, rfl⟩ W ⟨y, hy, rfl⟩ hne
    apply Set.disjoint_left.mpr
    intro z hxz hyz
    exact hne ((connectedComponentIn_eq hxz).trans (connectedComponentIn_eq hyz).symm)
  have hCc := hccc C hCo hCd
  have he : ⋃₀ C = U := by
    apply Subset.antisymm
    · rintro x ⟨V, ⟨y, hy, rfl⟩, hx⟩
      exact connectedComponentIn_subset U y hx
    · intro x hx
      exact ⟨connectedComponentIn U x, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩
  rw [← he]
  apply isSigmaCompact_sUnion C hCc
  rintro ⟨V, x, hx, rfl⟩
  exact isSigmaCompact_open_ordConnected_of_ccc hccc ho.connectedComponentIn
    isPreconnected_connectedComponentIn.ordConnected

/-- A complete dense endpoint-free ccc order is perfectly normal. -/
theorem perfectlyNormalSpace_of_ccc_complete_order (Y : Type*)
    [ConditionallyCompleteLinearOrder Y] [DenselyOrdered Y] [TopologicalSpace Y]
    [OrderTopology Y] [NoMinOrder Y] [NoMaxOrder Y]
    (hccc : ∀ S : Set (Set Y), (∀ U ∈ S, IsOpen U ∧ U.Nonempty) →
      S.PairwiseDisjoint id → S.Countable) : PerfectlyNormalSpace Y := by
  let : LocallyConnectedSpace Y := locallyConnectedSpace_of_complete_dense_order Y
  refine ⟨?_⟩
  intro F hF
  obtain ⟨K, hK, he⟩ := isSigmaCompact_open_of_ccc_order hccc hF.isOpen_compl
  have hf : F = ⋂ n, (K n)ᶜ := by rw [← compl_iUnion, he, compl_compl]
  rw [hf]
  exact IsGδ.iInter_of_isOpen fun n ↦ (hK n).isClosed.isOpen_compl

end TopologyByExample
