/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CountableChainCondition
public import LeanPool.TopologyByExample.Theorems.OrderTopology
public import Mathlib.Order.Zorn

/-!
# Countable cofinal sets from the countable chain condition

A maximal disjoint family of intervals below a point is countable in a ccc
ordered space. Its right endpoints are cofinal below that point. The dual
argument gives coinitial sets, and hence first countability.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology

namespace TopologyByExample

/-- Every family of sets has a maximal pairwise-disjoint subfamily. -/
theorem exists_maximal_disjoint_subfamily {X : Type*} (F : Set (Set X)) :
    ∃ M ⊆ F, M.PairwiseDisjoint id ∧
      ∀ U ∈ F, (∀ V ∈ M, Disjoint U V) → U ∈ M := by
  classical
  obtain ⟨M, hM, hmax⟩ := zorn_subset {M : Set (Set X) | M ⊆ F ∧ M.PairwiseDisjoint id} (by
    intro C hCF hC
    refine ⟨⋃₀ C, ⟨?_, ?_⟩, fun A hA ↦ subset_sUnion_of_mem hA⟩
    · rintro U ⟨A, hA, hU⟩
      exact (hCF hA).1 hU
    · intro U hU V hV hne
      obtain ⟨A, hA, hUA⟩ := hU
      obtain ⟨B, hB, hVB⟩ := hV
      rcases hC.total hA hB with hAB | hBA
      · exact (hCF hB).2 (hAB hUA) hVB hne
      · exact (hCF hA).2 hUA (hBA hVB) hne)
  refine ⟨M, hM.1, hM.2, ?_⟩
  intro U hUF hd
  have hI : insert U M ⊆ F ∧ (insert U M).PairwiseDisjoint id := by
    refine ⟨insert_subset hUF hM.1, hM.2.insert ?_⟩
    intro V hV _
    exact hd V hV
  exact hmax hI (subset_insert U M) (mem_insert U M)

variable {X : Type*} [LinearOrder X] [DenselyOrdered X]
  [TopologicalSpace X] [OrderTopology X]

/-- A subset with no greatest point in a ccc dense order has a countable cofinal subset. -/
theorem exists_countable_cofinal_subset_of_ccc
    (hccc : ∀ S : Set (Set X), (∀ U ∈ S, IsOpen U ∧ U.Nonempty) →
      S.PairwiseDisjoint id → S.Countable) (A : Set X)
    (hA : ∀ b ∈ A, ∃ d ∈ A, b < d) :
    ∃ s ⊆ A, s.Countable ∧ ∀ b ∈ A, ∃ c ∈ s, b ≤ c := by
  classical
  let F : Set (Set X) := {U | ∃ l r : X, l < r ∧ r ∈ A ∧ U = Ioo l r}
  obtain ⟨M, hMF, hMd, hmax⟩ := exists_maximal_disjoint_subfamily F
  have hMc : M.Countable := hccc M (by
    intro U hU
    obtain ⟨l, r, hlr, _, rfl⟩ := hMF hU
    exact ⟨isOpen_Ioo, nonempty_Ioo.mpr hlr⟩) hMd
  have hends (U : M) : ∃ l r : X, l < r ∧ r ∈ A ∧ U.val = Ioo l r := hMF U.property
  choose l r hlt hra he using hends
  let s : Set X := range r
  have hs : s ⊆ A := by
    rintro _ ⟨U, rfl⟩
    exact hra U
  have hsc : s.Countable := by
    let : Countable M := hMc.to_subtype
    exact countable_range r
  refine ⟨s, hs, hsc, ?_⟩
  intro b hbA
  by_contra! hn
  obtain ⟨d, hdA, hbd⟩ := hA b hbA
  let U : Set X := Ioo b d
  have hUF : U ∈ F := ⟨b, d, hbd, hdA, rfl⟩
  have hd : ∀ V ∈ M, Disjoint U V := by
    intro V hV
    apply Set.disjoint_left.mpr
    intro x hxU hxV
    have hrb : r ⟨V, hV⟩ < b := hn _ (mem_range_self (f := r) ⟨V, hV⟩)
    have hx : x ∈ Ioo (l ⟨V, hV⟩) (r ⟨V, hV⟩) := (he ⟨V, hV⟩) ▸ hxV
    exact (not_lt_of_ge (hx.2.le.trans hrb.le)) hxU.1
  have hUM := hmax U hUF hd
  have hUU := hd U hUM
  exact (Set.not_nonempty_iff_eq_empty.mpr (disjoint_self.mp hUU)) (nonempty_Ioo.mpr hbd)

/-- The ccc gives a countable cofinal subset below each point of a dense linear order. -/
theorem exists_countable_cofinal_Iio_of_ccc
    (hccc : ∀ S : Set (Set X), (∀ U ∈ S, IsOpen U ∧ U.Nonempty) →
      S.PairwiseDisjoint id → S.Countable) (a : X) :
    ∃ s ⊆ Iio a, s.Countable ∧ ∀ b < a, ∃ c ∈ s, b ≤ c :=
  exists_countable_cofinal_subset_of_ccc hccc (Iio a) fun b hb ↦ by
    obtain ⟨d, hbd, hda⟩ := exists_between hb
    exact ⟨d, hda, hbd⟩

/-- A ccc dense order without a greatest point has a countable cofinal set. -/
theorem exists_countable_cofinal_of_ccc [NoMaxOrder X]
    (hccc : ∀ S : Set (Set X), (∀ U ∈ S, IsOpen U ∧ U.Nonempty) →
      S.PairwiseDisjoint id → S.Countable) :
    ∃ s : Set X, s.Countable ∧ ∀ b, ∃ c ∈ s, b ≤ c := by
  obtain ⟨s, _, hsc, hs⟩ := exists_countable_cofinal_subset_of_ccc hccc univ (by
    intro b _
    obtain ⟨d, hbd⟩ := exists_gt b
    exact ⟨d, mem_univ d, hbd⟩)
  exact ⟨s, hsc, fun b ↦ hs b (mem_univ b)⟩

/-- Both countable endpoint families make a ccc dense linear order first countable. -/
theorem firstCountableTopology_of_ccc_dense_order
    (hccc : ∀ S : Set (Set X), (∀ U ∈ S, IsOpen U ∧ U.Nonempty) →
      S.PairwiseDisjoint id → S.Countable) : FirstCountableTopology X :=
  firstCountableTopology_of_countable_cofinal
    (exists_countable_cofinal_Iio_of_ccc hccc)
    (exists_countable_cofinal_Iio_of_ccc (X := Xᵒᵈ) hccc)

end TopologyByExample
