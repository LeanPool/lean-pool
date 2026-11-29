/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/

/- Modified by Lean Pool contributors for integration. -/
module

public import Mathlib.Combinatorics.Design.Defs
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.Powerset

/-! # Replication numbers of finite designs

The balance hypothesis uses sets of points and counts block indices, so it
allows repeated blocks. Only the actual carrier and block index set are finite.
-/

public section

open Finset

namespace IncidenceSystem

/-- In a uniform design of strength `t`, the number of blocks containing a
smaller set satisfies the derived parameter identity. Taking a singleton gives
the replication number, and taking the empty set counts all blocks. -/
theorem IsUniform.replication_mul_choose {V I : Type*} {d : IncidenceSystem V I}
    [Finite d.carrier] [Finite d.blockSet] {k t l : ℕ} (uniform : d.IsUniform k)
    (balanced : ∀ S : Set V, S ⊆ d.carrier → S.ncard = t →
      {i ∈ d.blockSet | S ⊆ d.block i}.ncard = l)
    (A : Set V) (hA : A ⊆ d.carrier) (ht : A.ncard ≤ t) :
    {i ∈ d.blockSet | A ⊆ d.block i}.ncard * (k - A.ncard).choose (t - A.ncard) =
      (d.carrier.ncard - A.ncard).choose (t - A.ncard) * l := by
  classical
  have hV := Set.toFinite d.carrier
  have hI := Set.toFinite d.blockSet
  let J := (hI.sep (fun i => A ⊆ d.block i)).toFinset
  let U := ((hV.toFinset).powersetCard t).filter ((hV.subset hA).toFinset ⊆ ·)
  let R (i : I) (S : Finset V) := (S : Set V) ⊆ d.block i
  have left (i : I) (hi : i ∈ J) :
      (U.bipartiteAbove R i).card = (k - A.ncard).choose (t - A.ncard) := by
    have hi' : i ∈ d.blockSet ∧ A ⊆ d.block i := by simpa [J] using hi
    have hb := hV.subset (d.block_subset hi'.1)
    have he : U.bipartiteAbove R i =
        (hb.toFinset.powersetCard t).filter ((hV.subset hA).toFinset ⊆ ·) := by
      ext S
      simp only [U, R, mem_bipartiteAbove, mem_filter, mem_powersetCard]
      have hs : S ⊆ hb.toFinset ↔ (S : Set V) ⊆ d.block i := by simp
      have hv : hb.toFinset ⊆ hV.toFinset := by simpa using d.block_subset hi'.1
      constructor
      · rintro ⟨⟨⟨_, hCard⟩, hContains⟩, hSubset⟩
        exact ⟨⟨hs.mpr hSubset, hCard⟩, hContains⟩
      · rintro ⟨⟨hSubset, hCard⟩, hContains⟩
        exact ⟨⟨⟨hSubset.trans hv, hCard⟩, hContains⟩, hs.mp hSubset⟩
    rw [he, card_filter_powersetCard_subset]
    · simp only [← Set.ncard_eq_toFinset_card, uniform.uniform hi'.1]
    · simpa using hi'.2
    · simpa only [← Set.ncard_eq_toFinset_card] using ht
  have right (S : Finset V) (hS : S ∈ U) : (J.bipartiteBelow R S).card = l := by
    obtain ⟨⟨hs, hc⟩, ha⟩ := (mem_filter.mp hS).imp_left mem_powersetCard.mp
    have ha' : A ⊆ (S : Set V) := by simpa using ha
    have he : J.bipartiteBelow R S = (hI.sep (fun i => (S : Set V) ⊆ d.block i)).toFinset := by
      ext i
      simp only [J, R, mem_bipartiteBelow, Set.Finite.mem_toFinset, Set.mem_sep_iff]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ha'.trans h.2⟩, h.2⟩⟩
    rw [he, ← Set.ncard_eq_toFinset_card _ (hI.sep (fun i => (S : Set V) ⊆ d.block i))]
    exact balanced S (by simpa using hs) (by simpa using hc)
  have eq := card_mul_eq_card_mul R left right
  have hU : U.card = (d.carrier.ncard - A.ncard).choose (t - A.ncard) := by
    unfold U
    rw [card_filter_powersetCard_subset _ _ _ (by simpa using hA)
      (by simpa only [← Set.ncard_eq_toFinset_card] using ht)]
    simp only [← Set.ncard_eq_toFinset_card]
  simpa only [hU, J, ← Set.ncard_eq_toFinset_card] using eq

/-- Balance at strength `t` determines the common-block count for every set
of at most `t` points, provided blocks have at least `t` points. -/
theorem IsUniform.replication_eq_div {V I : Type*} {d : IncidenceSystem V I}
    [Finite d.carrier] [Finite d.blockSet] {k t l : ℕ} (uniform : d.IsUniform k)
    (balanced : ∀ S : Set V, S ⊆ d.carrier → S.ncard = t →
      {i ∈ d.blockSet | S ⊆ d.block i}.ncard = l)
    (A : Set V) (hA : A ⊆ d.carrier) (ht : A.ncard ≤ t) (hk : t ≤ k) :
    {i ∈ d.blockSet | A ⊆ d.block i}.ncard =
      (d.carrier.ncard - A.ncard).choose (t - A.ncard) * l /
        (k - A.ncard).choose (t - A.ncard) :=
  Nat.eq_div_of_mul_eq_left (Nat.choose_pos (Nat.sub_le_sub_right hk _)).ne'
    (uniform.replication_mul_choose balanced A hA ht)

end IncidenceSystem
