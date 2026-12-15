/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.NovakDisjointSupports
public import LeanPool.TopologyByExample.Theorems.NovakRecursion

/-!
# Accumulation sets for the Novak recursion

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Filter Cardinal
namespace TopologyByExample.NovakAccumulation

/-- The size of beta N. -/
abbrev κ : Cardinal := 2 ^ continuum

/-- The principal ultrafilters. -/
def principals : Set (Ultrafilter ℕ) := range pure

/-- The principal ultrafilters form a countably infinite set. -/
theorem principals_countable : principals.Countable := countable_range _

/-- The principal ultrafilters are infinite. -/
theorem principals_infinite : principals.Infinite :=
  infinite_range_of_injective Ultrafilter.pure_injective

/-- The size of beta N is strictly uncountable. -/
theorem aleph0_lt_kappa : ℵ₀ < κ := aleph0_lt_continuum.trans (cantor continuum)

/-- The ambient cardinality. -/
theorem cardinal_ambient : #(Ultrafilter ℕ) = κ := by
  rw [mk_ultrafilter_of_infinite, mk_nat, two_power_aleph0]

/-- The countably infinite subsets considered in the source recursion. -/
def Family := {S : Set (Ultrafilter ℕ) // S.Countable ∧ S.Infinite}

/-- Eligible points avoid both the enumerated set and the principal ultrafilters. -/
def eligible (S : Family) : Set (Ultrafilter ℕ) := closure S.val \ (S.val ∪ principals)

/-- Deleting the countable forbidden set leaves the full ambient cardinality. -/
theorem cardinal_eligible (S : Family) : #(eligible S) = κ := by
  have hi : (closure S.val).Infinite := S.property.2.mono subset_closure
  have hc := NovakDisjointSupports.cardinal_infinite_closed isClosed_closure hi
  have hs : #(S.val ∪ principals : Set (Ultrafilter ℕ)) < #(closure S.val) := by
    rw [hc]
    exact (le_aleph0_iff_set_countable.mpr
      (S.property.1.union principals_countable)).trans_lt aleph0_lt_kappa
  exact (mk_sdiff_eq_left hi hs).trans hc

/-- The remainder of beta N has full cardinality. -/
theorem cardinal_remainder : #↥(principalsᶜ : Set (Ultrafilter ℕ)) = κ := by
  have hi : (univ : Set (Ultrafilter ℕ)).Infinite := by
    exact principals_infinite.mono (subset_univ _)
  have hs : #principals < #(univ : Set (Ultrafilter ℕ)) := by
    rw [mk_univ, cardinal_ambient]
    exact (le_aleph0_iff_set_countable.mpr principals_countable).trans_lt aleph0_lt_kappa
  simpa only [← compl_eq_univ_sdiff, mk_univ, cardinal_ambient] using mk_sdiff_eq_left hi hs

/-- A countable enumeration chosen for each member of the family. -/
def listing (S : Family) : ℕ → Ultrafilter ℕ :=
  (S.property.1.exists_eq_range S.property.2.nonempty).choose

/-- The listing has exactly the required range. -/
theorem range_listing (S : Family) : range (listing S) = S.val :=
  (S.property.1.exists_eq_range S.property.2.nonempty).choose_spec.symm

/-- Different subsets have different listings. -/
theorem listing_injective : Function.Injective listing := by
  intro S T h
  apply Subtype.ext
  rw [← range_listing S, ← range_listing T, h]

/-- There are at most two to the continuum many countably infinite subsets. -/
theorem cardinal_family_le : #Family ≤ κ := by
  have hc : #(ℕ → Ultrafilter ℕ) = κ := by
    rw [mk_arrow, mk_nat, cardinal_ambient, lift_id, lift_id]
    change ((2 : Cardinal) ^ continuum) ^ ℵ₀ = (2 : Cardinal) ^ continuum
    rw [← power_mul, continuum_mul_aleph0]
  exact hc ▸ mk_le_of_injective listing_injective

/-- Adjoin one nonprincipal ultrafilter to the principal set. -/
def adjoin (p : ↥(principalsᶜ : Set (Ultrafilter ℕ))) : Family :=
  ⟨insert p.val principals, principals_countable.insert _,
    principals_infinite.mono (subset_insert _ _)⟩

/-- The adjoined point can be recovered from the resulting set. -/
theorem adjoin_injective : Function.Injective adjoin := by
  intro p q h
  have he := congrArg Subtype.val h
  change insert p.val principals = insert q.val principals at he
  have hm : p.val ∈ insert q.val principals := he ▸ mem_insert _ _
  rcases hm with h | h
  · exact Subtype.ext h
  · exact False.elim (p.property h)

/-- There are exactly two to the continuum many countably infinite subsets. -/
theorem cardinal_family : #Family = κ := by
  apply le_antisymm cardinal_family_le
  rw [← cardinal_remainder]
  exact mk_le_of_injective adjoin_injective

/-- The source family enumerated once each by the initial ordinal of its cardinality. -/
def enumeration : NovakRecursion.Index κ ≃ Family :=
  (Cardinal.eq.mp ((Cardinal.mk_ord_toType κ).trans cardinal_family.symm)).some

end TopologyByExample.NovakAccumulation
