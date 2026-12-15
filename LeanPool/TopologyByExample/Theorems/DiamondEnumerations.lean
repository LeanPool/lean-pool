/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DiamondLadders

/-!
# Delayed enumeration of countable subsets of an ordinal strip

Diamond enumerates every countable subset of `ω₁ × ℕ` at a limit stage strictly
above a bound for its first coordinates. This is the bookkeeping used to preserve
separations in the Nyikos construction.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Order
open scoped Cardinal Ordinal

namespace TopologyByExample.OrdinalCombinatorics

/-- The first uncountable ordinal has a least element. -/
local instance : OrderBot OmegaOne := WellFoundedLT.toOrderBot OmegaOne

/-- The countable-height strip over the first uncountable ordinal. -/
abbrev OrdinalStrip := OmegaOne × ℕ

/-- The strip has cardinality `ℵ₁`. -/
theorem cardinal_ordinalStrip : Cardinal.mk OrdinalStrip = ℵ₁ := by
  simp only [OrdinalStrip, Cardinal.mk_prod, Cardinal.mk_nat,
    RudinDowker.cardinal_index, Nat.cast_zero, zero_add, Cardinal.lift_id,
    Cardinal.aleph_mul_aleph0]

/-- A fixed coding of the strip by the first uncountable ordinal. -/
def stripEquiv : OrdinalStrip ≃ OmegaOne :=
  Classical.choice (Cardinal.eq.1 (by
    rw [cardinal_ordinalStrip, RudinDowker.cardinal_index]
    simp))

/-- A delayed list of all countable subsets of the strip. -/
structure StripEnumeration where
  /-- The countable set considered at a limit stage. -/
  listed : LimitStage → Set OrdinalStrip
  /-- Every listed set lies strictly below an earlier stage. -/
  bounded : ∀ a, ∃ b < a.val, listed a ⊆ {x | x.1 < b}
  /-- Every countable subset appears. -/
  enumerates : ∀ A : Set OrdinalStrip, A.Countable → ∃ a, listed a = A

/-- Diamond provides the delayed countable-set enumeration on the ordinal strip. -/
theorem Diamond.stripEnumeration (h : Diamond) : Nonempty StripEnumeration := by
  classical
  obtain ⟨d⟩ := h
  let candidate (a : LimitStage) := stripEquiv ⁻¹' d.guess a
  let acceptable (a : LimitStage) := ∃ b < a.val, candidate a ⊆ {x | x.1 < b}
  let listed (a : LimitStage) := if acceptable a then candidate a else ∅
  refine ⟨⟨listed, ?_, ?_⟩⟩
  · intro a
    dsimp only [listed]
    split_ifs with ha
    · exact ha
    · exact ⟨⊥, a.property.bot_lt, empty_subset _⟩
  · intro A hA
    obtain ⟨b, hb⟩ := exists_bound_of_countable (hA.image Prod.fst)
    obtain ⟨c, hc⟩ := exists_bound_of_countable (hA.image stripEquiv)
    obtain ⟨a, hca, ha⟩ := d.guess_bounded_limit
      (A := stripEquiv '' A) (b := max b c)
      (fun x hx ↦ show x < max b c from
        (show x < c from hc hx).trans_le (le_max_right _ _))
    have hcandidate : candidate a = A := by
      dsimp only [candidate]
      rw [ha, preimage_image_eq _ stripEquiv.injective]
    have hacceptable : acceptable a := by
      refine ⟨b, (le_max_left _ _).trans_lt hca, ?_⟩
      rw [hcandidate]
      exact fun x hx ↦ hb ⟨x, hx, rfl⟩
    refine ⟨a, ?_⟩
    dsimp only [listed]
    split_ifs
    exact hcandidate

end TopologyByExample.OrdinalCombinatorics
