/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CardinalityBoundCoverage
public import LeanPool.TopologyByExample.Spaces.OmegaOnePlusOnePlusReverseOmega
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DeletedDieudonnePlank
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities

/-!
# Cardinalities of ordinal representatives

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
open Set Cardinal Topology
namespace TopologyByExample.OrdinalCardinalities
universe u

/-- A set of cardinality aleph one has continuum cardinality under CH. -/
theorem continuum_of_ch {X : Type u} (hX : #X = aleph 1)
    (h : continuum.{0} = aleph 1) : CardinalityContinuum X := by
  have hc : continuum.{u} = aleph 1 := by
    simpa only [lift_continuum, lift_aleph, Ordinal.lift_one] using congrArg lift.{u, 0} h
  exact hX.trans hc.symm

/-- A set of cardinality aleph one is smaller than continuum when CH fails. -/
theorem less_of_not_ch {X : Type u} (hX : #X = aleph 1)
    (h : continuum.{0} ≠ aleph 1) : CardinalityLessThanContinuum X := by
  have hc : aleph 1 < continuum.{0} := lt_of_le_of_ne aleph_one_le_continuum h.symm
  have hc' : lift.{u, 0} (aleph 1) < lift.{u, 0} continuum := lift_lt.mpr hc
  rw [lift_aleph, lift_continuum, Ordinal.lift_one] at hc'
  change #X < continuum
  rwa [hX]

/-- Under CH an aleph-one set is not smaller than continuum. -/
theorem not_less_of_ch {X : Type u} (hX : #X = aleph 1)
    (h : continuum.{0} = aleph 1) : ¬ CardinalityLessThanContinuum X :=
  cardinalityContinuum_not_less (continuum_of_ch hX h)

/-- Without CH an aleph-one set does not have continuum cardinality. -/
theorem not_continuum_of_not_ch {X : Type u} (hX : #X = aleph 1)
    (h : continuum.{0} ≠ aleph 1) : ¬ CardinalityContinuum X := (less_of_not_ch hX h).ne

/-- Every aleph-one set satisfies the upper chart bound. -/
theorem atMost {X : Type u} (hX : #X = aleph 1) : CardinalityAtMostTwoToContinuum X := by
  change #X ≤ 2 ^ continuum
  rw [hX]
  exact aleph_one_le_continuum.trans (cantor continuum).le

/-- The set of countable ordinals has cardinality aleph one. -/
theorem omegaOne : #OmegaOne = aleph 1 := by
  change #((Ordinal.omega 1 : Ordinal.{0}).ToType) = _
  rw [mk_toType, Ordinal.card_omega]

/-- Retopologizing omega one with cofinite left rays preserves cardinality. -/
theorem cofiniteLeftRay : #CofiniteLeftRayOmegaOne = aleph 1 := omegaOne

/-- The left-ray topology on omega one has cardinality aleph one. -/
theorem leftRay : #LeftRay = aleph 1 := omegaOne

/-- The right open-ray topology on omega one has cardinality aleph one. -/
theorem rightOrder : #(WithUpper OmegaOne) = aleph 1 := omegaOne

/-- The right closed-ray topology on omega one has cardinality aleph one. -/
theorem closedRay : #(WithUpperSet OmegaOne) = aleph 1 := omegaOne

/-- The ordered space omega one plus one followed by reverse omega has size aleph one. -/
theorem reverseOmega : #OmegaOnePlusOnePlusReverseOmega = aleph 1 := by
  change #(Option OmegaOne ⊕ ℕ) = _
  rw [mk_sum, lift_id, lift_id, mk_option, omegaOne, mk_nat,
    add_eq_left (aleph0_le_aleph _) (one_le_aleph0.trans (aleph0_le_aleph _)),
    add_eq_left (aleph0_le_aleph _) (aleph0_le_aleph _)]

private theorem basePlank : #(Option OmegaOne × Option ℕ) = aleph 1 := by
  rw [mk_prod, lift_id, lift_id, mk_option, mk_option, omegaOne, mk_nat,
    add_eq_left (aleph0_le_aleph _) (one_le_aleph0.trans (aleph0_le_aleph _)),
    add_eq_left le_rfl one_le_aleph0]
  exact mul_eq_left (aleph0_le_aleph _) (aleph0_le_aleph _) aleph0_ne_zero

/-- Deleting the Tychonoff plank's corner leaves cardinality aleph one. -/
theorem deletedTychonoff : #DeletedTychonoffPlank = aleph 1 := by
  apply le_antisymm
  · exact (mk_set_le _).trans_eq basePlank
  · rw [← omegaOne]
    apply mk_le_of_injective (f := fun x => DeletedTychonoffPlank.mkCoe x (0 : ℕ))
    intro x y h
    have hh := congrArg (fun z : DeletedTychonoffPlank => z.val.1) h
    exact OnePoint.coe_injective hh

/-- Deleting the ordinal Dieudonné plank's corner leaves cardinality aleph one. -/
theorem deletedDieudonne : #DeletedDieudonnePlank = aleph 1 := by
  apply le_antisymm
  · exact (mk_set_le _).trans_eq basePlank
  · rw [← omegaOne]
    apply mk_le_of_injective (f := fun x => DeletedDieudonnePlank.mkSome x (0 : ℕ))
    intro x y h
    have hh := congrArg (fun z : DeletedDieudonnePlank => z.val.1) h
    exact Option.some_injective _ hh

end TopologyByExample.OrdinalCardinalities
