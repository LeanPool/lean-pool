/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CardinalityTransfers

/-!
# Exact continuum cardinality under finite constructions

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
open Cardinal
namespace TopologyByExample.ExactCardinalityTransfers
universe u v
variable {X : Type u} {Y : Type v}

/-- Adding a set of size at most continuum to a continuum-sized set preserves its size. -/
theorem sum_left (hX : CardinalityContinuum X) (hY : #Y ≤ 𝔠) :
    CardinalityContinuum (X ⊕ Y) := by
  unfold CardinalityContinuum at *
  rw [mk_sum, hX, lift_continuum]
  exact add_eq_left aleph0_le_continuum (by simpa only [lift_continuum] using lift_le.2 hY)

/-- Multiplying by a nonempty set of size at most continuum preserves continuum size. -/
theorem prod_left [Nonempty Y] (hX : CardinalityContinuum X) (hY : #Y ≤ 𝔠) :
    CardinalityContinuum (X × Y) := by
  unfold CardinalityContinuum at *
  rw [mk_prod, hX, lift_continuum]
  exact mul_eq_left aleph0_le_continuum
    (by simpa only [lift_continuum] using lift_le.2 hY) (by simp [mk_ne_zero Y])

/-- Sums of two continuum-sized sets have continuum size. -/
theorem sum (hX : CardinalityContinuum X) (hY : CardinalityContinuum Y) :
    CardinalityContinuum (X ⊕ Y) := sum_left hX hY.le

/-- Products of two continuum-sized sets have continuum size. -/
theorem prod (hX : CardinalityContinuum X) (hY : CardinalityContinuum Y) :
    CardinalityContinuum (X × Y) := by
  unfold CardinalityContinuum at *
  rw [mk_prod, hX, hY, lift_continuum, lift_continuum,
    mul_eq_self aleph0_le_continuum]

/-- A smaller summand does not change continuum size. -/
theorem sum_left_less (hX : CardinalityContinuum X) (hY : CardinalityLessThanContinuum Y) :
    CardinalityContinuum (X ⊕ Y) := sum_left hX hY.le

/-- A smaller summand does not change continuum size. -/
theorem sum_right_less (hX : CardinalityLessThanContinuum X) (hY : CardinalityContinuum Y) :
    CardinalityContinuum (X ⊕ Y) := by
  unfold CardinalityContinuum
  rw [mk_congr (Equiv.sumComm X Y)]
  exact sum_left_less hY hX

/-- A nonempty smaller factor does not change continuum size. -/
theorem prod_left_less [Nonempty Y] (hX : CardinalityContinuum X)
    (hY : CardinalityLessThanContinuum Y) : CardinalityContinuum (X × Y) := prod_left hX hY.le

/-- A nonempty smaller factor does not change continuum size. -/
theorem prod_right_less [Nonempty X] (hX : CardinalityLessThanContinuum X)
    (hY : CardinalityContinuum Y) : CardinalityContinuum (X × Y) := by
  unfold CardinalityContinuum
  rw [mk_congr (Equiv.prodComm X Y)]
  exact prod_left_less hY hX

/-- A finite sum of sets smaller than continuum remains smaller than continuum. -/
theorem sum_less (hX : CardinalityLessThanContinuum X) (hY : CardinalityLessThanContinuum Y) :
    CardinalityLessThanContinuum (X ⊕ Y) := by
  unfold CardinalityLessThanContinuum at *
  rw [mk_sum]
  exact add_lt_of_lt aleph0_le_continuum
    (by simpa only [lift_continuum] using lift_lt.2 hX)
    (by simpa only [lift_continuum] using lift_lt.2 hY)

/-- A finite product of sets smaller than continuum remains smaller than continuum. -/
theorem prod_less (hX : CardinalityLessThanContinuum X) (hY : CardinalityLessThanContinuum Y) :
    CardinalityLessThanContinuum (X × Y) := by
  unfold CardinalityLessThanContinuum at *
  rw [mk_prod]
  exact mul_lt_of_lt aleph0_le_continuum
    (by simpa only [lift_continuum] using lift_lt.2 hX)
    (by simpa only [lift_continuum] using lift_lt.2 hY)

/-- Adding one point preserves continuum cardinality. -/
theorem option (hX : CardinalityContinuum X) : CardinalityContinuum (Option X) := by
  unfold CardinalityContinuum at *
  rw [mk_option, hX]
  exact add_eq_left aleph0_le_continuum (one_le_aleph0.trans aleph0_le_continuum)

/-- Adding one point preserves cardinality smaller than continuum. -/
theorem option_less (hX : CardinalityLessThanContinuum X) :
    CardinalityLessThanContinuum (Option X) := by
  unfold CardinalityLessThanContinuum at *
  rw [mk_option]
  exact add_lt_of_lt aleph0_le_continuum hX (one_lt_aleph0.trans aleph0_lt_continuum)

/-- An open extension preserves continuum cardinality. -/
theorem openExtension (hX : CardinalityContinuum X) :
    CardinalityContinuum (OpenExtension X) := option hX

/-- A closed extension preserves continuum cardinality. -/
theorem closedExtension (hX : CardinalityContinuum X) :
    CardinalityContinuum (ClosedExtension X) := option hX

/-- A one-point compactification preserves continuum cardinality. -/
theorem onePoint (hX : CardinalityContinuum X) :
    CardinalityContinuum (OnePoint X) := option hX

/-- An open extension preserves cardinality smaller than continuum. -/
theorem openExtension_less (hX : CardinalityLessThanContinuum X) :
    CardinalityLessThanContinuum (OpenExtension X) := option_less hX

/-- A closed extension preserves cardinality smaller than continuum. -/
theorem closedExtension_less (hX : CardinalityLessThanContinuum X) :
    CardinalityLessThanContinuum (ClosedExtension X) := option_less hX

/-- A one-point compactification preserves cardinality smaller than continuum. -/
theorem onePoint_less (hX : CardinalityLessThanContinuum X) :
    CardinalityLessThanContinuum (OnePoint X) := option_less hX

end TopologyByExample.ExactCardinalityTransfers
