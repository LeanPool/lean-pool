/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Monomial invariants under independent unit changes

A dimension matrix records the exponents of base units in each quantity.
The dimensionless monomials are exactly the integer exponent vectors in
its kernel. Necessity can be tested by doubling each base unit independently.
This is a monomial form of Buckingham's dimensional analysis
(https://doi.org/10.1103/PhysRev.4.345).
-/

open scoped BigOperators

public section

namespace LeanPool.ScaleBridge

/-- Positive rational quantities and unit scale factors. -/
abbrev PositiveRat := {q : ℚ // 0 < q}

variable {Quantity Unit : Type} [Fintype Quantity] [Fintype Unit]

/-- The exponent of a base unit in the rescaled monomial. -/
def unitDegree (dimension : Unit → Quantity → ℤ) (exponent : Quantity → ℤ)
    (unit : Unit) : ℤ := ∑ i, dimension unit i * exponent i

/-- Evaluate an integer-exponent monomial on positive rational quantities. -/
def unitMonomial (exponent : Quantity → ℤ) (x : Quantity → PositiveRat) :
    PositiveRat := ∏ i, (x i) ^ exponent i

/-- Rescale a quantity by the unit factors raised to its dimension exponents. -/
def rescaleUnits (dimension : Unit → Quantity → ℤ) (scale : Unit → PositiveRat)
    (x : Quantity → PositiveRat) (i : Quantity) : PositiveRat :=
  x i * ∏ j, (scale j) ^ dimension j i

/-- The dimension matrix sends a monomial's exponents to its unit scaling exponents. -/
theorem unitMonomial_rescale (dimension : Unit → Quantity → ℤ) (exponent : Quantity → ℤ)
    (scale : Unit → PositiveRat) (x : Quantity → PositiveRat) :
    unitMonomial exponent (rescaleUnits dimension scale x) =
      unitMonomial exponent x * ∏ j, (scale j) ^ unitDegree dimension exponent j := by
  unfold rescaleUnits unitMonomial unitDegree
  simp_rw [mul_zpow, ← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_comm (f := fun i j =>
    scale j ^ (dimension j i * exponent i))]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by
    generalize (Finset.univ : Finset Quantity) = quantities
    classical
    induction quantities using Finset.induction_on with
    | empty => simp
    | @insert i quantities hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add, ih]

/-- Monomials invariant under every independent unit rescaling have exponent vector in the
dimension matrix kernel, and conversely. -/
theorem unitMonomial_invariant_iff (dimension : Unit → Quantity → ℤ)
    (exponent : Quantity → ℤ) :
    (∀ (scale : Unit → PositiveRat) (x : Quantity → PositiveRat),
      unitMonomial exponent (rescaleUnits dimension scale x) = unitMonomial exponent x) ↔
      ∀ j, unitDegree dimension exponent j = 0 := by
  classical
  constructor
  · intro hinvariant j
    let two : PositiveRat := ⟨2, by norm_num⟩
    let scale : Unit → PositiveRat := Function.update (fun _ => 1) j two
    have h := hinvariant scale (fun _ => 1)
    rw [unitMonomial_rescale] at h
    have hall : (∏ k, scale k ^ unitDegree dimension exponent k) = 1 :=
      mul_left_cancel (h.trans (mul_one _).symm)
    have hprod :
        (∏ k, scale k ^ unitDegree dimension exponent k) =
          two ^ unitDegree dimension exponent j := by
      rw [Finset.prod_eq_single j]
      · simp [scale]
      · intro k _ hkj
        simp [scale, hkj]
      · simp
    rw [hprod] at hall
    have htwo := congrArg Subtype.val hall
    change ((two ^ unitDegree dimension exponent j : PositiveRat) : ℚ) =
      ((1 : PositiveRat) : ℚ) at htwo
    rw [Positive.coe_zpow] at htwo
    change (2 : ℚ) ^ unitDegree dimension exponent j = 1 at htwo
    exact (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).mp htwo
  · intro h scale x
    simp [unitMonomial_rescale, h]

/-- Mass divided by density and cubed length is invariant under independent mass and length unit
changes. Quantities are ordered as mass, density, length. -/
theorem mass_density_length_monomial_invariant
    (scale : Fin 2 → PositiveRat) (x : Fin 3 → PositiveRat) :
    unitMonomial ![1, -1, -3] (rescaleUnits ![![1, 1, 0], ![0, -3, 1]] scale x) =
      unitMonomial ![1, -1, -3] x := by
  refine (unitMonomial_invariant_iff _ _).2 ?_ scale x
  intro j
  fin_cases j <;> norm_num [unitDegree, Fin.sum_univ_succ]

end LeanPool.ScaleBridge
