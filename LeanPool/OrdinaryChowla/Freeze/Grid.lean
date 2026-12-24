/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Freeze.Coordinates
import Mathlib.Tactic.Ring

/-! # Integer arguments of a rational vector polynomial -/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial Finset
open scoped TensorProduct BigOperators

namespace Chowla.Freeze
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d q : ℕ}
  {D : RationalFilteredNilmanifold L s d} {g : Poly D}

lemma grid_coeff (hg : D.filtration.PolynomialRationalGrid D.basis wt q g)
    (k : Fin d) (α : Unit →₀ ℕ) :
    ∃ u : ℤ, (u : ℝ) = (q : ℝ) * (coord D g k).coeff α := by
  obtain ⟨a, ha⟩ := hg
  refine ⟨a (α, k), ?_⟩
  rw [coord, coeff_coordinate]
  exact congrFun ha (α, k)

lemma grid_value (hg : D.filtration.PolynomialRationalGrid D.basis wt q g) (x : ℕ) :
    (D.basis.baseChange ℝ).equivFun (valAt D x g).coord ∈ realDenominatorGrid q := by
  classical
  choose a ha using grid_coeff hg
  refine ⟨fun k => ∑ α ∈ (coord D g k).support, a k α * (x : ℤ) ^ α (), ?_⟩
  funext k
  change (((∑ α ∈ (coord D g k).support, a k α * (x : ℤ) ^ α ()) : ℤ) : ℝ) =
    (q : ℝ) * (D.basis.baseChange ℝ).repr (valAt D x g).coord k
  rw [coord_value, MvPolynomial.eval_eq', mul_sum]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Fintype.prod_unique]
  refine sum_congr rfl (fun α _ => ?_)
  rw [ha k α]
  ring

lemma coord_rational (hq : 0 < q) (hg : D.filtration.PolynomialRationalGrid D.basis wt q g)
    (k : Fin d) :
    ∃ P : MvPolynomial Unit ℚ, P.totalDegree ≤ s ∧ (∀ α, (P.coeff α).den ∣ q) ∧
      P.map (algebraMap ℚ ℝ) = coord D g k := by
  classical
  choose u hu using grid_coeff hg k
  let P := ∑ α ∈ (coord D g k).support, MvPolynomial.monomial α ((u α : ℚ) / q)
  have hcoeff (α : Unit →₀ ℕ) :
      P.coeff α = if α ∈ (coord D g k).support then (u α : ℚ) / q else 0 := by
    simp [P, MvPolynomial.coeff_monomial]
  have heq : P.map (algebraMap ℚ ℝ) = coord D g k := by
    ext α
    rw [MvPolynomial.coeff_map, hcoeff]
    split_ifs with h
    · rw [map_div₀, map_intCast, map_natCast]
      exact (div_eq_iff (Nat.cast_ne_zero.mpr hq.ne')).mpr
        ((hu α).trans (mul_comm _ _))
    · rw [map_zero, MvPolynomial.notMem_support_iff.mp h]
  refine ⟨P, ?_, ?_, heq⟩
  · have ht := coord_degree D g k
    rw [← heq, MvPolynomial.totalDegree,
      MvPolynomial.support_map_of_injective _ (algebraMap ℚ ℝ).injective] at ht
    exact ht
  intro α
  rw [hcoeff]
  split_ifs
  · have hd := Rat.den_dvd (u α) (q : ℤ)
    rw [Rat.divInt_eq_div, Int.cast_natCast] at hd
    exact Int.natCast_dvd_natCast.mp hd
  · simp

end Chowla.Freeze
