/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.BoxRelations
public import LeanPool.ExponentialGraph.Invariant
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Basify

/-! # A relation with nonzero tangent evaluation and independent multiples -/

@[expose] public section
namespace ExponentialGraph
open MvPolynomial

/-- Polynomials whose exponents in each coordinate are strictly below `k`. -/
noncomputable def boxSpace {n : ℕ} (k : ℕ) : Submodule ℚ (MvPolynomial (Vars n) ℚ) where
  carrier := {P | ∀ e, P.coeff e ≠ 0 → ∀ j, e j < k}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb e hne j
    by_contra h
    have h₁ : a.coeff e = 0 := by by_contra h₁; exact h (ha e h₁ j)
    have h₂ : b.coeff e = 0 := by by_contra h₂; exact h (hb e h₂ j)
    exact hne (by simp [h₁, h₂])
  smul_mem' := by
    intro r a ha e hne j
    apply ha e _ j
    intro h0
    exact hne (by simp [h0])

/-- Exponent vectors of box monomials embedded in the usual polynomial exponents. -/
noncomputable def boxExponent {n k : ℕ} (e : BoxExponents n k) : Vars n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j ↦ (e j : ℕ))

@[simp] theorem boxExponent_apply {n k : ℕ} (e : BoxExponents n k) (j : Vars n) :
    boxExponent e j = (e j : ℕ) := by simp [boxExponent]

private theorem boxExponent_injective {n k : ℕ} : Function.Injective (@boxExponent n k) := by
  intro e e' h
  funext j
  apply Fin.ext
  simpa only [boxExponent_apply] using congrArg (fun d : Vars n →₀ ℕ ↦ d j) h

/-- Each box monomial lies in the corresponding rational subspace. -/
theorem box_monomial_mem {n k : ℕ} (e : BoxExponents n k) :
    monomial (boxExponent e) (1 : ℚ) ∈ boxSpace k := by
  classical
  intro d hd j
  have h : d = boxExponent e := by
    by_contra h
    exact hd (by simp [coeff_monomial, Ne.symm h])
  rw [h, boxExponent_apply]
  exact (e j).isLt

/-- The algebraic evaluation of a box monomial is the product of its coordinate powers. -/
@[simp] theorem aeval_box_monomial {n k : ℕ} (γ : AlgebraicTuple n) (e : BoxExponents n k) :
    aeval (coordinate γ) (monomial (boxExponent e) (1 : ℚ)) = boxMonomial γ e := by
  rw [aeval_monomial, map_one, one_mul, boxMonomial]
  rw [Finsupp.prod_fintype _ _ (by simp)]
  simp only [boxExponent_apply]

/-- Tangent differentiation does not increase any of the exponent bounds. -/
theorem tangent_mem_box {n k : ℕ} (i : Fin n) {P : MvPolynomial (Vars n) ℚ}
    (hP : P ∈ boxSpace k) : tangent i P ∈ boxSpace k := by
  classical
  intro e hne j
  by_contra h
  have h₁ : P.coeff e = 0 := by by_contra h₁; exact h (hP e h₁ j)
  have h₂ : P.coeff (e + Finsupp.single (Sum.inl i) 1) = 0 := by
    by_contra h₂
    have hlt := hP _ h₂ j
    rw [Finsupp.add_apply] at hlt
    omega
  exact hne (by rw [coeff_tangent, h₁, h₂, zero_mul, mul_zero, add_zero])

/-- Failure of independence produces a nonzero polynomial in the evaluation kernel. -/
theorem exists_relation_of_not_independent {n k : ℕ} (γ : AlgebraicTuple n)
    (hl : ¬LinearIndependent ℚ (boxMonomial (k := k) γ)) :
    ∃ P : MvPolynomial (Vars n) ℚ, P ∈ boxSpace k ∧ P ≠ 0 ∧ aeval (coordinate γ) P = 0 := by
  classical
  rw [Fintype.linearIndependent_iff] at hl
  push Not at hl
  obtain ⟨c, hc, e, hne⟩ := hl
  let P := ∑ d : BoxExponents n k, c d • monomial (boxExponent d) (1 : ℚ)
  have hbox : P ∈ boxSpace k := (boxSpace k).sum_mem
    (fun d _ ↦ (boxSpace k).smul_mem (c d) (box_monomial_mem d))
  have he : P.coeff (boxExponent e) = c e := by
    simp only [P, coeff_sum, coeff_smul, coeff_monomial, boxExponent_injective.eq_iff]
    simp
  refine ⟨P, hbox, ?_, ?_⟩
  · intro h
    simp [h] at he
    exact hne he.symm
  · simpa only [P, map_sum, map_smul, aeval_box_monomial] using hc

/-- A nonzero relation in a box, with all `Y` coordinates nonzero, implies
that some relation in the same box has a nonzero tangent derivative there. -/
theorem exists_relation_tangent_ne_zero {n k : ℕ} (γ : AlgebraicTuple n)
    (hα : ∀ j : Fin n, coordinate γ (Sum.inr j) ≠ 0)
    (hl : ¬LinearIndependent ℚ (boxMonomial (k := k) γ)) :
    ∃ (P : MvPolynomial (Vars n) ℚ) (i : Fin n), P ∈ boxSpace k ∧
      aeval (coordinate γ) P = 0 ∧ aeval (coordinate γ) (tangent i P) ≠ 0 := by
  classical
  let T : MvPolynomial (Vars n) ℚ →ₗ[ℚ] tupleField γ := (aeval (coordinate γ)).toLinearMap
  let W := boxSpace k ⊓ T.ker
  obtain ⟨P, hP, hp0, hp⟩ := exists_relation_of_not_independent γ hl
  by_contra hneg
  push Not at hneg
  have hW : ∀ i Q, Q ∈ W → tangent i Q ∈ W := by
    intro i Q hQ
    exact ⟨tangent_mem_box i hQ.1, hneg Q i hQ.1 hQ.2⟩
  obtain ⟨e, hexp, hem⟩ := exists_pureY_monomial W ⟨P, ⟨hP, hp⟩, hp0⟩ hW
  have hm : aeval (coordinate γ) (monomial e (1 : ℚ)) = 0 := hem.2
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)] at hm
  apply (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_) hm
  cases j with
  | inl i => rw [hexp i, pow_zero]; exact one_ne_zero
  | inr i => exact pow_ne_zero _ (hα i)

/-- Multiplying a relation by a smaller box of monomials preserves vanishing,
and their tangent evaluations remain a rationally independent family. -/
theorem independent_tangent_multiples {n k : ℕ} (γ : AlgebraicTuple n)
    (hα : ∀ j : Fin n, coordinate γ (Sum.inr j) ≠ 0)
    (hsmall : LinearIndependent ℚ (boxMonomial (k := k) γ))
    (hlarge : ¬LinearIndependent ℚ (boxMonomial (k := k + 1) γ)) :
    ∃ (P : MvPolynomial (Vars n) ℚ) (i : Fin n), P ∈ boxSpace (k + 1) ∧
      (∀ e : BoxExponents n k,
        P * monomial (boxExponent e) (1 : ℚ) ∈ boxSpace (2 * k) ∧
        aeval (coordinate γ) (P * monomial (boxExponent e) (1 : ℚ)) = 0) ∧
      LinearIndependent ℚ (fun e : BoxExponents n k ↦
        aeval (coordinate γ) (tangent i (P * monomial (boxExponent e) (1 : ℚ)))) := by
  classical
  obtain ⟨P, i, hP, hz, hq⟩ := exists_relation_tangent_ne_zero γ hα hlarge
  refine ⟨P, i, hP, ?_, ?_⟩
  · intro e
    constructor
    · intro d hd j
      obtain ⟨s, hs, t, ht, rfl⟩ := Finset.mem_add.mp (support_mul _ _ (mem_support_iff.mpr hd))
      have hs' := hP s (mem_support_iff.mp hs) j
      have ht' := (box_monomial_mem e) t (mem_support_iff.mp ht) j
      rw [Finsupp.add_apply]
      omega
    · simp [hz]
  · have hval (e : BoxExponents n k) :
        aeval (coordinate γ) (tangent i (P * monomial (boxExponent e) (1 : ℚ))) =
          aeval (coordinate γ) (tangent i P) * boxMonomial γ e := by
      rw [tangent_mul, map_add, map_mul, map_mul, hz, zero_mul, add_zero, aeval_box_monomial]
    simp only [hval]
    rw [Fintype.linearIndependent_iff] at hsmall ⊢
    intro c hsum j
    apply hsmall c _ j
    have heq : ∑ e, c e • (aeval (coordinate γ) (tangent i P) * boxMonomial γ e) =
        aeval (coordinate γ) (tangent i P) * ∑ e, c e • boxMonomial γ e := by
      simp only [Finset.mul_sum, Algebra.smul_def]
      apply Finset.sum_congr rfl
      intro e _
      ring
    rw [heq, mul_eq_zero] at hsum
    exact hsum.resolve_left hq

end ExponentialGraph
