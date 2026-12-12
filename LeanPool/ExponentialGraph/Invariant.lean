/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.Tangent
import Mathlib.Tactic.ReduceModChar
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

/-! # A monomial in a tangent-invariant subspace -/

public section
namespace ExponentialGraph
open MvPolynomial

private def exponentWeight {n : ℕ} (e : Vars n →₀ ℕ) : ℕ := ∑ j, e j

private theorem weight_add_single {n : ℕ} (e : Vars n →₀ ℕ) (j : Vars n) :
    exponentWeight (e + Finsupp.single j 1) = exponentWeight e + 1 := by
  classical
  simp [exponentWeight, Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply]

private theorem coeff_add_single_eq_zero_of_eigen {n : ℕ} (i : Fin n)
    (P : MvPolynomial (Vars n) ℚ) (b : ℕ) (h : tangent i P = C (b : ℚ) * P)
    (e : Vars n →₀ ℕ) (he : e (Sum.inr i) ≠ b) : P.coeff e = 0 := by
  classical
  let f : ℕ → Vars n →₀ ℕ := fun t ↦ e + Finsupp.single (Sum.inl i) t
  have hdiag (t : ℕ) : f t (Sum.inr i) = e (Sum.inr i) := by simp [f]
  have hstep (t : ℕ) : f t + Finsupp.single (Sum.inl i) 1 = f (t + 1) := by
    ext j
    by_cases hj : j = Sum.inl i <;> simp [f, hj, add_assoc]
  have hrec (t : ℕ) : P.coeff (f (t + 1)) = 0 → P.coeff (f t) = 0 := by
    intro hz
    have hc := congrArg (fun Q : MvPolynomial (Vars n) ℚ ↦ Q.coeff (f t)) h
    rw [coeff_tangent, coeff_C_mul, hstep, hz, zero_mul, zero_add, hdiag] at hc
    by_contra hne
    have hcast : (e (Sum.inr i) : ℚ) = (b : ℚ) := mul_right_cancel₀ hne hc
    exact he (by exact_mod_cast hcast)
  let Pmax := P.support.sup (fun d ↦ d (Sum.inl i))
  have hz : P.coeff (f (Pmax + 1)) = 0 := by
    by_contra hne
    have hm := Finset.le_sup (f := fun d : Vars n →₀ ℕ ↦ d (Sum.inl i))
      (mem_support_iff.mpr hne)
    change f (Pmax + 1) (Sum.inl i) ≤ Pmax at hm
    simp [f] at hm
    omega
  have hdown : ∀ j ≤ Pmax + 1, P.coeff (f j) = 0 := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self => exact hz
    | of_succ j hj ih => exact hrec j ih
  simpa [f] using hdown 0 (Nat.zero_le _)

private theorem x_exponent_eq_zero_of_eigen {n : ℕ} {P : MvPolynomial (Vars n) ℚ}
    {i : Fin n} {b : ℕ} (h : tangent i P = C (b : ℚ) * P)
    {e : Vars n →₀ ℕ} (he : P.coeff e ≠ 0) (hY : e (Sum.inr i) = b) : e (Sum.inl i) = 0 := by
  classical
  by_contra hX
  let d := e - Finsupp.single (Sum.inl i) 1
  have hd : d + Finsupp.single (Sum.inl i) 1 = e := Finsupp.sub_add_single_one_cancel hX
  have hdiag : d (Sum.inr i) = b := by simpa [d, Finsupp.single_apply] using hY
  have hc := congrArg (fun Q : MvPolynomial (Vars n) ℚ ↦ Q.coeff d) h
  rw [coeff_tangent, coeff_C_mul, hd, hdiag] at hc
  have hnon : (0 : ℚ) < (d (Sum.inl i) : ℚ) + 1 := by positivity
  have hz : P.coeff e * ((d (Sum.inl i) : ℚ) + 1) = 0 := by linarith only [hc]
  exact (mul_ne_zero he hnon.ne') hz

private theorem support_tangent_sub {n : ℕ} (i : Fin n) (P : MvPolynomial (Vars n) ℚ)
    (b : ℕ) (e : Vars n →₀ ℕ) :
    (tangent i P - C (b : ℚ) * P).coeff e =
      P.coeff (e + Finsupp.single (Sum.inl i) 1) * ((e (Sum.inl i) : ℚ) + 1) +
      ((e (Sum.inr i) : ℚ) - (b : ℚ)) * P.coeff e := by
  rw [coeff_sub, coeff_tangent, coeff_C_mul]
  ring

/-- A nonzero rational linear subspace invariant under all tangent operators
contains a monomial with no `X` factors. -/
theorem exists_pureY_monomial {n : ℕ} (W : Submodule ℚ (MvPolynomial (Vars n) ℚ))
    (hne : ∃ P ∈ W, P ≠ 0) (hW : ∀ i P, P ∈ W → tangent i P ∈ W) :
    ∃ e : Vars n →₀ ℕ, (∀ i, e (Sum.inl i) = 0) ∧ monomial e 1 ∈ W := by
  classical
  let deg := fun P : MvPolynomial (Vars n) ℚ ↦ P.support.sup exponentWeight
  let top := fun P : MvPolynomial (Vars n) ℚ ↦ P.support.filter (fun e ↦ exponentWeight e = deg P)
  have hD : ∃ D, ∃ P ∈ W, P ≠ 0 ∧ deg P = D := by
    obtain ⟨P, hp, h0⟩ := hne
    exact ⟨deg P, P, hp, h0, rfl⟩
  let D := Nat.find hD
  have hT : ∃ T, ∃ P ∈ W, P ≠ 0 ∧ deg P = D ∧ (top P).card = T := by
    obtain ⟨P, hp, h0, hd⟩ := Nat.find_spec hD
    exact ⟨(top P).card, P, hp, h0, hd, rfl⟩
  obtain ⟨P, hp, h0, hd, ht⟩ := Nat.find_spec hT
  obtain ⟨e, he, hEd⟩ := Finset.exists_mem_eq_sup (f := exponentWeight) P.support
    (show P.support.Nonempty from support_nonempty.mpr h0)
  have hEt : e ∈ top P := Finset.mem_filter.mpr ⟨he, hEd.symm⟩
  have hec : P.coeff e ≠ 0 := mem_support_iff.mp he
  have hce (i : Fin n) : tangent i P = C ((e (Sum.inr i) : ℕ) : ℚ) * P := by
    let Q := tangent i P - C ((e (Sum.inr i) : ℕ) : ℚ) * P
    have hQ : Q ∈ W := W.sub_mem (hW i P hp) (by rw [← smul_eq_C_mul]; exact W.smul_mem _ hp)
    suffices Q = 0 from sub_eq_zero.mp this
    by_contra hQ0
    have hdeg (d : Vars n →₀ ℕ) (hgt : deg P < exponentWeight d) : Q.coeff d = 0 := by
      have h1 : P.coeff d = 0 := notMem_support_iff.mp
        (fun hm ↦ hgt.not_ge (Finset.le_sup (f := exponentWeight) hm))
      have h2 : P.coeff (d + Finsupp.single (Sum.inl i) 1) = 0 := notMem_support_iff.mp (by
        intro hm
        have hh := Finset.le_sup (f := exponentWeight) hm (s := P.support)
        rw [weight_add_single] at hh
        exact hgt.not_ge (by simpa [deg] using (Nat.le_succ _).trans hh))
      rw [show Q.coeff d = _ from support_tangent_sub i P _ d, h1, h2, zero_mul, mul_zero, add_zero]
    have hle : deg Q ≤ deg P := Finset.sup_le fun d hd ↦
      le_of_not_gt (fun hz ↦ (mem_support_iff.mp hd) (hdeg d hz))
    have heq : deg Q = D := by
      have hmin : D ≤ deg Q := Nat.find_min' hD ⟨Q, hQ, hQ0, rfl⟩
      exact le_antisymm (hd ▸ hle) hmin
    have hstrict : top Q ⊆ (top P).erase e := by
      intro d hdt
      obtain ⟨hds, hde⟩ := Finset.mem_filter.mp hdt
      have hde' : exponentWeight d = deg P := hde.trans (heq.trans hd.symm)
      have h2 : P.coeff (d + Finsupp.single (Sum.inl i) 1) = 0 := notMem_support_iff.mp (by
        intro hm
        have hh : exponentWeight (d + Finsupp.single (Sum.inl i) 1) ≤ deg P :=
          Finset.le_sup (f := exponentWeight) hm
        rw [weight_add_single, hde'] at hh
        omega)
      have hc := mem_support_iff.mp hds
      rw [show Q.coeff d = _ from support_tangent_sub i P _ d, h2, zero_mul, zero_add,
        mul_ne_zero_iff] at hc
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨mem_support_iff.mpr hc.2, hde'⟩⟩
      intro hE
      subst d
      exact hc.1 (sub_self _)
    have hlt : (top Q).card < (top P).card :=
      (Finset.card_le_card hstrict).trans_lt (Finset.card_erase_lt_of_mem hEt)
    have hmin := Nat.find_min' hT ⟨Q, hQ, hQ0, heq, rfl⟩
    exact (ht ▸ hlt).not_ge hmin
  have hmono : ∀ d ∈ P.support, d = e := by
    intro d hm
    have hdc := mem_support_iff.mp hm
    have hY (i : Fin n) : d (Sum.inr i) = e (Sum.inr i) :=
      not_not.mp (fun hn ↦ hdc (coeff_add_single_eq_zero_of_eigen i P _ (hce i) d hn))
    have hX (i : Fin n) : d (Sum.inl i) = 0 := x_exponent_eq_zero_of_eigen (hce i) hdc (hY i)
    have hXe (i : Fin n) : e (Sum.inl i) = 0 := x_exponent_eq_zero_of_eigen (hce i) hec rfl
    ext j
    cases j with
    | inl i => exact (hX i).trans (hXe i).symm
    | inr i => exact hY i
  have hpmono : P = monomial e (P.coeff e) :=
    eq_monomial_of_support_subset_singleton hmono
  have hXe (i : Fin n) : e (Sum.inl i) = 0 := x_exponent_eq_zero_of_eigen (hce i) hec rfl
  refine ⟨e, hXe, ?_⟩
  let a := P.coeff e
  have hw : a⁻¹ • P ∈ W := W.smul_mem _ hp
  have hp' : P = monomial e a := hpmono
  rw [hp', smul_monomial, smul_eq_mul, inv_mul_cancel₀ (show a ≠ 0 from hec)] at hw
  exact hw

end ExponentialGraph
