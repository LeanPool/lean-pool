/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Associated

/-!
# T5  The waste inequality

`waste` : let `P` be a finite set of primes, each dividing `∏v`, and `N_L = ∏ P`.  If `g ≥ 1`
divides the coordinates `v_i`, `i ∈ M`, with `|M| = m ≥ 1`, then `N_L * g^(m-1) ≤ ∏v`.

`waste_log` : `log N_L + (m - 1) log g ≤ log ∏v`.

Proof (a variant of the hint that avoids the squarefree API): split `P` into the primes dividing
`g` (`P₁`) and the others (`P₂`).  `∏P₁ ∣ g`, so `∏P₁ ≤ g`; `∏P₂` is coprime to `g^m`, and both
divide `∏v`, so `g^m * ∏P₂ ≤ ∏v`.  Hence `∏P * g^(m-1) = ∏P₁ * ∏P₂ * g^(m-1) ≤ g^m * ∏P₂ ≤ ∏v`.
-/

@[expose] public section

namespace LonelyRunner

/-- **Waste inequality (T5).** -/
theorem waste {K : ℕ} (v : Fin K → ℕ) (hv : ∀ i, 0 < v i) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ q ∣ ∏ i, v i) (g : ℕ) (hg : 1 ≤ g)
    (M : Finset (Fin K)) (hM : ∀ i ∈ M, g ∣ v i) (hm : 1 ≤ M.card) :
    (∏ q ∈ P, q) * g ^ (M.card - 1) ≤ ∏ i, v i := by
  have hNpos : 0 < ∏ i, v i := Finset.prod_pos (fun i _ => hv i)
  -- `g^m ∣ ∏ v`
  have h1 : g ^ M.card ∣ ∏ i, v i := by
    have a : (∏ _i ∈ M, g) ∣ ∏ i ∈ M, v i := Finset.prod_dvd_prod_of_dvd _ _ hM
    rw [Finset.prod_const] at a
    exact a.trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ M))
  -- split `P` according to divisibility of `g`
  have hsplit : (∏ q ∈ P.filter (fun q => q ∣ g), q) * ∏ q ∈ P.filter (fun q => ¬ q ∣ g), q
      = ∏ q ∈ P, q :=
    Finset.prod_filter_mul_prod_filter_not P (fun q => q ∣ g) (fun q => q)
  have h2 : (∏ q ∈ P.filter (fun q => q ∣ g), q) ∣ g :=
    Finset.prod_primes_dvd g (fun q hq => (hP q (Finset.mem_filter.mp hq).1).1.prime)
      (fun q hq => (Finset.mem_filter.mp hq).2)
  have h2' : (∏ q ∈ P.filter (fun q => q ∣ g), q) ≤ g := Nat.le_of_dvd (by omega) h2
  have h3 : (∏ q ∈ P.filter (fun q => ¬ q ∣ g), q) ∣ ∏ i, v i :=
    Finset.prod_primes_dvd _ (fun q hq => (hP q (Finset.mem_filter.mp hq).1).1.prime)
      (fun q hq => (hP q (Finset.mem_filter.mp hq).1).2)
  have hcop : Nat.Coprime (g ^ M.card) (∏ q ∈ P.filter (fun q => ¬ q ∣ g), q) := by
    refine Finset.prod_induction (fun q => q) (Nat.Coprime (g ^ M.card)) ?_ ?_ ?_
    · intro a b ha hb
      exact Nat.Coprime.mul_right ha hb
    · exact Nat.coprime_one_right _
    · intro q hq
      have hq' := Finset.mem_filter.mp hq
      exact (Nat.Coprime.pow_right _
        ((Nat.Prime.coprime_iff_not_dvd (hP q hq'.1).1).mpr hq'.2)).symm
  have h4 : g ^ M.card * ∏ q ∈ P.filter (fun q => ¬ q ∣ g), q ≤ ∏ i, v i :=
    Nat.le_of_dvd hNpos (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h1 h3)
  have hpow : g ^ M.card = g * g ^ (M.card - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  calc (∏ q ∈ P, q) * g ^ (M.card - 1)
      = (∏ q ∈ P.filter (fun q => q ∣ g), q) *
          ((∏ q ∈ P.filter (fun q => ¬ q ∣ g), q) * g ^ (M.card - 1)) := by
        rw [← hsplit]; ring
    _ ≤ g * ((∏ q ∈ P.filter (fun q => ¬ q ∣ g), q) * g ^ (M.card - 1)) :=
        Nat.mul_le_mul_right _ h2'
    _ = g ^ M.card * ∏ q ∈ P.filter (fun q => ¬ q ∣ g), q := by
        rw [hpow]; ring
    _ ≤ ∏ i, v i := h4

/-- Logarithmic form: `log N_L + (m - 1) log g ≤ log ∏v`. -/
theorem waste_log {K : ℕ} (v : Fin K → ℕ) (hv : ∀ i, 0 < v i) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ q ∣ ∏ i, v i) (g : ℕ) (hg : 1 ≤ g)
    (M : Finset (Fin K)) (hM : ∀ i ∈ M, g ∣ v i) (hm : 1 ≤ M.card) :
    Real.log ((∏ q ∈ P, q : ℕ) : ℝ) + ((M.card : ℝ) - 1) * Real.log (g : ℝ)
      ≤ Real.log ((∏ i, v i : ℕ) : ℝ) := by
  have h := waste v hv P hP g hg M hM hm
  have hPpos : 0 < ∏ q ∈ P, q := Finset.prod_pos (fun q hq => (hP q hq).1.pos)
  have hgpos : 0 < g := by omega
  have hPne : ((∏ q ∈ P, q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hPpos.ne'
  have hgne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hgpos.ne'
  have hle : (((∏ q ∈ P, q) * g ^ (M.card - 1) : ℕ) : ℝ) ≤ ((∏ i, v i : ℕ) : ℝ) := by
    exact_mod_cast h
  have hpos : (0 : ℝ) < (((∏ q ∈ P, q) * g ^ (M.card - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hPpos (pow_pos hgpos _)
  have hlog := Real.log_le_log hpos hle
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul hPne (pow_ne_zero _ hgne), Real.log_pow,
    Nat.cast_sub hm, Nat.cast_one] at hlog
  exact hlog

end LonelyRunner
