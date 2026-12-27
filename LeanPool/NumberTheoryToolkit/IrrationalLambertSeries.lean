/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import LeanPool.LinearAlgebraCombinatoricsAndAnalysis.QBinomial
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Irrationality of the sum of `1 / (qᵏ - 1)`

For every integer `q ≥ 2` the sum of `1 / (qᵏ - 1)` over `k ≥ 1` is irrational. For `q = 2` this is
the Erdős–Borwein constant `1 + 1/3 + 1/7 + 1/15 + …`, whose irrationality is due to P. Erdős
(1948). P. B. Borwein (1992) proved the irrationality for a wider class of series.

The proof uses rational approximations. The function
`(T - q)⋯(T - qⁿ) / (Tⁿ (T - 1)(q T - 1)⋯(qⁿ T - 1))` is summed over `T = q, q², q³, …`. Its
partial fractions give `a S - b`, where `S` is the series, and `a` and `b` become integers on
multiplication by the square of `(q - 1)⋯(qⁿ - 1)`. The sum is positive, and with that factor it
is at most `2 / 2ⁿ`.

## Main statements

* `irrational_tsum_one_div_pow_sub_one`: the series is irrational for every integer `q ≥ 2`.

## References

* P. Erdős, *On arithmetical properties of Lambert series*, J. Indian Math. Soc. 12 (1948), 63–66.
* P. B. Borwein, *On the irrationality of certain series*, Math. Proc. Cambridge Philos. Soc. 112
  (1992), 141–146.
* L. Euler, *De plurimis quantitatibus transcendentibus* (E565), § 2, where the irrationality is
  asserted for `q = 2` without proof.
-/

public section

open Finset Polynomial

namespace ErdosBorwein

/-- The subring of integers in `ℝ`. -/
private abbrev integers : Subring ℝ := (Int.castRingHom ℝ).range

private theorem intCast_mem_integers (z : ℤ) : (z : ℝ) ∈ integers := ⟨z, rfl⟩

private theorem natCast_mem_integers (z : ℕ) : (z : ℝ) ∈ integers := ⟨z, by simp⟩

/-- The product `(q − 1)(Q² − 1)⋯(Qⁿ − 1)`. -/
private def powProduct (q : ℤ) (n : ℕ) : ℤ := ∏ i ∈ range n, (q ^ (i + 1) - 1)

private theorem powProduct_succ (q : ℤ) (n : ℕ) :
    powProduct q (n + 1) = powProduct q n * (q ^ (n + 1) - 1) :=
  prod_range_succ _ _

/-- The Gaussian binomial coefficient in terms of the products `(q - 1)⋯(qⁿ - 1)`. -/
private theorem qBinomial_mul_powProduct (q : ℤ) (s : ℕ) : ∀ j m : ℕ, j + m = s →
    qBinomial q (j + m) j * (powProduct q j * powProduct q m) =
      powProduct q (j + m) := by
  induction s with
  | zero =>
    intro j m h
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ m = 0 := by lia
    simp [powProduct]
  | succ s ih =>
    intro j m h
    rcases j with _ | j
    · simp [powProduct]
    have first := ih j m (by lia)
    rw [show j + 1 + m = (j + m) + 1 by ring, qBinomial_succ_succ,
      powProduct_succ q (j + m)]
    rcases m with _ | m
    · rw [qBinomial_eq_zero_of_lt q (by lia : j + 0 < j + 1), powProduct_succ q j]
      simp only [add_zero] at first ⊢
      linear_combination (q ^ (j + 1) - 1) * first
    have second := ih (j + 1) m (by lia)
    rw [show j + 1 + m = j + (m + 1) by ring, powProduct_succ q j] at second
    rw [powProduct_succ q m] at first ⊢
    rw [powProduct_succ q j]
    linear_combination (q ^ (j + 1) - 1) * first + q ^ (j + 1) * (q ^ (m + 1) - 1) * second

/-- The product `(q - 1)⋯(qʲ - 1) (q - 1)⋯(qᵐ - 1)` divides `(q - 1)⋯(qʲ⁺ᵐ - 1)`. -/
private theorem powProduct_mul_dvd (q : ℤ) (j m : ℕ) :
    powProduct q j * powProduct q m ∣ powProduct q (j + m) :=
  ⟨_, by rw [← qBinomial_mul_powProduct q _ j m rfl, mul_comm]⟩

/-- Each factor divides the product. -/
private theorem pow_sub_one_dvd_powProduct (q : ℤ) {n s : ℕ} (h0 : 0 < s) (h : s ≤ n) :
    q ^ s - 1 ∣ powProduct q n := by
  obtain ⟨i, rfl⟩ : ∃ i, s = i + 1 := ⟨s - 1, by lia⟩
  exact dvd_prod_of_mem (fun i ↦ q ^ (i + 1) - 1) (mem_range.2 (by lia))

/-- Division of `P` by `E` according to the increasing powers. -/
private theorem exists_eq_mul_add_X_pow_mul (P E : ℤ[X]) (hE : IsUnit (E.coeff 0)) (n : ℕ) :
    ∃ B W : ℤ[X], B.degree < n ∧ P = E * B + X ^ n * W := by
  obtain ⟨u, hu⟩ := hE
  induction n with
  | zero => exact ⟨0, P, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨B, W, hB, h⟩ := ih
    set c : ℤ := (↑u⁻¹ : ℤ) * W.coeff 0 with hc
    have hd : X ∣ W - E * C c := by
      rw [X_dvd_iff, coeff_sub, coeff_mul_C, ← hu, hc, ← mul_assoc, Units.mul_inv, one_mul,
        sub_self]
    obtain ⟨V, hV⟩ := hd
    refine ⟨B + C c * X ^ n, V, ?_, ?_⟩
    · refine (degree_add_le _ _).trans_lt (max_lt (hB.trans (by exact_mod_cast n.lt_succ_self)) ?_)
      exact (degree_C_mul_X_pow_le n c).trans_lt (by exact_mod_cast n.lt_succ_self)
    · rw [h, pow_succ]
      linear_combination X ^ n * hV

variable {q : ℕ}

private theorem one_lt_pow_succ (hq : 2 ≤ q) (i : ℕ) : (1 : ℝ) < (q : ℝ) ^ (i + 1) :=
  one_lt_pow₀ (by exact_mod_cast hq) (by lia)

/-- The sum of `1/(Qᵏ − 1)` for `k ≥ 1`. -/
private noncomputable def lambertSum (q : ℕ) : ℝ := ∑' k : ℕ, 1 / ((q : ℝ) ^ (k + 1) - 1)

/-- `Qᵐ⁺¹ − 1 ≥ Qᵐ`. -/
private theorem pow_le_pow_succ_sub_one (hq : 2 ≤ q) (m : ℕ) :
    (q : ℝ) ^ m ≤ (q : ℝ) ^ (m + 1) - 1 := by
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (1 : ℝ) ≤ (q : ℝ) ^ m := one_le_pow₀ (by linarith)
  rw [pow_succ]
  nlinarith

private theorem summable_one_div_pow_sub_one (hq : 2 ≤ q) :
    Summable fun k : ℕ ↦ 1 / ((q : ℝ) ^ (k + 1) - 1) := by
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    (summable_geometric_of_lt_one (r := (q : ℝ)⁻¹) (by positivity)
      (inv_lt_one_of_one_lt₀ (by linarith)))
  · exact one_div_nonneg.2 (by linarith [one_lt_pow_succ hq k])
  · rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_succ_sub_one hq k)

/-- The numerator `(T − q)⋯(T − Qⁿ)`. -/
private noncomputable def numerator (q n : ℕ) : ℤ[X] := ∏ i ∈ range n, (X - C ((q : ℤ) ^ (i + 1)))

/-- The denominator `(T − 1)(QT − 1)⋯(QⁿT − 1)`. -/
private noncomputable def denominator (q n : ℕ) : ℤ[X] :=
  ∏ j ∈ range (n + 1), (C ((q : ℤ) ^ j) * X - 1)

/-- The value at a real number. -/
private noncomputable abbrev realEval (F : ℤ[X]) (T : ℝ) : ℝ := F.eval₂ (Int.castRingHom ℝ) T

private theorem realEval_numerator (n : ℕ) (T : ℝ) :
    realEval (numerator q n) T = ∏ i ∈ range n, (T - (q : ℝ) ^ (i + 1)) := by
  simp [numerator, eval₂_finsetProd, eval₂_pow]

private theorem realEval_denominator (n : ℕ) (T : ℝ) :
    realEval (denominator q n) T = ∏ j ∈ range (n + 1), ((q : ℝ) ^ j * T - 1) := by
  simp [denominator, eval₂_finsetProd, eval₂_pow]

private theorem isUnit_denominator_coeff_zero (n : ℕ) : IsUnit ((denominator q n).coeff 0) := by
  rw [coeff_zero_eq_eval_zero, denominator, eval_prod]
  simp

/-- The coefficients of the partial fractions. -/
private noncomputable def coefficient (q n : ℕ) (W : ℤ[X]) (j : ℕ) : ℝ :=
  realEval W ((q : ℝ) ^ j)⁻¹ / ∏ l ∈ (range (n + 1)).erase j, ((q : ℝ) ^ l * ((q : ℝ) ^ j)⁻¹ - 1)

/-- The partial fractions, by Lagrange's interpolation. -/
private theorem realEval_div_denominator (hq : 2 ≤ q) {n : ℕ} {W : ℤ[X]} (hW : W.natDegree ≤ n)
    {T : ℝ} (hT : 1 < T) : realEval W T / realEval (denominator q n) T =
      ∑ j ∈ range (n + 1), coefficient q n W j * (1 / ((q : ℝ) ^ j * T - 1)) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 : ∀ j : ℕ, (q : ℝ) ^ j ≠ 0 := fun j ↦ by positivity
  have hne : ∀ j : ℕ, (q : ℝ) ^ j * T - 1 ≠ 0 := fun j ↦ by
    have : (1 : ℝ) ≤ (q : ℝ) ^ j := one_le_pow₀ hq1.le
    nlinarith
  have hinj : Set.InjOn (fun j : ℕ ↦ ((q : ℝ) ^ j)⁻¹) (range (n + 1)) := fun a _ b _ h ↦
    pow_right_injective₀ (by linarith) hq1.ne' (inv_injective h)
  have hL := Lagrange.eq_interpolate (f := W.map (Int.castRingHom ℝ)) hinj (by
    rw [card_range]
    exact degree_map_le.trans_lt (degree_le_natDegree.trans_lt (by exact_mod_cast by lia)))
  have hL' := congrArg (eval T) hL
  rw [Lagrange.interpolate_apply, eval_finsetSum, eval_map] at hL'
  rw [realEval, hL', sum_div]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [eval_mul, eval_C, eval_map, Lagrange.basis, eval_prod, realEval_denominator,
    ← mul_prod_erase _ _ hj, coefficient]
  have hd : ∏ l ∈ (range (n + 1)).erase j, eval T (Lagrange.basisDivisor ((q : ℝ) ^ j)⁻¹
      ((q : ℝ) ^ l)⁻¹) = (∏ l ∈ (range (n + 1)).erase j, ((q : ℝ) ^ l * T - 1)) /
        ∏ l ∈ (range (n + 1)).erase j, ((q : ℝ) ^ l * ((q : ℝ) ^ j)⁻¹ - 1) := by
    rw [← prod_div_distrib]
    refine prod_congr rfl fun l hl ↦ ?_
    have hlj : ((q : ℝ) ^ j)⁻¹ - ((q : ℝ) ^ l)⁻¹ ≠ 0 := sub_ne_zero.2 fun h ↦
      (mem_erase.1 hl).1 (hinj (mem_erase.1 hl).2 hj h.symm)
    have h2 : (q : ℝ) ^ l * ((q : ℝ) ^ j)⁻¹ - 1 =
        (q : ℝ) ^ l * (((q : ℝ) ^ j)⁻¹ - ((q : ℝ) ^ l)⁻¹) := by
      rw [mul_sub, mul_inv_cancel₀ (hq0 l)]
    have h3 : (q : ℝ) ^ l * T - 1 = (q : ℝ) ^ l * (T - ((q : ℝ) ^ l)⁻¹) := by
      rw [mul_sub, mul_inv_cancel₀ (hq0 l)]
    rw [h2, h3, mul_div_mul_left _ _ (hq0 l), Lagrange.basisDivisor]
    simp only [eval_mul, eval_C, eval_sub, eval_X]
    rw [div_eq_inv_mul]
  rw [hd]
  have hp : ∏ l ∈ (range (n + 1)).erase j, ((q : ℝ) ^ l * T - 1) ≠ 0 :=
    prod_ne_zero_iff.2 fun l _ ↦ hne l
  have := hne j
  generalize ∏ l ∈ (range (n + 1)).erase j, ((q : ℝ) ^ l * T - 1) = u at *
  generalize ∏ l ∈ (range (n + 1)).erase j, ((q : ℝ) ^ l * ((q : ℝ) ^ j)⁻¹ - 1) = v
  generalize (q : ℝ) ^ j * T - 1 = w at *
  rw [realEval, mul_div_assoc, div_div, show v * (w * u) = u * (v * w) by ring,
    div_mul_cancel_left₀ hp]
  ring

private theorem cast_powProduct (n : ℕ) :
    ((powProduct q n : ℤ) : ℝ) = ∏ i ∈ range n, ((q : ℝ) ^ (i + 1) - 1) := by
  simp [powProduct]

/-- The denominators of the coefficients divide `(q − 1)⋯(Qⁿ − 1)`. -/
private theorem exists_mul_prod_erase_eq (hq : 2 ≤ q) {n j : ℕ} (hj : j ≤ n) : ∃ z ∈ integers,
    z * ∏ l ∈ (range (n + 1)).erase j, ((q : ℝ) ^ l * ((q : ℝ) ^ j)⁻¹ - 1) = powProduct q n := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨c, hc⟩ := powProduct_mul_dvd q j m
  let g : ℕ → ℝ := fun l ↦ if l = j then 1 else (q : ℝ) ^ l * ((q : ℝ) ^ j)⁻¹ - 1
  have e1 : ∏ l ∈ (range (j + m + 1)).erase j, ((q : ℝ) ^ l * ((q : ℝ) ^ j)⁻¹ - 1) =
      ∏ l ∈ range (j + m + 1), g l := by
    rw [← prod_erase (range (j + m + 1)) (f := g) (a := j) (by simp [g])]
    exact prod_congr rfl fun l hl ↦ by simp [g, (mem_erase.1 hl).1]
  have e2 : ∏ l ∈ range (j + m + 1), g l =
      (∏ l ∈ range j, ((q : ℝ) ^ l * ((q : ℝ) ^ j)⁻¹ - 1)) * (powProduct q m : ℝ) := by
    rw [show j + m + 1 = (j + 1) + m by ring, prod_range_add, prod_range_succ, cast_powProduct]
    have h1 : g j = 1 := by simp [g]
    rw [h1, mul_one]
    congr 1
    · exact prod_congr rfl fun l hl ↦ by simp [g, (mem_range.1 hl).ne]
    · refine prod_congr rfl fun l _ ↦ ?_
      simp only [g, show j + 1 + l ≠ j by lia, ite_false]
      rw [show j + 1 + l = j + (l + 1) by ring, pow_add]
      field_simp
  have e3 : (∏ l ∈ range j, ((q : ℝ) ^ l * ((q : ℝ) ^ j)⁻¹ - 1)) *
      ∏ i ∈ range j, (-(q : ℝ) ^ (i + 1)) = powProduct q j := by
    rw [← prod_range_reflect, ← prod_mul_distrib, cast_powProduct]
    refine prod_congr rfl fun i hi ↦ ?_
    have hi' := mem_range.1 hi
    have h : (q : ℝ) ^ j = (q : ℝ) ^ (j - 1 - i) * (q : ℝ) ^ (i + 1) := by
      rw [← pow_add]; congr 1; lia
    rw [h]
    field_simp
    ring
  refine ⟨c * ∏ i ∈ range j, (-(q : ℝ) ^ (i + 1)), mul_mem (intCast_mem_integers c)
    (prod_mem fun i _ ↦ neg_mem (pow_mem (natCast_mem_integers q) _)), ?_⟩
  rw [e1, e2, hc]
  push_cast
  rw [← e3]
  ring

/-- `(q − 1)⋯(Qⁿ − 1)` times a coefficient is a integer. -/
private theorem powProduct_mul_coefficient_mem (hq : 2 ≤ q) {n j : ℕ} (hj : j ≤ n) {B W : ℤ[X]}
    (h : numerator q n = denominator q n * B + X ^ n * W) :
    (powProduct q n : ℝ) * coefficient q n W j ∈ integers := by
  have hq0 : (q : ℝ) ^ j ≠ 0 := by positivity
  have hE : realEval (denominator q n) ((q : ℝ) ^ j)⁻¹ = 0 := by
    rw [realEval_denominator]
    exact prod_eq_zero (mem_range.2 (by lia : j < n + 1)) (by rw [mul_inv_cancel₀ hq0, sub_self])
  have h1 := congrArg (fun F ↦ realEval F ((q : ℝ) ^ j)⁻¹) h
  simp only [realEval, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X] at h1
  rw [show eval₂ (Int.castRingHom ℝ) ((q : ℝ) ^ j)⁻¹ (denominator q n) = 0 from hE, zero_mul,
    zero_add, show eval₂ (Int.castRingHom ℝ) ((q : ℝ) ^ j)⁻¹ (numerator q n) = _ from
      realEval_numerator n _] at h1
  have hW : realEval W ((q : ℝ) ^ j)⁻¹ = ∏ i ∈ range n, (1 - (q : ℝ) ^ j * (q : ℝ) ^ (i + 1)) := by
    have h2 : ∏ i ∈ range n, (1 - (q : ℝ) ^ j * (q : ℝ) ^ (i + 1)) =
        ((q : ℝ) ^ j) ^ n * ∏ i ∈ range n, (((q : ℝ) ^ j)⁻¹ - (q : ℝ) ^ (i + 1)) := by
      rw [← card_range n, ← prod_const, card_range, ← prod_mul_distrib]
      exact prod_congr rfl fun i _ ↦ by rw [mul_sub, mul_inv_cancel₀ hq0]
    rw [h2, h1, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq0, one_pow, one_mul]
  obtain ⟨z, hz, e⟩ := exists_mul_prod_erase_eq hq hj
  have hd : ∏ l ∈ (range (n + 1)).erase j, ((q : ℝ) ^ l * ((q : ℝ) ^ j)⁻¹ - 1) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, cast_powProduct] at e
    refine prod_ne_zero_iff.2 (fun i _ ↦ ?_) e.symm
    exact (sub_pos.2 (one_lt_pow_succ hq i)).ne'
  rw [coefficient, ← e, mul_div_assoc', mul_right_comm, mul_div_assoc, div_self hd, mul_one, hW]
  exact mul_mem hz (prod_mem fun i _ ↦ sub_mem (one_mem _)
    (mul_mem (pow_mem (natCast_mem_integers q) _) (pow_mem (natCast_mem_integers q) _)))

/-- `(q − 1)⋯(Qⁿ − 1)` divided by a factor is a integer. -/
private theorem powProduct_div_mem (hq : 2 ≤ q) {n s : ℕ} (h0 : 0 < s) (h : s ≤ n) :
    (powProduct q n : ℝ) * (1 / ((q : ℝ) ^ s - 1)) ∈ integers := by
  obtain ⟨c, hc⟩ := pow_sub_one_dvd_powProduct q h0 h
  have : (q : ℝ) ^ s - 1 ≠ 0 := (sub_pos.2 (one_lt_pow₀ (by exact_mod_cast hq) h0.ne')).ne'
  rw [hc]
  push_cast
  rw [show ((q : ℝ) ^ s - 1) * c * (1 / ((q : ℝ) ^ s - 1)) = c by field_simp]
  exact intCast_mem_integers c

private theorem hasSum_one_div_pow_mul_sub_one (hq : 2 ≤ q) (j : ℕ) :
    HasSum (fun t : ℕ ↦ 1 / ((q : ℝ) ^ j * (q : ℝ) ^ (t + 1) - 1))
      (lambertSum q - ∑ k ∈ range j, 1 / ((q : ℝ) ^ (k + 1) - 1)) := by
  refine ((hasSum_nat_add_iff' j).2 (summable_one_div_pow_sub_one hq).hasSum).congr_fun fun t ↦ ?_
  rw [← pow_add]
  congr 3
  ring

private theorem hasSum_inv_pow_pow (hq : 2 ≤ q) {s : ℕ} (h0 : 0 < s) :
    HasSum (fun t : ℕ ↦ (((q : ℝ) ^ (t + 1)) ^ s)⁻¹) (1 / ((q : ℝ) ^ s - 1)) := by
  have h1 : (1 : ℝ) < (q : ℝ) ^ s := one_lt_pow₀ (by exact_mod_cast hq) h0.ne'
  have h := (hasSum_geometric_of_lt_one (r := ((q : ℝ) ^ s)⁻¹) (by positivity)
    (inv_lt_one_of_one_lt₀ h1)).mul_left ((q : ℝ) ^ s)⁻¹
  have h2 : (q : ℝ) ^ s - 1 ≠ 0 := (sub_pos.2 h1).ne'
  have h3 : (q : ℝ) ^ s ≠ 0 := by positivity
  convert h using 1
  · ext t
    rw [← pow_succ', inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  · field_simp

/-- The function that is summed. -/
private noncomputable def kernel (q n : ℕ) (T : ℝ) : ℝ :=
  realEval (numerator q n) T / (T ^ n * realEval (denominator q n) T)

/-- The sum of `kernel` at `q, Q², Q³, …`, in terms of the sum sought. -/
private theorem exists_hasSum_kernel (hq : 2 ≤ q) {n : ℕ} (hn : 0 < n) :
    ∃ V : ℝ, ∃ a ∈ integers, ∃ b ∈ integers,
    HasSum (fun t : ℕ ↦ kernel q n ((q : ℝ) ^ (t + 1))) V ∧
      (powProduct q n : ℝ) ^ 2 * V = a * lambertSum q - b := by
  obtain ⟨B, W, hB, h⟩ :=
    exists_eq_mul_add_X_pow_mul (numerator q n) (denominator q n)
      (isUnit_denominator_coeff_zero n) n
  have hBn : B.natDegree < n := by
    by_cases h0 : B = 0
    · simpa [h0] using hn
    · exact (natDegree_lt_iff_degree_lt h0).2 hB
  have hW : W.natDegree ≤ n := by
    by_cases h0 : W = 0
    · simp [h0]
    have e : X ^ n * W = numerator q n - denominator q n * B := by rw [h]; ring
    have hP : (numerator q n).natDegree ≤ n := by
      refine (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun i _ ↦ ?_).trans (by simp))
      exact (natDegree_X_sub_C _).le
    have hE : (denominator q n).natDegree ≤ n + 1 := by
      refine (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun i _ ↦ ?_).trans (by simp))
      compute_degree
    have h1 := natDegree_X_pow_mul n h0
    have h2 := natDegree_sub_le (numerator q n) (denominator q n * B)
    have h3 := natDegree_mul_le (p := denominator q n) (q := B)
    rw [← e, h1] at h2
    lia
  have hs := (hasSum_sum (s := range n) fun s hs ↦ (hasSum_inv_pow_pow hq (s := n - s)
      (by have := mem_range.1 hs; lia)).mul_left ((B.coeff s : ℤ) : ℝ)).add
    (hasSum_sum (s := range (n + 1)) fun j _ ↦
      (hasSum_one_div_pow_mul_sub_one hq j).mul_left (coefficient q n W j))
  refine ⟨_, (powProduct q n : ℝ) *
      ∑ j ∈ range (n + 1), (powProduct q n : ℝ) * coefficient q n W j, ?_,
    (∑ j ∈ range (n + 1), ((powProduct q n : ℝ) * coefficient q n W j) *
      ∑ k ∈ range j, (powProduct q n : ℝ) * (1 / ((q : ℝ) ^ (k + 1) - 1))) -
    (powProduct q n : ℝ) * ∑ s ∈ range n, ((B.coeff s : ℤ) : ℝ) *
      ((powProduct q n : ℝ) * (1 / ((q : ℝ) ^ (n - s) - 1))), ?_, hs.congr_fun fun t ↦ ?_, ?_⟩
  · exact mul_mem (intCast_mem_integers _) (sum_mem fun j hj ↦
      powProduct_mul_coefficient_mem hq (by have := mem_range.1 hj; lia) h)
  · refine sub_mem (sum_mem fun j hj ↦ ?_)
      (mul_mem (intCast_mem_integers _) (sum_mem fun s hs ↦ ?_))
    · have := mem_range.1 hj
      refine mul_mem (powProduct_mul_coefficient_mem hq (by lia) h) (sum_mem fun k hk ↦ ?_)
      exact powProduct_div_mem hq (by lia) (by have := mem_range.1 hk; lia)
    · have := mem_range.1 hs
      exact mul_mem (intCast_mem_integers _) (powProduct_div_mem hq (by lia) (by lia))
  · set T : ℝ := (q : ℝ) ^ (t + 1) with hT
    have hT1 : 1 < T := one_lt_pow_succ hq t
    have hT0 : T ≠ 0 := by positivity
    have hE : realEval (denominator q n) T ≠ 0 := by
      rw [realEval_denominator]
      refine prod_ne_zero_iff.2 fun j _ ↦ ?_
      have : (1 : ℝ) ≤ (q : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast (by lia : 1 ≤ q))
      nlinarith
    have h1 : realEval (numerator q n) T =
        realEval (denominator q n) T * realEval B T + T ^ n * realEval W T := by
      rw [h]; simp only [realEval, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X]
    have h2 : ∑ s ∈ range n, ((B.coeff s : ℤ) : ℝ) * (T ^ (n - s))⁻¹ = realEval B T / T ^ n := by
      rw [realEval, eval₂_eq_sum_range' _ hBn, sum_div]
      refine sum_congr rfl fun s hs ↦ ?_
      have : T ^ n = T ^ s * T ^ (n - s) := by
        rw [← pow_add]; congr 1; have := mem_range.1 hs; lia
      rw [this]
      simp only [eq_intCast]
      field_simp
    rw [h2, ← realEval_div_denominator hq hW hT1, kernel, h1]
    field_simp
  · simp only [mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul]
    simp only [mul_add, mul_sum, sum_mul, mul_sub]
    ring_nf
    simp only [mul_right_comm _ (lambertSum q)]
    ring

/-- `kernel` vanishes at the first `n` places. -/
private theorem kernel_eq_zero {n t : ℕ} (h : t < n) : kernel q n ((q : ℝ) ^ (t + 1)) = 0 := by
  rw [kernel, realEval_numerator, prod_eq_zero (mem_range.2 h) (sub_self _), zero_div]

private theorem kernel_pos (hq : 2 ≤ q) (n u : ℕ) : 0 < kernel q n ((q : ℝ) ^ (u + n + 1)) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hT : 1 < (q : ℝ) ^ (u + n + 1) := one_lt_pow_succ hq _
  rw [kernel, realEval_numerator, realEval_denominator]
  refine div_pos (prod_pos fun i hi ↦ sub_pos.2 ?_)
    (mul_pos (by positivity) (prod_pos fun j _ ↦ ?_))
  · exact pow_lt_pow_right₀ hq1 (by have := mem_range.1 hi; lia)
  · have : (1 : ℝ) ≤ (q : ℝ) ^ j := one_le_pow₀ hq1.le
    nlinarith

/-- The size of `kernel`. -/
private theorem powProduct_sq_mul_kernel_le (hq : 2 ≤ q) (n u : ℕ) :
    (powProduct q n : ℝ) ^ 2 * kernel q n ((q : ℝ) ^ (u + n + 1)) ≤ (1 / 2) ^ n * (1 / 2) ^ u := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) < q := by linarith
  set T : ℝ := (q : ℝ) ^ (u + n + 1) with hT
  have hT0 : 0 < T := by positivity
  set M : ℝ := ∏ i ∈ range n, (q : ℝ) ^ (i + 1) with hM
  have hM0 : 0 < M := prod_pos fun i _ ↦ by positivity
  have hD0 : 0 ≤ (powProduct q n : ℝ) := by
    rw [cast_powProduct]; exact prod_nonneg fun i _ ↦ (sub_pos.2 (one_lt_pow_succ hq i)).le
  have hD : (powProduct q n : ℝ) ≤ M := by
    rw [cast_powProduct]
    exact prod_le_prod₀ (fun i _ ↦ (sub_pos.2 (one_lt_pow_succ hq i)).le) fun i _ ↦ by linarith
  have hMn : M ≤ (q : ℝ) ^ (n * n) := by
    have : M ≤ ∏ _i ∈ range n, (q : ℝ) ^ n := prod_le_prod₀ (fun i _ ↦ by positivity) fun i hi ↦
      pow_le_pow_right₀ hq1.le (by have := mem_range.1 hi; lia)
    rwa [prod_const, card_range, ← pow_mul] at this
  have hP : realEval (numerator q n) T ≤ T ^ n := by
    rw [realEval_numerator]
    have : ∏ i ∈ range n, (T - (q : ℝ) ^ (i + 1)) ≤ ∏ _i ∈ range n, T :=
      prod_le_prod₀ (fun i hi ↦ sub_nonneg.2 (pow_le_pow_right₀ hq1.le
        (by have := mem_range.1 hi; lia))) fun i _ ↦ by
          have : (0 : ℝ) < (q : ℝ) ^ (i + 1) := by positivity
          linarith
    rwa [prod_const, card_range] at this
  have hE : (q : ℝ) ^ ((u + n) * (n + 1)) * M ≤ realEval (denominator q n) T := by
    have e : (q : ℝ) ^ ((u + n) * (n + 1)) * M =
        ∏ j ∈ range (n + 1), (q : ℝ) ^ (j + (u + n)) := by
      simp_rw [pow_add _ _ (u + n)]
      rw [prod_mul_distrib, prod_const, card_range, ← pow_mul, prod_range_succ', pow_zero, mul_one,
        mul_comm]
    rw [e, realEval_denominator]
    refine prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
    rw [hT, ← pow_add, show j + (u + n + 1) = j + (u + n) + 1 by ring]
    exact pow_le_pow_succ_sub_one hq _
  have hpow : (0 : ℝ) < (q : ℝ) ^ ((u + n) * (n + 1)) := by positivity
  have hR : kernel q n T ≤ 1 / ((q : ℝ) ^ ((u + n) * (n + 1)) * M) := by
    have hE0 : 0 < realEval (denominator q n) T := (mul_pos hpow hM0).trans_le hE
    rw [kernel]
    calc realEval (numerator q n) T / (T ^ n * realEval (denominator q n) T)
        ≤ T ^ n / (T ^ n * realEval (denominator q n) T) := by gcongr
      _ = 1 / realEval (denominator q n) T := by field_simp
      _ ≤ _ := one_div_le_one_div_of_le (mul_pos hpow hM0) hE
  calc (powProduct q n : ℝ) ^ 2 * kernel q n T
      ≤ M ^ 2 * (1 / ((q : ℝ) ^ ((u + n) * (n + 1)) * M)) :=
        mul_le_mul (pow_le_pow_left₀ hD0 hD 2) hR (kernel_pos hq n u).le (by positivity)
    _ = M / (q : ℝ) ^ ((u + n) * (n + 1)) := by field_simp
    _ ≤ (q : ℝ) ^ (n * n) / (q : ℝ) ^ ((u + n) * (n + 1)) := by gcongr
    _ = (1 / (q : ℝ)) ^ (n + u * (n + 1)) := by
        rw [show (u + n) * (n + 1) = n * n + (n + u * (n + 1)) by ring, pow_add, one_div_pow,
          ← div_div, div_self (by positivity)]
    _ ≤ (1 / (q : ℝ)) ^ (n + u) := pow_le_pow_of_le_one (by positivity)
        ((div_le_one (by linarith)).2 hq1.le) (by nlinarith)
    _ ≤ (1 / 2) ^ (n + u) := by gcongr
    _ = _ := pow_add _ _ _

end ErdosBorwein

open ErdosBorwein in
/-- For every integer `q ≥ 2` the sum of `1/(Qᵏ − 1)` is irrational. -/
theorem irrational_tsum_one_div_pow_sub_one {q : ℕ} (hq : 2 ≤ q) :
    Irrational (∑' k : ℕ, 1 / ((q : ℝ) ^ (k + 1) - 1)) := by
  change Irrational (lambertSum q)
  rintro ⟨r, hr⟩
  set n := r.den + 1 with hn
  obtain ⟨V, a, ha, b, hb, hV, e⟩ := exists_hasSum_kernel hq (n := n) (by lia)
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  -- the multiple of the sum that is a integer
  have hZ : (r.den : ℝ) * ((powProduct q n : ℝ) ^ 2 * V) ∈ integers := by
    have h1 : (r.den : ℝ) * lambertSum q = r.num := by
      rw [← hr]
      exact_mod_cast Rat.den_mul_eq_num r
    rw [e, mul_sub, mul_left_comm, h1]
    exact sub_mem (mul_mem ha (intCast_mem_integers _)) (mul_mem (natCast_mem_integers _) hb)
  have hV' : HasSum (fun u : ℕ ↦ kernel q n ((q : ℝ) ^ (u + n + 1))) V := by
    have h := (hasSum_nat_add_iff' n).2 hV
    rwa [sum_eq_zero fun t ht ↦ kernel_eq_zero (mem_range.1 ht), sub_zero] at h
  have hD0 : (powProduct q n : ℝ) ≠ 0 := by
    rw [cast_powProduct]
    exact prod_ne_zero_iff.2 fun i _ ↦ (sub_pos.2 (one_lt_pow_succ hq i)).ne'
  have hVpos : 0 < V := by
    rw [← hV'.tsum_eq]
    exact hV'.summable.tsum_pos (fun u ↦ (kernel_pos hq n u).le) 0 (kernel_pos hq n 0)
  have hVle : (powProduct q n : ℝ) ^ 2 * V ≤ (1 / 2) ^ n * 2 :=
    hasSum_le (powProduct_sq_mul_kernel_le hq n) (hV'.mul_left _) (hasSum_geometric_two.mul_left _)
  have hlt : (r.den : ℝ) * ((powProduct q n : ℝ) ^ 2 * V) < 1 := by
    have h2 : (r.den : ℝ) < 2 ^ r.den := by exact_mod_cast Nat.lt_two_pow_self
    calc (r.den : ℝ) * ((powProduct q n : ℝ) ^ 2 * V) ≤ r.den * ((1 / 2) ^ n * 2) := by gcongr
      _ = r.den / 2 ^ r.den := by rw [hn, pow_succ, one_div, inv_pow]; field_simp
      _ < 1 := (div_lt_one (by positivity)).2 h2
  have hpos : 0 < (r.den : ℝ) * ((powProduct q n : ℝ) ^ 2 * V) := by positivity
  obtain ⟨z, hz⟩ := hZ
  rw [← hz] at hlt hpos
  simp only [eq_intCast] at hlt hpos
  have h1 : z < 1 := by exact_mod_cast hlt
  have h2 : 0 < z := by exact_mod_cast hpos
  lia
