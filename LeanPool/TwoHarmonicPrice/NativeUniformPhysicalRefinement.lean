/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Literal common grid for two original uniform physical partitions
The original path is evaluated at the actual dates. Refining by the common
product grid duplicates old coefficients and telescopes the same increments. -/
@[expose] public section

noncomputable section

open Finset

namespace C201.AppendixB.Path

/-- Physical date of a uniform partition; no clock reparametrization. -/
def nativeUniformPhysicalDate (a b : ℝ) (n k : ℕ) : ℝ :=
  a + (b - a) * (k : ℝ) / (n : ℝ)

theorem native_uniform_physical_lag (a b : ℝ) (n k : ℕ) :
    nativeUniformPhysicalDate a b n (k + 1) - nativeUniformPhysicalDate a b n k =
      (b - a) / (n : ℝ) := by
  simp only [nativeUniformPhysicalDate, Nat.cast_add, Nat.cast_one]
  ring

theorem native_uniform_embedded_date (a b : ℝ) {n q : ℕ} (hn : 0 < n) (hq : 0 < q) (i : ℕ) :
    nativeUniformPhysicalDate a b (n * q) (q * i) = nativeUniformPhysicalDate a b n i := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [nativeUniformPhysicalDate, Nat.cast_mul]
  field_simp

private theorem native_fine_block_telescopes (W : ℕ → ℝ) (l q : ℕ) :
    (∑ j ∈ range q, (W (l + j + 1) - W (l + j))) = W (l + q) - W l := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ, ih]
    ring_nf

/-- Both the coarse and product-grid sums are functions of the same path W
and literal coefficient read A. The refined coefficient is exactly copied
from the earlier original coarse date given by the unique quotient j/q. -/
theorem native_uniform_refinement_current {ι : Type*} [Fintype ι] (a b : ℝ) {n q : ℕ}
    (hn : 0 < n) (hq : 0 < q) (W A : ℝ → ι → ℝ) :
    (∑ i : Fin n,
        ∑ k : ι,
          A (nativeUniformPhysicalDate a b n i) k *
            (W (nativeUniformPhysicalDate a b n (i + 1)) k -
              W (nativeUniformPhysicalDate a b n i) k)) =
      ∑ j : Fin (n * q),
        ∑ k : ι,
          A (nativeUniformPhysicalDate a b n ((j : ℕ) / q)) k *
            (W (nativeUniformPhysicalDate a b (n * q) (j + 1)) k -
              W (nativeUniformPhysicalDate a b (n * q) j) k) := by
  let t := nativeUniformPhysicalDate a b (n * q)
  let s := nativeUniformPhysicalDate a b n
  let e : Fin n × Fin q ≃ Fin (n * q) := finProdFinEquiv
  let g (j : Fin (n * q)) := ∑ k : ι, A (s ((j : ℕ) / q)) k * (W (t (j + 1)) k - W (t j) k)
  have block (i : Fin n) :
    (∑ j : Fin q, g (e (i, j))) = ∑ k : ι, A (s i) k * (W (s (i + 1)) k - W (s i) k) := by
    have rem (j : Fin q) : ((j : ℕ) + q * (i : ℕ)) / q = i := by
      rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt j.isLt, zero_add]
    have eq (j : Fin q) :
      g (e (i, j)) = ∑ k : ι, A (s i) k * (W (t (q * i + j + 1)) k - W (t (q * i + j)) k) := by
      have x : ((e (i, j)) : ℕ) = j + q * i := rfl
      simp only [g, x, rem]
      rw [Nat.add_comm (j : ℕ) (q * (i : ℕ))]
    simp_rw [eq]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [← mul_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun j => W (t (q * i + j + 1)) k - W (t (q * i + j)) k),
      native_fine_block_telescopes (fun j => W (t j) k)]
    have hqmem : q * (i : ℕ) + q = q * ((i : ℕ) + 1) := by ring
    rw [hqmem]
    simp only [s, t, native_uniform_embedded_date a b hn hq]
  change _ = ∑ j, g j
  calc
    _ = ∑ i : Fin n, ∑ j : Fin q, g (e (i, j)) := sum_congr rfl fun i _ => (block i).symm
    _ = ∑ p : Fin n × Fin q, g (e p) :=
      (Fintype.sum_prod_type (fun p : Fin n × Fin q => g (e p))).symm
    _ = _ := e.sum_comp g

/-- An exact old left date differs from the fine date by at most one
original elapsed coarse step. This uses actual floor indices. -/
theorem native_uniform_left_date_gap (a b : ℝ) (ab : a ≤ b) {n q : ℕ} (hn : 0 < n)
    (hq : 0 < q) (j : ℕ) :
    dist (nativeUniformPhysicalDate a b (n * q) j) (nativeUniformPhysicalDate a b n (j / q)) ≤
      (b - a) / (n : ℝ) := by
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  have qp : 0 < (q : ℝ) := by exact_mod_cast hq
  have hm : 0 < ((n * q : ℕ) : ℝ) := by positivity
  have lo : q * (j / q) ≤ j := by simpa [Nat.mul_comm] using Nat.div_mul_le_self j q
  have hi : j ≤ q * (j / q) + q := by
    exact Nat.le_of_lt (by simpa [Nat.mul_comm] using Nat.lt_div_mul_add (a := j) hq)
  have lo' : ((q * (j / q) : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast lo
  have hi' : (j : ℝ) - ((q * (j / q) : ℕ) : ℝ) ≤ (q : ℝ) := by
    have e : (j : ℝ) ≤ ((q * (j / q) : ℕ) : ℝ) + (q : ℝ) := by exact_mod_cast hi
    linarith
  rw [Real.dist_eq, ← native_uniform_embedded_date a b hn hq (j / q)]
  have e :
    nativeUniformPhysicalDate a b (n * q) j -
        nativeUniformPhysicalDate a b (n * q) (q * (j / q)) =
      (b - a) * ((j : ℝ) - ((q * (j / q) : ℕ) : ℝ)) / ((n * q : ℕ) : ℝ) := by
    unfold nativeUniformPhysicalDate
    ring
  rw [e,
    abs_of_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr lo')) hm.le)]
  calc
    _ ≤ (b - a) * (q : ℝ) / ((n * q : ℕ) : ℝ) := by
      exact
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi' (sub_nonneg.mpr ab)) hm.le
    _ = _ := by
      rw [Nat.cast_mul]
      field_simp

/-- The two old left dates used on a genuine product refinement differ by
no more than the sum of the respective original physical mesh widths. -/
theorem native_uniform_pair_left_gap (a b : ℝ) (ab : a ≤ b) {n q : ℕ} (hn : 0 < n)
    (hq : 0 < q) (j : ℕ) :
    dist (nativeUniformPhysicalDate a b n (j / q)) (nativeUniformPhysicalDate a b q (j / n)) ≤
      (b - a) / (n : ℝ) + (b - a) / (q : ℝ) := by
  have u := native_uniform_left_date_gap a b ab hn hq j
  have v := native_uniform_left_date_gap a b ab hq hn j
  rw [Nat.mul_comm q n] at v
  have u' :
    dist (nativeUniformPhysicalDate a b n (j / q)) (nativeUniformPhysicalDate a b (n * q) j) ≤
      (b - a) / (n : ℝ) :=
    by rwa [dist_comm]
  exact (dist_triangle _ (nativeUniformPhysicalDate a b (n * q) j) _).trans (add_le_add u' v)

end C201.AppendixB.Path
