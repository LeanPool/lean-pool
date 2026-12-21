/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Erase.CRT
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A finite maximal inequality on a product of prime residue spaces

We use exponential moments at a small real parameter. Independence follows
from the explicit residue bijection. The only cost for choosing an array
after seeing all the residues is logarithmic in the dictionary size.
-/

@[expose] public section
noncomputable section
open Finset
open Real (exp log)
namespace Chowla.Erase

variable {S : Finset ℕ} {t : ℝ}

lemma exp_le_quadratic (ht : |t| ≤ 1 / 3) {x : ℝ} (hx : |x| ≤ 3) :
    exp (t * x) ≤ 1 + t * x + 9 * t ^ 2 := by
  have h : |t * x| ≤ 3 * |t| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg t)
  have hs : |t * x| ^ 2 ≤ (3 * |t|) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h _
  rw [sq_abs, mul_pow (3 : ℝ), sq_abs] at hs
  have hh := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (show |t * x| ≤ 1 by linarith))).2
  linarith

lemma sum_exp_centered {p : ℕ} {f : ℕ → ℝ} (ht : |t| ≤ 1 / 3)
    (h0 : ∑ r ∈ range p, f r = 0) (hb : ∀ r ∈ range p, |f r| ≤ 3) :
    ∑ r ∈ range p, exp (t * f r) ≤ p * exp (9 * t ^ 2) := by
  calc
    _ ≤ ∑ r ∈ range p, (1 + t * f r + 9 * t ^ 2) :=
      sum_le_sum fun r hr => exp_le_quadratic ht (hb r hr)
    _ = p * (9 * t ^ 2 + 1) := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, h0]
      simp only [sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Nat.cast_nonneg _)

/-- The real moment estimate for independent, centered, bounded tests. -/
lemma sum_exp_le (hp : ∀ p ∈ S, Nat.Prime p) (ht : |t| ≤ 1 / 3)
    (f : ℕ → ℕ → ℝ)
    (hr : ∀ p ∈ S, ∀ z, f p (z % p) = f p z)
    (h0 : ∀ p ∈ S, ∑ r ∈ range p, f p r = 0)
    (hb : ∀ p ∈ S, ∀ z, |f p z| ≤ 3) :
    (∑ z ∈ range (modulus S), exp (t * ∑ p ∈ S, f p z)) ≤
      (modulus S : ℝ) * exp (S.card * (9 * t ^ 2)) := by
  calc
    _ = ∑ z ∈ range (modulus S), ∏ p ∈ S, exp (t * f p (z % p)) := by
      refine sum_congr rfl fun z _ => ?_
      rw [mul_sum, Real.exp_sum]
      exact prod_congr rfl fun p h => by rw [hr p h z]
    _ = ∏ p ∈ S, ∑ r ∈ range p, exp (t * f p r) :=
      sum_prod_residues hp (fun p r => exp (t * f p r))
    _ ≤ ∏ p ∈ S, (p : ℝ) * exp (9 * t ^ 2) :=
      prod_le_prod₀ (fun p _ => sum_nonneg fun r _ => (Real.exp_pos _).le)
        (fun p h => sum_exp_centered ht (h0 p h) fun r _ => hb p h r)
    _ = _ := by
      rw [prod_mul_distrib, prod_const, ← Real.exp_natCast_mul, modulus, Nat.cast_prod]

/-- A two-sided exponential moment. -/
def twoSided (t x : ℝ) := exp (t * x) + exp (-t * x)

lemma twoSided_nonneg (t x : ℝ) : 0 ≤ twoSided t x :=
  add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

lemma exp_abs_le (t x : ℝ) : exp (t * |x|) ≤ twoSided t x := by
  unfold twoSided
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos h, mul_neg, neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

lemma exp_half_norm_le (ht : 0 ≤ t) (w : ℂ) :
    exp (t / 2 * ‖w‖) ≤ twoSided t w.re + twoSided t w.im := by
  have hn := Complex.norm_le_abs_re_add_abs_im w
  rcases le_total |w.re| |w.im| with h|h
  · apply le_trans _ (le_add_of_nonneg_left (twoSided_nonneg t w.re))
    apply le_trans _ (exp_abs_le t w.im)
    rw [Real.exp_le_exp, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) ht
  · apply le_trans _ (le_add_of_nonneg_right (twoSided_nonneg t w.im))
    apply le_trans _ (exp_abs_le t w.re)
    rw [Real.exp_le_exp, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) ht

lemma sum_twoSided_le (hp : ∀ p ∈ S, Nat.Prime p) (ht : |t| ≤ 1 / 3)
    (f : ℕ → ℕ → ℝ)
    (hr : ∀ p ∈ S, ∀ z, f p (z % p) = f p z)
    (h0 : ∀ p ∈ S, ∑ r ∈ range p, f p r = 0)
    (hb : ∀ p ∈ S, ∀ z, |f p z| ≤ 3) :
    (∑ z ∈ range (modulus S), twoSided t (∑ p ∈ S, f p z)) ≤
      2 * (modulus S : ℝ) * exp (S.card * (9 * t ^ 2)) := by
  unfold twoSided
  rw [sum_add_distrib]
  have hn := sum_exp_le hp (show |-t| ≤ 1 / 3 by rwa [abs_neg]) f hr h0 hb
  rw [neg_sq] at hn
  linarith only [hn, sum_exp_le hp ht f hr h0 hb]

lemma sum_exp_norm_le (hp : ∀ p ∈ S, Nat.Prime p) (ht : 0 ≤ t) (ht' : t ≤ 1 / 3)
    (f : ℕ → ℕ → ℂ)
    (hr : ∀ p ∈ S, ∀ z, f p (z % p) = f p z)
    (h0 : ∀ p ∈ S, ∑ r ∈ range p, f p r = 0)
    (hb : ∀ p ∈ S, ∀ z, ‖f p z‖ ≤ 3) :
    (∑ z ∈ range (modulus S), exp (t / 2 * ‖∑ p ∈ S, f p z‖)) ≤
      4 * (modulus S : ℝ) * exp (S.card * (9 * t ^ 2)) := by
  have hta : |t| ≤ 1 / 3 := by rwa [abs_of_nonneg ht]
  have hre := sum_twoSided_le hp hta (fun p z => (f p z).re)
    (fun p h z => congrArg Complex.re (hr p h z))
    (fun p h => by rw [← Complex.re_sum, h0 p h, Complex.zero_re])
    (fun p h z => (Complex.abs_re_le_norm _).trans (hb p h z))
  have him := sum_twoSided_le hp hta (fun p z => (f p z).im)
    (fun p h z => congrArg Complex.im (hr p h z))
    (fun p h => by rw [← Complex.im_sum, h0 p h, Complex.zero_im])
    (fun p h z => (Complex.abs_im_le_norm _).trans (hb p h z))
  refine le_trans (sum_le_sum fun z _ => exp_half_norm_le ht (∑ p ∈ S, f p z)) ?_
  simp only [sum_add_distrib, Complex.re_sum, Complex.im_sum]
  linarith only [hre, him]

variable {D : Type*} [Fintype D] [Nonempty D]

/-- Maximum over the test dictionary. -/
def maximum (x : D → ℂ) := univ.sup' univ_nonempty (fun d => ‖x d‖)

lemma norm_le_maximum (x : D → ℂ) (d : D) : ‖x d‖ ≤ maximum x :=
  Finset.le_sup' (fun i => ‖x i‖) (mem_univ d)

lemma maximum_nonneg (x : D → ℂ) : 0 ≤ maximum x := by
  obtain ⟨d⟩ := ‹Nonempty D›
  exact (norm_nonneg _).trans (norm_le_maximum x d)

lemma exp_maximum_le (t : ℝ) (x : D → ℂ) :
    exp (t * maximum x) ≤ ∑ d, exp (t * ‖x d‖) := by
  obtain ⟨d, hd, he⟩ := exists_mem_eq_sup' univ_nonempty (fun d => ‖x d‖)
  rw [maximum, he]
  exact single_le_sum (f := fun i => exp (t * ‖x i‖)) (fun _ _ => (Real.exp_pos _).le) hd

lemma maximum_div_nat (x : D → ℂ) (m : ℕ) :
    maximum (fun d => x d / (m : ℂ)) = maximum x / m := by
  obtain ⟨d, _, hd⟩ := exists_mem_eq_sup' univ_nonempty (fun d => ‖x d‖)
  have hd' : maximum x = ‖x d‖ := hd
  obtain ⟨e, _, he⟩ := exists_mem_eq_sup' univ_nonempty (fun d => ‖x d / (m : ℂ)‖)
  apply le_antisymm
  · rw [maximum, he, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_le_maximum x e) (Nat.cast_nonneg _)
  · have hh := norm_le_maximum (fun i => x i / (m : ℂ)) d
    rw [norm_div, Complex.norm_natCast] at hh
    rwa [hd']

lemma sum_le_of_exp_sum_le {n : ℕ} {f : ℕ → ℝ} {a : ℝ}
    (h : ∑ z ∈ range n, exp (f z) ≤ n * exp a) :
    ∑ z ∈ range n, f z ≤ n * a := by
  have he : (∑ z ∈ range n, (f z - a + 1)) ≤ n := by
    calc
      _ ≤ ∑ z ∈ range n, exp (f z - a) := sum_le_sum fun z _ => Real.add_one_le_exp _
      _ = (∑ z ∈ range n, exp (f z)) / exp a := by simp only [Real.exp_sub, sum_div]
      _ ≤ _ := (div_le_iff₀ (Real.exp_pos _)).mpr h
  rw [sum_add_distrib, sum_sub_distrib] at he
  simp only [sum_const, card_range, nsmul_eq_mul] at he
  linarith

/-- An explicit bound at fixed prime set and dictionary size. -/
def price (m d : ℕ) (t : ℝ) := 18 * t + 2 * (log (4 * (d : ℝ)) / m) / t

/-- Complete-period maximal inequality with arbitrary centered single-prime terms. -/
theorem max_bound (hp : ∀ p ∈ S, Nat.Prime p) (hs : S.Nonempty)
    (ht : 0 < t) (ht' : t ≤ 1 / 3)
    (f : D → ℕ → ℕ → ℂ)
    (hr : ∀ d p, p ∈ S → ∀ z, f d p (z % p) = f d p z)
    (h0 : ∀ d p, p ∈ S → ∑ r ∈ range p, f d p r = 0)
    (hb : ∀ d p, p ∈ S → ∀ z, ‖f d p z‖ ≤ 3) :
    (∑ z ∈ range (modulus S),
      maximum (fun d => (∑ p ∈ S, f d p z) / (S.card : ℂ))) / (modulus S : ℝ) ≤
      price S.card (Fintype.card D) t := by
  let X (z : ℕ) (d : D) := ∑ p ∈ S, f d p z
  have hD : 0 < (Fintype.card D : ℝ) := by exact_mod_cast Fintype.card_pos
  have hE :
      (∑ z ∈ range (modulus S), exp (t / 2 * maximum (X z))) ≤
        (modulus S : ℝ) * exp (log (4 * Fintype.card D) + S.card * (9 * t ^ 2)) := by
    refine le_trans (sum_le_sum (fun z _ => exp_maximum_le (t / 2) (X z))) ?_
    rw [sum_comm]
    refine le_trans (sum_le_sum (fun d _ =>
      sum_exp_norm_le hp ht.le ht' (f d) (hr d) (h0 d) (hb d))) ?_
    rw [sum_const, card_univ, nsmul_eq_mul, Real.exp_add, Real.exp_log (by positivity)]
    exact le_of_eq (by ring)
  have h := sum_le_of_exp_sum_le hE
  rw [← mul_sum] at h
  have hm : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have hq : 0 < (modulus S : ℝ) := by exact_mod_cast modulus_pos hp
  change (∑ z ∈ range (modulus S), maximum (fun d => X z d / (S.card : ℂ))) /
    (modulus S : ℝ) ≤ _
  simp_rw [maximum_div_nat]
  rw [← sum_div, price]
  field_simp
  linarith only [h]

end Chowla.Erase
