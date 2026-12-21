/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Erase.Concentration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A maximal inequality with individual first moments

The first moments are used together with a common bound to control
quadratic terms. This remains effective when a single prime usually
does not put a point in the block at all.
-/

@[expose] public section
noncomputable section
open Finset
open Real (exp log)

namespace Chowla.Gram
open Erase

variable {S : Finset ℕ} {t A : ℝ} {b : ℕ → ℝ}

private lemma exp_le (ht : |t| * A ≤ 1) {x : ℝ} (hx : |x| ≤ A) :
    exp (t * x) ≤ 1 + t * x + t ^ 2 * A*|x| := by
  have htx : |t * x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans ht
  have hh := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le htx)).2
  have hs : |t * x|^2 ≤ t ^ 2 * A*|x| := by
    rw [abs_mul, mul_pow, sq_abs, mul_assoc (t ^ 2)]
    exact mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)) (sq_nonneg t)
  rw [sq_abs] at hs
  linarith only [hh, hs]

private lemma exp_single {p : ℕ} {f : ℕ → ℝ} {B : ℝ} (ht : |t| * A ≤ 1) (ha : 0 ≤ A)
    (h0 : ∑ r ∈ range p, f r = 0) (hb : ∀ r ∈ range p, |f r| ≤ A)
    (hm : ∑ r ∈ range p, |f r| ≤ p * B) :
    ∑ r ∈ range p, exp (t * f r) ≤ p * exp (t ^ 2 * A * B) := by
  calc
    _ ≤ ∑ r ∈ range p, (1 + t * f r + t ^ 2 * A*|f r|) :=
      sum_le_sum fun r hr => exp_le ht (hb r hr)
    _ ≤ p * (t ^ 2 * A * B + 1) := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, h0]
      simp only [sum_const, card_range, nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ t ^ 2 * A by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Nat.cast_nonneg _)

private lemma exp_real (hp : ∀ p ∈ S, Nat.Prime p) (ha : 0 ≤ A) (ht : |t| * A ≤ 1)
    (f : ℕ → ℕ → ℝ)
    (hr : ∀ p ∈ S, ∀ z, f p (z % p) = f p z)
    (h0 : ∀ p ∈ S, ∑ r ∈ range p, f p r = 0)
    (hb : ∀ p ∈ S, ∀ z, |f p z| ≤ A)
    (hm : ∀ p ∈ S, ∑ z ∈ range p, |f p z| ≤ p * b p) :
    (∑ z ∈ range (modulus S), exp (t * ∑ p ∈ S, f p z)) ≤
      (modulus S : ℝ) * exp (t ^ 2 * A * ∑ p ∈ S, b p) := by
  calc
    _ = ∑ z ∈ range (modulus S), ∏ p ∈ S, exp (t * f p (z % p)) := by
      refine sum_congr rfl fun z _ => ?_
      rw [mul_sum, Real.exp_sum]
      exact prod_congr rfl fun p h => by rw [hr p h z]
    _ = ∏ p ∈ S, ∑ r ∈ range p, exp (t * f p r) :=
      sum_prod_residues hp (fun p r => exp (t * f p r))
    _ ≤ ∏ p ∈ S, (p : ℝ) * exp (t ^ 2 * A * b p) :=
      prod_le_prod₀ (fun p _ => sum_nonneg fun r _ => (Real.exp_pos _).le)
        (fun p h => exp_single ht ha (h0 p h) (fun r _ => hb p h r) (hm p h))
    _ = _ := by
      rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, modulus, Nat.cast_prod]

private lemma exp_two (hp : ∀ p ∈ S, Nat.Prime p) (ha : 0 ≤ A) (ht : |t| * A ≤ 1)
    (f : ℕ → ℕ → ℝ)
    (hr : ∀ p ∈ S, ∀ z, f p (z % p) = f p z)
    (h0 : ∀ p ∈ S, ∑ r ∈ range p, f p r = 0)
    (hb : ∀ p ∈ S, ∀ z, |f p z| ≤ A)
    (hm : ∀ p ∈ S, ∑ z ∈ range p, |f p z| ≤ p * b p) :
    (∑ z ∈ range (modulus S), twoSided t (∑ p ∈ S, f p z)) ≤
      2 * (modulus S : ℝ) * exp (t ^ 2 * A * ∑ p ∈ S, b p) := by
  unfold twoSided
  rw [sum_add_distrib]
  have hn := exp_real hp ha (show |-t| * A ≤ 1 by rwa [abs_neg]) f hr h0 hb hm
  rw [neg_sq] at hn
  linarith only [hn, exp_real hp ha ht f hr h0 hb hm]

private lemma exp_norm (hp : ∀ p ∈ S, Nat.Prime p) (ha : 0 ≤ A)
    (ht : 0 ≤ t) (ht' : t * A ≤ 1)
    (f : ℕ → ℕ → ℂ)
    (hr : ∀ p ∈ S, ∀ z, f p (z % p) = f p z)
    (h0 : ∀ p ∈ S, ∑ r ∈ range p, f p r = 0)
    (hb : ∀ p ∈ S, ∀ z, ‖f p z‖ ≤ A)
    (hm : ∀ p ∈ S, ∑ z ∈ range p, ‖f p z‖ ≤ p * b p) :
    (∑ z ∈ range (modulus S), exp (t / 2 * ‖∑ p ∈ S, f p z‖)) ≤
      4 * (modulus S : ℝ) * exp (t ^ 2 * A * ∑ p ∈ S, b p) := by
  have hta : |t| * A ≤ 1 := by rwa [abs_of_nonneg ht]
  have hre := exp_two hp ha hta (fun p z => (f p z).re)
    (fun p h z => congrArg Complex.re (hr p h z))
    (fun p h => by rw [← Complex.re_sum, h0 p h, Complex.zero_re])
    (fun p h z => (Complex.abs_re_le_norm _).trans (hb p h z))
    (fun p h => (sum_le_sum fun z _ => Complex.abs_re_le_norm (f p z)).trans (hm p h))
  have him := exp_two hp ha hta (fun p z => (f p z).im)
    (fun p h z => congrArg Complex.im (hr p h z))
    (fun p h => by rw [← Complex.im_sum, h0 p h, Complex.zero_im])
    (fun p h z => (Complex.abs_im_le_norm _).trans (hb p h z))
    (fun p h => (sum_le_sum fun z _ => Complex.abs_im_le_norm (f p z)).trans (hm p h))
  refine le_trans (sum_le_sum fun z _ => exp_half_norm_le ht (∑ p ∈ S, f p z)) ?_
  simp only [sum_add_distrib, Complex.re_sum, Complex.im_sum]
  linarith only [hre, him]

variable {D : Type*} [Fintype D] [Nonempty D]

/-- A logarithmic maximal bound for complete periods of centered prime sums.
Here A is a pointwise bound for each prime, b p its mean absolute bound. -/
theorem maximal (hp : ∀ p ∈ S, Nat.Prime p) (ha : 0 ≤ A)
    (ht : 0 < t) (ht' : t * A ≤ 1)
    (f : D → ℕ → ℕ → ℂ)
    (hr : ∀ d p, p ∈ S → ∀ z, f d p (z % p) = f d p z)
    (h0 : ∀ d p, p ∈ S → ∑ r ∈ range p, f d p r = 0)
    (hb : ∀ d p, p ∈ S → ∀ z, ‖f d p z‖ ≤ A)
    (hm : ∀ d p, p ∈ S → ∑ z ∈ range p, ‖f d p z‖ ≤ p * b p) :
    (∑ z ∈ range (modulus S), maximum (fun d => ∑ p ∈ S, f d p z)) / (modulus S : ℝ) ≤
      2 * log (4 * (Fintype.card D : ℝ)) / t + 2 * t * A * ∑ p ∈ S, b p := by
  let X (z : ℕ) (d : D) := ∑ p ∈ S, f d p z
  have hD : 0 < (Fintype.card D : ℝ) := by exact_mod_cast Fintype.card_pos
  have hE : (∑ z ∈ range (modulus S), exp (t / 2 * maximum (X z))) ≤
      (modulus S : ℝ) * exp (log (4 * Fintype.card D) + t ^ 2 * A * ∑ p ∈ S, b p) := by
    refine le_trans (sum_le_sum (fun z _ => exp_maximum_le (t / 2) (X z))) ?_
    rw [sum_comm]
    refine le_trans (sum_le_sum (fun d _ =>
      exp_norm hp ha ht.le ht' (f d) (hr d) (h0 d) (hb d) (hm d))) ?_
    rw [sum_const, card_univ, nsmul_eq_mul, Real.exp_add, Real.exp_log (by positivity)]
    exact le_of_eq (by ring)
  have h := sum_le_of_exp_sum_le hE
  rw [← mul_sum] at h
  have hq : 0 < (modulus S : ℝ) := by exact_mod_cast modulus_pos hp
  change (∑ z ∈ range (modulus S), maximum (X z)) / (modulus S : ℝ) ≤ _
  field_simp
  linarith only [h]

end Chowla.Gram
