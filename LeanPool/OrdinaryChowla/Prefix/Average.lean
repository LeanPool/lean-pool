/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Prefix.Basic
public import LeanPool.OrdinaryChowla.Prefix.Weights
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Averaging the signed prefix predictions

The common output is chosen independently of the final prime. At a multiple
of a top prime all the extra factors agree with their values on the low
grid, so a single signed average controls every prime in the band.
-/

@[expose] public section
noncomputable section

/-! ## Pulling back one prefix divisor

The marked cost on a prefix of length `16 * T` dominates the cost on the
multiples of `d` through `2 * d`. After division the extra weight is unchanged.
Covariance of a finite-accuracy fit accounts for the remaining sign.
-/

section

open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

namespace Family

variable {B : Type*} {ι : B → Type*} [Fintype B] [∀ b, Fintype (ι b)]
  {P : ℕ} (A : Family B ι P)

variable {u : Cut} {F : ℕ} {t c : ℝ} {f : Obs} {C : B → Obs}

/-- Error under a single upper prediction, before introducing the prefix divisor. -/
def rowError (f : Obs) (C : B → Obs) (p : ℕ) (b : B) : Obs :=
  fun X n => |f X n - C b X (p * n)|

/-- Error after pulling back by one prefix divisor and correcting the sign. -/
def localError (f : Obs) (C : B → Obs) (p : ℕ) (b : B) (i : ι b) : Obs := fun X n =>
  A.U b i n * |f X n - L (A.d b i) * C b X (A.d b i * (p * n))|

omit [Fintype B] in
theorem rowError_bdd (hf : UnitBound f) (hC : ∀ b, UnitBound (C b)) (p : ℕ) (b : B) :
    Bdd (rowError f C p b) :=
  (hf.bdd.sub ((hC b).bdd.comp (p * ·))).abs

theorem localError_bdd (hf : UnitBound f) (hC : ∀ b, UnitBound (C b)) (p : ℕ)
    (b : B) (i : ι b) : Bdd (A.localError f C p b i) :=
  (A.U_bdd b i).mul
    (hf.bdd.sub ((bdd_const _).mul ((hC b).bdd.comp (fun n => A.d b i * (p * n))))).abs

private theorem cov_bound (hf : Fit u F f (t ^ 2)) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hcap : ∀ b i n, A.U b i n ≤ c) (hF : ∀ b, 6 * A.T b ≤ F) (b : B) (i : ι b) :
    I u 2 (fun X n => A.U b i n * |f X (A.d b i * n) - L (A.d b i) * f X n|) ≤
      c * (3 * t) := by
  have hcov := hf.covariance (b := 2) (A.d_pos b i) (by
    have := A.d_hi b i
    have := hF b
    omega)
  have h₁ := hf.bound.bdd.comp (A.d b i * ·)
  have h₂ := (bdd_const (L (A.d b i))).mul hf.bound.bdd
  have hd := (h₁.sub h₂).abs
  refine (I_mono u 2 ((A.U_bdd b i).mul hd) ((bdd_const c).mul hd)
    (fun X n => mul_le_mul_of_nonneg_right (hcap b i n) (abs_nonneg _))).trans ?_
  rw [I_const_mul u 2 _ hd]
  apply mul_le_mul_of_nonneg_left _ hc
  have hs := I_dist_sq_le u 2 h₁ h₂
  rw [Nat.cast_ofNat] at hs
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [hs, hcov, sq_nonneg t]

/-- Mark restriction and dilation, with the precise normalization cost. -/
theorem slice (u : Cut) (b : B) (i : ι b) {e : Obs} (he : Bdd e)
    (he₀ : ∀ X n, 0 ≤ e X n) :
    I u 2 (fun X n => A.U b i n * e X (A.d b i * n)) ≤
      I u (16 * A.T b) (fun X n => (Erase.mark (A.d b i) n * A.U b i n) * e X n) /
        (A.T b : ℝ) := by
  have hd := A.d_pos b i
  have hT : (0 : ℝ) < A.T b := Nat.cast_pos.mpr (A.T_pos b)
  have h := I_prefix u (show A.d b i * 2 ≤ 16 * A.T b from by have := A.d_hi b i; omega)
    (((bdd_mark (A.d b i) 0).mul (A.U_bdd b i)).mul he)
    (fun X n => mul_nonneg (mul_nonneg (Erase.mark_nonneg _ _) (A.U_nonneg b i n)) (he₀ X n))
  simp only [Nat.add_zero] at h
  have eq :
      I u (A.d b i * 2) (fun X n => (Erase.mark (A.d b i) n * A.U b i n) * e X n) =
        (A.d b i : ℝ) * I u 2 (fun X n => A.U b i n * e X (A.d b i * n)) := by
    simp only [Erase.mark, ite_mul, zero_mul, mul_assoc]
    rw [I_dilate u 2 (fun X n => (A.d b i : ℝ) * (A.U b i n * e X n)) hd]
    simp only [A.U_d]
    exact I_const_mul _ _ _ ((A.U_bdd b i).mul (he.comp (A.d b i * ·)))
  rw [le_div_iff₀ hT, mul_comm]
  refine le_trans ?_ h
  rw [eq]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (A.d_lo b i))
    (I_nonneg u 2 ((A.U_bdd b i).mul (he.comp (A.d b i * ·)))
      (fun _ n => mul_nonneg (A.U_nonneg b i n) (he₀ _ _)))

private theorem sign_change {d : ℕ} (hd : 0 < d) (x y : ℝ) :
    |x - L d * y| = |L d * x - y| := by
  calc
    _ = |L d * (x - L d * y)| := by rw [abs_mul, abs_L_eq hd, one_mul]
    _ = _ := by rw [mul_sub, ← mul_assoc, ← sq, L_sq hd, one_mul]

/-- The cost for one hidden label is paid by the corresponding marked
upper error and by a single covariance term. -/
theorem local_bound (hf : Fit u F f (t ^ 2)) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hcap : ∀ b i n, A.U b i n ≤ c) (hF : ∀ b, 6 * A.T b ≤ F)
    (hC : ∀ b, UnitBound (C b)) (p : ℕ) (b : B) (i : ι b) :
    I u 2 (A.localError f C p b i) ≤ c * (3 * t) +
      I u (16 * A.T b) (fun X n =>
        (Erase.mark (A.d b i) n * A.U b i n) * rowError f C p b X n) / (A.T b : ℝ) := by
  have he := rowError_bdd hf.bound hC p b
  have h₁ := (A.U_bdd b i).mul ((hf.bound.bdd.comp (A.d b i * ·)).sub
    ((bdd_const (L (A.d b i))).mul hf.bound.bdd)).abs
  have h₂ := (A.U_bdd b i).mul (he.comp (A.d b i * ·))
  refine le_trans ?_ (add_le_add (A.cov_bound hf ht hc hcap hF b i)
    (A.slice u b i he (fun _ _ => abs_nonneg _)))
  rw [← I_add u 2 h₁ h₂]
  apply I_mono u 2 (A.localError_bdd hf.bound hC p b i) (h₁.add h₂)
  intro X n
  rw [localError, rowError, ← mul_add, sign_change (A.d_pos b i),
    abs_sub_comm (f X (A.d b i * n)), mul_left_comm p (A.d b i)]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (A.U_nonneg b i n)

end Family

end Chowla.Prefix

end

open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy

namespace Family

variable {B : Type*} {ι : B → Type*} [Fintype B] [∀ b, Fintype (ι b)]
  {P : ℕ} (A : Family B ι P)

variable {u : Cut} {F : ℕ} {t ε : ℝ} {f : Obs} {C : B → Obs}

private theorem convex (x : ℝ) (hx : |x| ≤ 1) (n : ℕ) (y : ∀ b, ι b → ℝ) :
    |x - clip (∑ b, A.q b * ∑ i, A.w b i * (A.U b i n * y b i))| ≤
      |A.R n - 1| + ∑ b, A.q b * ∑ i, A.w b i * (A.U b i n * |x - y b i|) := by
  have e : x - (∑ b, A.q b * ∑ i, A.w b i * (A.U b i n * y b i)) =
      (1 - A.R n) * x + ∑ b, A.q b * ∑ i, A.w b i * (A.U b i n * (x - y b i)) := by
    simp only [R, mul_sub, sum_sub_distrib, sub_mul, sum_mul, mul_assoc, one_mul]
    ring
  refine (clip_dist hx _).trans ?_
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_sub_comm]
    exact mul_le_of_le_one_right (abs_nonneg _) hx
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
    rw [abs_mul, abs_of_nonneg (A.q_nonneg b)]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (A.q_nonneg b)
    exact sum_le_sum fun i _ => le_of_eq (by
      rw [abs_mul, abs_of_nonneg (A.w_nonneg b i), abs_mul, abs_of_nonneg (A.U_nonneg b i n)])

/-- The pointwise comparison uses one observation for the whole prime band. -/
theorem prediction_le (hf : UnitBound f) (C : B → Obs) {p : ℕ} (hp : p ∈ primes P)
    (X n : ℕ) :
    |f X n - A.prediction C X (p * n)| ≤
      |A.R n - 1| + ∑ b, A.q b * ∑ i, A.w b i * A.localError f C p b i X n := by
  unfold prediction localError
  simp only [A.U_p p hp]
  exact A.convex _ (hf X n) n (fun b i => L (A.d b i) * C b X (A.d b i * (p * n)))

theorem prediction_bound (u : Cut) (hf : UnitBound f) (hC : ∀ b, UnitBound (C b))
    {p : ℕ} (hp : p ∈ primes P) :
    I u 2 (fun X n => |f X n - A.prediction C X (p * n)|) ≤
      I u 2 (fun _ n => |A.R n - 1|) +
      ∑ b, A.q b * ∑ i, A.w b i * I u 2 (A.localError f C p b i) := by
  let E (b : B) : Obs := fun X n => ∑ i, A.w b i * A.localError f C p b i X n
  have he (b : B) : Bdd (E b) :=
    bdd_weighted (A.w b) _ (A.localError_bdd hf hC p b)
  have hR := (A.R_bdd.sub (bdd_const 1)).abs
  have hq := bdd_weighted A.q E he
  refine (I_mono u 2 (hf.bdd.sub ((A.prediction_unit C).bdd.comp (p * ·))).abs (hR.add hq)
    (A.prediction_le hf C hp)).trans_eq ?_
  rw [I_add u 2 hR hq, I_weighted u 2 A.q E he]
  refine congrArg (_ + ·) (sum_congr rfl fun b _ => congrArg (A.q b * ·) ?_)
  exact I_weighted u 2 (A.w b) _ (A.localError_bdd hf hC p b)

/-- Complete-period inputs supplied by the prefix arithmetic. -/
structure Mass (ε : ℝ) : Prop where
  unit : ∀ b i, Haar.mean A.M (A.U b i) = 1
  periodic : ∀ b, Haar.Depends A.M (A.W b)
  lower : ∀ b, 1 - ε ≤ Haar.mean A.M (A.W b)
  mix : Haar.mean A.M (fun n => (A.R n - 1) ^ 2) ≤ ε ^ 2

theorem full_mul (u : Cut) (k : ℕ) (b : B) {e : Obs} (he : Bdd e) :
    I u k (fun X n => A.full b n * e X n) =
      ∑ i, A.w b i * I u k (fun X n =>
        (Erase.mark (A.d b i) n * A.U b i n) * e X n) := by
  have hb (i : ι b) : Bdd (fun X n =>
      (Erase.mark (A.d b i) n * A.U b i n) * e X n) :=
    ((bdd_mark _ 0).mul (A.U_bdd b i)).mul he
  rw [← I_weighted u k (A.w b) _ hb]
  exact I_congr u k fun X n _ _ => by simp only [full, sum_mul, mul_assoc]

/-- At a fixed bin prefix, restoring all available divisors costs at most
twice the weighted mass lost on the interval of length `16 * T`. -/
theorem inner_bound (hm : A.Mass ε) (hf : Fit u F f (t ^ 2)) (ht : 0 ≤ t)
    (hF : ∀ b, 6 * A.T b ≤ F) (hC : ∀ b, UnitBound (C b)) (p : ℕ) (b : B) :
    (∑ i, A.w b i * I u 2 (A.localError f C p b i)) ≤
      (A.M : ℝ) * (3 * t) + (I u (16 * A.T b) (fun X n =>
        A.W b n * rowError f C p b X n) / (A.T b : ℝ) + 32 * ε) := by
  have he := rowError_bdd hf.bound hC p b
  have he' : ∀ X n, rowError f C p b X n ≤ 2 := by
    intro X n
    exact (abs_sub _ _).trans ((add_le_add (hf.bound X n) (hC b X _)).trans_eq (by norm_num))
  refine le_trans ?_ (add_le_add le_rfl (A.restore u b hm.unit (hm.periodic b) (hm.lower b) he he'))
  rw [A.full_mul u _ b he, sum_div]
  have h := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left
    (A.local_bound hf ht (Nat.cast_nonneg A.M) (A.U_cap hm.unit) hF hC p b i) (A.w_nonneg b i))
  simpa only [mul_add, sum_add_distrib, ← mul_div_assoc, ← sum_mul, A.w_sum b, one_mul]
    using h

theorem prime_bound (hm : A.Mass ε) (hε : 0 ≤ ε)
    (hf : Fit u F f (t ^ 2)) (ht : 0 ≤ t)
    (hF : ∀ b, 6 * A.T b ≤ F) (hC : ∀ b, UnitBound (C b))
    {p : ℕ} (hp : p ∈ primes P) :
    I u 2 (fun X n => |f X n - A.prediction C X (p * n)|) ≤
      2 * ε + ((A.M : ℝ) * (3 * t) + ((∑ b, A.q b *
        (I u (16 * A.T b) (fun X n => A.W b n * rowError f C p b X n) / (A.T b : ℝ))) +
        32 * ε)) := by
  refine (A.prediction_bound u hf.bound hC hp).trans
    (add_le_add (A.R_distance u hε hm.mix) ?_)
  have h := sum_le_sum (s := univ) (fun b _ => mul_le_mul_of_nonneg_left
    (A.inner_bound hm hf ht hF hC p b) (A.q_nonneg b))
  simpa only [mul_add, sum_add_distrib, ← sum_mul, A.q_sum, one_mul] using h

/-- A single common prime band and prediction now work without prefix
weights. All bounds use the ordinary law, with a finite fitting tolerance. -/
theorem recovery_bound (hm : A.Mass ε) (hε : 0 ≤ ε) (hne : (primes P).Nonempty)
    (hf : Fit u F f (t ^ 2)) (ht : 0 ≤ t)
    (hF : ∀ b, 6 * A.T b ≤ F) (hC : ∀ b, UnitBound (C b)) :
    recoveryCost u P f (A.prediction C) ≤
      A.cost u f C + 34 * ε + 3 * ((A.M : ℝ) * t) := by
  have h := expect_le_expect (s := primes P)
    (fun _ hp => A.prime_bound hm hε hf ht hF hC hp)
  simp only [expect_add_distrib, expect_const hne, expect_sum_comm,
    ← mul_expect, ← expect_div] at h
  refine h.trans_eq ?_
  unfold cost rowError
  ring

end Family

end Chowla.Prefix
