/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sample.Mask
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Variance of sampled query sums -/

@[expose] public section
open Finset Chowla.Law
noncomputable section
namespace Chowla.Sample

variable {θ : ℝ} {S : Finset ℤ} {R : Finset ℕ} {k : ℕ}
  {q : ℕ → Finset ℤ} {v : ℕ → ℝ}

private theorem avg_pair_le (hθ : 0 < θ) (hθ' : θ ≤ 1)
    {T T' : Finset ℤ} (ht : T ⊆ S) (ht' : T' ⊆ S)
    (hT : T.card = k) (hT' : T'.card = k)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    avg θ S (fun M => (x * (probe θ k T M - 1)) * (y * (probe θ k T' M - 1))) ≤
      if ¬ Disjoint T T' then 1 / θ ^ k else 0 := by
  rw [show (fun M => (x * (probe θ k T M - 1)) * (y * (probe θ k T' M - 1))) =
        (fun M => (x * y) * ((probe θ k T M - 1) * (probe θ k T' M - 1))) from
          funext fun _ => mul_mul_mul_comm .., avg_mul]
  apply (le_abs_self _).trans
  rw [abs_mul, abs_mul, ite_not]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left (abs_nonneg _) hx).trans
    hy)).trans
    (abs_cov_le hθ hθ' ht hT ht' hT')

theorem avg_noise_le (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hq : ∀ d ∈ R, q d ⊆ S) (hk : ∀ d ∈ R, (q d).card = k)
    (hd : ∀ d ∈ R, (R.filter (fun e => ¬ Disjoint (q d) (q e))).card ≤ k ^ 2)
    (hv : ∀ d ∈ R, |v d| ≤ 1) :
    avg θ S (fun M => (∑ d ∈ R, v d * (probe θ k (q d) M - 1)) ^ 2) ≤
      R.card * ((k : ℝ) ^ 2 / θ ^ k) := by
  let a := fun (d : ℕ) M => v d * (probe θ k (q d) M - 1)
  have expand : (fun M => (∑ d ∈ R, a d M) ^ 2) =
      (fun M => ∑ d ∈ R, ∑ e ∈ R, a d M * a e M) := by
    funext M
    rw [sq, sum_mul]
    exact sum_congr rfl fun d _ => mul_sum _ _ _
  change avg θ S (fun M => (∑ d ∈ R, a d M) ^ 2) ≤ _
  rw [expand, avg_sum _ _ _ (fun d M => ∑ e ∈ R, a d M * a e M)]
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d hrd => ?_
  rw [avg_sum _ _ _ (fun e M => a d M * a e M)]
  refine (sum_le_sum fun e hre => avg_pair_le hθ hθ' (hq d hrd) (hq e hre)
    (hk d hrd) (hk e hre) (hv d hrd) (hv e hre)).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hd d hrd) (pow_pos hθ _).le

theorem abs_average_le {w : ℝ} (hw : (R.card : ℝ) ≤ w) (hv : ∀ d ∈ R, |v d| ≤ 1) :
    |(∑ d ∈ R, v d) / w| ≤ 1 := by
  rcases eq_or_lt_of_le ((Nat.cast_nonneg R.card).trans hw) with he | he
  · simp [← he]
  rw [abs_div, abs_of_pos he, div_le_one he]
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_card_nsmul R _ 1 hv).trans (by simpa using hw)

theorem avg_clipped_le (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hq : ∀ d ∈ R, q d ⊆ S) (hk : ∀ d ∈ R, (q d).card = k)
    (hd : ∀ d ∈ R, (R.filter (fun e => ¬ Disjoint (q d) (q e))).card ≤ k ^ 2)
    (hv : ∀ d ∈ R, |v d| ≤ 1)
    {w U : ℝ} (hw : (R.card : ℝ) ≤ w) (hU : 0 < U) (hUw : U ≤ w) :
    avg θ S (fun M => ((∑ d ∈ R, v d) / w -
        clip ((∑ d ∈ R, v d * probe θ k (q d) M) / w)) ^ 2) ≤
      (k : ℝ) ^ 2 / (U * θ ^ k) := by
  have hp := hU.trans_le hUw
  calc
    _ ≤ avg θ S (fun M => (∑ d ∈ R, v d * (probe θ k (q d) M - 1)) ^ 2 / w ^ 2) := by
      apply sum_le_sum
      intro M _
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (pow_nonneg hθ.le _) (pow_nonneg (sub_nonneg.mpr hθ') _))
      simp only [mul_sub, mul_one, sum_sub_distrib, ← div_pow, sub_div]
      rw [← sq_abs, ← sq_abs (_ / _ - _ / _), abs_sub_comm (_ / _) (_ / _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (clip_dist (abs_average_le hw hv) _) _
    _ ≤ w * ((k : ℝ) ^ 2 / θ ^ k) / w ^ 2 := by
      rw [avg_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact (avg_noise_le hθ hθ' hq hk hd hv).trans (mul_le_mul_of_nonneg_right hw (by positivity))
    _ = (k : ℝ) ^ 2 / (w * θ ^ k) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_right hUw (by positivity))

end Chowla.Sample
