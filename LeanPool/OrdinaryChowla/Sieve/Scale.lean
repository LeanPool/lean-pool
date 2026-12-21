/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sieve.Bands
public import LeanPool.OrdinaryChowla.Sieve.Bounds
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Choosing the sieve scale

Use the largest endpoint z obtained by repeated squaring from 2^R
with z to the power 26(R+1)2^s + 1 at most P. The exponent exceeds
the expense of the mixed divisor expansion by one.
-/

@[expose] public section
noncomputable section

/-! ## Summing the model error over all bands

The truncation depth grows towards the smaller primes. Its error
and the local two-form errors give two geometric series in opposite
orders. The resulting bound is uniform in the number of bands.
-/

section

open Finset
open scoped BigOperators

namespace Chowla.Sieve
variable {R k m t : ℕ}

lemma bands_recip (hR : 0 < R) (i : Fin k) :
    (∑ p ∈ bands R k i, (p.val : ℝ)⁻¹) ≤ 4 :=
  band_recip hR (edge_mono R i.isLt)

lemma bands_inv_density (hR : 0 < R) (i : Fin k) :
    (density Subtype.val (bands R k i))⁻¹ ≤ (2 : ℝ) ^ 16 := by
  refine (inv_density_bound Subtype.val _ (fun p _ => (index_prime p).two_le)).trans ?_
  calc
    _ ≤ Real.exp ((8 : ℕ) * (1 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      push_cast
      linarith [bands_recip hR i]
    _ = Real.exp 1 ^ 8 := Real.exp_natCast_mul _ _
    _ ≤ (4 : ℝ) ^ 8 := pow_le_pow_left₀ (Real.exp_pos 1).le
      (Real.exp_one_lt_three.le.trans (by norm_num)) _
    _ = _ := by norm_num

lemma bands_mgf (hR : 0 < R) (ht : t ≤ m) (i : Fin k) :
    (∏ p ∈ bands R k i, (1 + (4 : ℝ) ^ t * (t * (p.val : ℝ)⁻¹))) ≤
      Real.exp (4 ^ m * (m * (4 : ℝ))) := by
  refine (Real.prod_one_add_le_exp_sum _ (f := fun p : PrimesTo (edge R k) => (4 : ℝ) ^ t *
    (t * (p.val : ℝ)⁻¹)) (fun p => by positivity)).trans ?_
  apply Real.exp_le_exp.mpr
  rw [← mul_sum, ← mul_sum]
  have hs := bands_recip hR i
  have hns : 0 ≤ ∑ p ∈ bands R k i, (p.val : ℝ)⁻¹ :=
    sum_nonneg (fun _ _ => by positivity)
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) ht)
    (mul_le_mul (by exact_mod_cast ht) hs hns (by positivity)) (by positivity) (by positivity)

lemma exp_index (hR : 0 < R) (j : ℕ) : R + j ≤ R * 2 ^ j := by
  have h := Nat.mul_le_mul_left R (show j + 1 ≤ 2 ^ j from j.lt_two_pow_self)
  rw [Nat.mul_add, Nat.mul_one] at h
  have h' : j ≤ R * j := Nat.le_mul_of_pos_left _ hR
  omega

lemma bands_second (hR : 0 < R) (ht : t ≤ m) (i : Fin k) :
    (∑ p ∈ bands R k i, (t : ℝ) ^ 2 * ((p.val : ℝ)⁻¹) ^ 2) ≤
      (m : ℝ) ^ 2 * 4 * (2⁻¹ : ℝ) ^ (R + i.val) := by
  have hhalf (p) (hp : p ∈ bands R k i) :
      (p.val : ℝ)⁻¹ ≤ (2⁻¹ : ℝ) ^ (R + i.val) := by
    rw [inv_pow]
    apply (inv_le_inv₀ (by have := (index_prime p).pos; positivity) (by positivity)).mpr
    exact_mod_cast (Nat.pow_le_pow_right (by decide : (0 : ℕ)<2)
      (exp_index hR i.val)).trans ((mem_band p).mp hp).1.le
  calc
    _ ≤ ∑ p ∈ bands R k i, (m : ℝ) ^ 2 * (p.val : ℝ)⁻¹ * (2⁻¹ : ℝ) ^ (R + i.val) := by
      refine sum_le_sum fun p hp => ?_
      rw [sq ((p.val : ℝ)⁻¹), ← mul_assoc]
      gcongr
      exact hhalf p hp
    _ = (m : ℝ) ^ 2 * (∑ p ∈ bands R k i, (p.val : ℝ)⁻¹) * (2⁻¹ : ℝ) ^ (R + i.val) := by
      rw [← sum_mul, ← mul_sum]
    _ ≤ _ := by gcongr; exact bands_recip hR i

/-- A constant depending only on the number of vertices. -/
def localConstant (m : ℕ) : ℝ :=
  (2 : ℝ) ^ (16 * m) * (Real.exp (4 ^ m * (m * (4 : ℝ))) + m ^ 2 * 4)

lemma localConstant_nonneg (m : ℕ) : 0 ≤ localConstant m := by unfold localConstant; positivity

lemma bands_error (hR : 0 < R) (ht : t ≤ m) (i : Fin k) :
    blockError Subtype.val (bands R k i) (depth R k i) t ≤
      localConstant m * ((2⁻¹ : ℝ) ^ (depth R k i) + (2⁻¹ : ℝ) ^ (R + i.val)) := by
  let D := density Subtype.val (bands R k i)
  have hD : 0 < D := density_pos (fun p => (index_prime p).two_le) _
  have hpow : (D ^ t)⁻¹ ≤ (2 : ℝ) ^ (16 * m) := by
    rw [← inv_pow, pow_mul]
    exact (pow_le_pow_left₀ (inv_pos.mpr hD).le (bands_inv_density hR i) t).trans
      (pow_le_pow_right₀ (by norm_num) ht)
  unfold blockError localConstant
  rw [mul_assoc ((2 : ℝ) ^ (16 * m))]
  refine mul_le_mul hpow ?_ ?_ (by positivity)
  · rw [div_eq_mul_inv, ← inv_pow]
    have hhalf : (2⁻¹ : ℝ) ^ (2 * depth R k i) ≤ (2⁻¹ : ℝ) ^ (depth R k i) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    have he := mul_le_mul (bands_mgf hR ht i) hhalf (by positivity) (Real.exp_pos _).le
    refine (add_le_add he (bands_second hR ht i)).trans ?_
    rw [add_mul, mul_add, mul_add]
    exact add_le_add (le_add_of_nonneg_right
      (by positivity)) (le_add_of_nonneg_left (by positivity))
  · exact add_nonneg (div_nonneg (prod_nonneg fun _ _ => by positivity) (by positivity))
      (sum_nonneg fun _ _ => by positivity)

lemma half_sum (R k : ℕ) :
    (∑ i : Fin k, (2⁻¹ : ℝ) ^ (R + i.val)) ≤ 2 * (2⁻¹ : ℝ) ^ R := by
  simp only [pow_add]
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun j => (2⁻¹ : ℝ) ^ j), mul_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith [geom_sum_mul_neg (2⁻¹ : ℝ) k, show 0 ≤ (2⁻¹ : ℝ) ^ k by positivity]

lemma half_sum_rev (R k : ℕ) :
    (∑ i : Fin k, (2⁻¹ : ℝ) ^ (depth R k i)) ≤ 2 * (2⁻¹ : ℝ) ^ R := by
  have he := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin k))
    (fun i => (2⁻¹ : ℝ) ^ (R + i.val))
  have hd (i : Fin k) : depth R k i = R + (Fin.revPerm i).val := by
    change R + (k - 1 - i.val) = R + (Fin.rev i).val
    rw [Fin.val_rev]
    omega
  simp only [hd]
  exact he.le.trans (half_sum R k)

lemma total_error (hR : 0 < R) (ht : t ≤ m) (k : ℕ) :
    (∑ i : Fin k, blockError Subtype.val (bands R k i) (depth R k i) t) ≤
      4 * localConstant m * (2⁻¹ : ℝ) ^ R := by
  refine (sum_le_sum (fun i _ => bands_error hR ht i)).trans ?_
  rw [← mul_sum, sum_add_distrib]
  have hh := mul_le_mul_of_nonneg_left (add_le_add (half_sum_rev R k) (half_sum R k))
    (localConstant_nonneg m)
  linarith

lemma blockError_nonneg {κ : Type*} {q : κ → ℕ} (hq : ∀ p, 2 ≤ q p)
    (B : Finset κ) (r t : ℕ) : 0 ≤ blockError q B r t := by
  unfold blockError
  have := density_pos hq B
  exact mul_nonneg (by positivity) (add_nonneg
    (div_nonneg (prod_nonneg fun _ _ => by positivity) (by positivity))
    (sum_nonneg fun _ _ => by positivity))

/-- Constant in the estimate comparing the local factors with their model. -/
def modelConstant (m : ℕ) : ℝ := 4 * localConstant m * Real.exp (4 * localConstant m)

theorem model_bound (hR : 0 < R) (ht : t ≤ m) (k : ℕ) :
    modelError Subtype.val (bands R k) (depth R k) t ≤ modelConstant m * (2⁻¹ : ℝ) ^ R := by
  let C := 4 * localConstant m
  let a := (2⁻¹ : ℝ) ^ R
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (localConstant_nonneg _)
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have h1 := Real.prod_one_add_le_exp_sum univ
    (fun i : Fin k => blockError_nonneg (fun p => (index_prime p).two_le)
      (bands R k i) (depth R k i) t)
  have h2 := h1.trans (Real.exp_le_exp.mpr (total_error hR ht k))
  have h3 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(C * a))) (Real.exp_pos (C * a)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
  have h4 := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right hC ha')) (mul_nonneg hC ha)
  unfold modelError
  change _ ≤ C * Real.exp C * a
  change _ ≤ Real.exp (C * a) at h2
  linarith

end Chowla.Sieve

end

/-! ## Quantitative cost of the CRT comparison

A truncation of degree 2r at a band ending at 2^(2L) costs
at most 2^(10 L r), including the modulus factor.
-/

section

open Finset
open scoped BigOperators

namespace Chowla.Sieve
variable {R k m t : ℕ}

lemma bands_cost (hR : 0 < R) (i : Fin k) :
    cost Subtype.val (bands R k i) (depth R k i) ≤
      (2 : ℝ) ^ (10 * (R * 2 ^ i.val) * depth R k i) := by
  let L := R * 2 ^ i.val
  let x := (2 : ℝ) ^ (2 * L)
  have hL : 1 ≤ L := show 0 < L by unfold L; positivity
  have he : (edge R (i.val + 1) : ℝ) = x := by rw [edge_succ]; push_cast; rfl
  have hx : 1 ≤ x := one_le_pow₀ (by norm_num)
  have hcard : ((bands R k i).card : ℝ) ≤ x := by
    rw [← he]
    exact_mod_cast card_band_le _ _ _
  have hp (p) (hp : p ∈ bands R k i) : (p.val : ℝ) ≤ x := by
    rw [← he]
    exact_mod_cast ((mem_band p).mp hp).2
  have hb : 1 + (bands R k i).card * x ≤ (2 : ℝ) ^ (5 * L) := by
    calc
      _ ≤ x * x + x * x := add_le_add (one_le_mul_of_one_le_of_one_le hx hx)
        (mul_le_mul_of_nonneg_right hcard (zero_le_one.trans hx))
      _ = (2 : ℝ) ^ (2 * L + 2 * L + 1) := by
        unfold x
        rw [pow_succ, pow_add]
        ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ (1 + (bands R k i).card * x) ^ (2 * depth R k i) :=
      cost_le (zero_le_one.trans hx) hp _
    _ ≤ ((2 : ℝ) ^ (5 * L)) ^ (2 * depth R k i) :=
      pow_le_pow_left₀ (by unfold x; positivity) hb _
    _ = _ := by rw [← pow_mul]; congr 1; unfold L; ring

lemma bands_cost_normalized (hR : 0 < R) (i : Fin k) (t : ℕ) :
    (density Subtype.val (bands R k i) ^ t)⁻¹ *
        cost Subtype.val (bands R k i) (depth R k i) ^ t ≤
      (2 : ℝ) ^ ((16 + 10 * (R * 2 ^ i.val) * depth R k i) * t) := by
  rw [← inv_pow, ← mul_pow, pow_mul, pow_add]
  have hD := density_pos (fun p => (index_prime p).two_le) (bands R k i)
  have hc := cost_nonneg Subtype.val (bands R k i) (depth R k i)
  exact pow_le_pow_left₀ (mul_nonneg (inv_pos.mpr hD).le hc)
    (mul_le_mul (bands_inv_density hR i) (bands_cost hR i) hc (by positivity)) t

lemma geom_two (k : ℕ) : ∑ i ∈ range k, 2 ^ i ≤ (2 : ℕ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, pow_succ]; omega

lemma weighted_depth_range (R k : ℕ) :
    (∑ i ∈ range k, 2 ^ i * (R + (k - 1 - i))) ≤ 2 ^ k * (R + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he (i : ℕ) (hi : i ∈ range k) :
        2 ^ i * (R + (k + 1 - 1 - i)) = 2 ^ i * (R + (k - 1 - i)) + 2 ^ i := by
      rw [← Nat.mul_succ]
      congr 1
      have := mem_range.mp hi
      omega
    rw [sum_range_succ, sum_congr rfl he, sum_add_distrib]
    calc
      _ ≤ 2 ^ k * (R + 1) + 2 ^ k + 2 ^ k * (R + (k + 1 - 1 - k)) :=
        Nat.add_le_add_right (add_le_add ih (geom_two k)) _
      _ = _ := by simp only [Nat.add_sub_cancel, Nat.sub_self, add_zero, pow_succ]; ring

lemma total_depth (hR : 0 < R) (k : ℕ) :
    (∑ i : Fin k, (16 + 10 * (R * 2 ^ i.val) * depth R k i)) ≤
      (R * 2 ^ k) * (26 * (R + 1)) := by
  have hsum : (∑ i : Fin k, 2 ^ i.val * depth R k i) ≤ 2 ^ k * (R + 1) := by
    unfold depth
    rw [Fin.sum_univ_eq_sum_range (fun j => 2 ^ j * (R + (k - 1 - j)))]
    exact weighted_depth_range R k
  have hle : k ≤ R * 2 ^ k * (R + 1) :=
    k.lt_two_pow_self.le.trans ((Nat.le_mul_of_pos_left _ hR).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos R)))
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  calc
    _ = k * 16 + 10 * R * (∑ i : Fin k, 2 ^ i.val * depth R k i) := by
      rw [mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    _ ≤ (R * 2 ^ k * (R + 1)) * 16 + 10 * R * (2 ^ k * (R + 1)) := by gcongr
    _ = _ := by ring

theorem expansion_bound (hR : 0 < R) (ht : t ≤ m) (k : ℕ) :
    expansionCost Subtype.val (bands R k) (depth R k) t ≤
      (edge R k : ℝ) ^ (26 * (R + 1) * m) := by
  have hd (i : Fin k) : 0 < density Subtype.val (bands R k i) :=
    density_pos (fun p => (index_prime p).two_le) _
  refine (prod_le_prod₀ (fun i _ => mul_nonneg (inv_pos.mpr (pow_pos (hd i) t)).le
    (pow_nonneg (cost_nonneg _ _ _) t)) (fun i _ => bands_cost_normalized hR i t)).trans ?_
  rw [prod_pow_eq_pow_sum, ← sum_mul, edge, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← mul_assoc]
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul (total_depth hR k) ht)

end Chowla.Sieve

end

open Finset
open scoped BigOperators

namespace Chowla.Sieve

/-- Sieve depth parameter determined by the starting level and the cube dimension. -/
def level (s R : ℕ) : ℕ := 26 * (R + 1) * 2 ^ s + 1

/-- Size threshold for the prescribed sieve level. -/
def threshold (s R : ℕ) : ℕ := 2 ^ (R * level s R)

/-- Number of candidate bands used at scale P. -/
def height (s R P : ℕ) : ℕ := Nat.log 2 (Nat.log (threshold s R) P)

/-- The weight used at order s and truncation parameter R. -/
def weight (s R P : ℕ) : ℕ → ℝ := sieve R (height s R P)

/-- Loss in comparing the logarithmic prime weight to the nonnegative weight. -/
def loss (s R : ℕ) : ℝ := 2 * level s R * (Real.exp 10 * (R : ℝ) ^ 8)

variable {s R P N t : ℕ}

lemma level_gt (s R : ℕ) : 1 < level s R := by
  unfold level
  have : 0 < 26 * (R + 1) * 2 ^ s := by positivity
  omega

lemma threshold_gt (s : ℕ) (hR : 0 < R) : 1 < threshold s R := by
  have : 0 < level s R := Nat.zero_lt_one.trans (level_gt s R)
  exact one_lt_pow₀ (by decide : (1 : ℕ) < 2) (by positivity)

lemma edge_gt (hR : 0 < R) (k : ℕ) : 1 < edge R k :=
  one_lt_pow₀ (by decide : (1 : ℕ) < 2) (by positivity)

lemma threshold_pow (s R k : ℕ) :
    threshold s R ^ (2 ^ k) = edge R k ^ level s R := by
  rw [threshold, edge, ← pow_mul, ← pow_mul]
  congr 1
  ring

lemma in_scale (hR : 0 < R) (hP : threshold s R ≤ P) :
    edge R (height s R P) ^ level s R ≤ P ∧ P < edge R (height s R P) ^ (2 * level s R) := by
  let a := threshold s R
  let n := Nat.log a P
  let k := Nat.log 2 n
  have ha : 1 < a := threshold_gt s hR
  have hn : 0 < n := Nat.log_pos ha hP
  have hP' : 0 < P := (Nat.zero_lt_one.trans ha).trans_le hP
  constructor
  · rw [← threshold_pow]
    exact (Nat.pow_le_pow_right (Nat.zero_lt_one.trans ha)
      (Nat.pow_log_le_self 2 hn.ne')).trans (Nat.pow_log_le_self a hP'.ne')
  · have h : P < a ^ (2 ^ (k + 1)) :=
      (Nat.lt_pow_succ_log_self ha P).trans_le (Nat.pow_le_pow_right (Nat.zero_lt_one.trans ha)
        (Nat.lt_pow_succ_log_self (by decide : (1 : ℕ) < 2) n))
    have he : a ^ (2 ^ (k + 1)) = edge R k ^ (2 * level s R) := by
      rw [pow_succ, pow_mul, show a = threshold s R from rfl, threshold_pow, ← pow_mul,
        mul_comm (level s R) 2]
    rw [he] at h
    exact h

lemma edge_lt_scale (hR : 0 < R) (hP : threshold s R ≤ P) :
    edge R (height s R P) < P := by
  have h := pow_lt_pow_right₀ (edge_gt hR (height s R P)) (level_gt s R)
  rw [pow_one] at h
  exact h.trans_le (in_scale hR hP).1

lemma weight_nonneg (s R P n : ℕ) : 0 ≤ weight s R P n := sieve_nonneg _ _ _

lemma loss_pos (s : ℕ) (hR : 0 < R) : 0 < loss s R := by
  have : 0 < level s R := Nat.zero_lt_one.trans (level_gt s R)
  unfold loss
  positivity

/-- Domination at every prime above P. -/
theorem prime_le_weight (hR : 0 < R) (hP : threshold s R ≤ P) {n : ℕ}
    (hp : n.Prime) (hn : P ≤ n) :
    Real.log P ≤ loss s R * weight s R P n := by
  have he := edge_lt_scale hR hP
  have htop := (in_scale hR hP).2
  have hP0 : 0 < P := (edge_pos _ _).trans he
  have hp' := sieve_prime hR hp (he.trans_le hn)
  calc
    _ ≤ Real.log (((edge R (height s R P) ^ (2 * level s R) : ℕ) : ℝ)) :=
      Real.log_le_log (Nat.cast_pos.mpr hP0) (by exact_mod_cast htop.le)
    _ = 2 * level s R * Real.log (edge R (height s R P)) := by
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      rfl
    _ ≤ 2 * level s R * (sieve R (height s R P) n * (Real.exp 10 * (R : ℝ) ^ 8)) :=
      mul_le_mul_of_nonneg_left hp' (by positivity)
    _ = _ := by unfold weight loss; ring

theorem cost_at_scale (hR : 0 < R) (hP : threshold s R ≤ P) (hN : P ≤ N)
    (ht : t ≤ 2 ^ s) :
    expansionCost Subtype.val (bands R (height s R P)) (depth R (height s R P)) t
      ≤ (N : ℝ) * (2⁻¹ : ℝ) ^ R := by
  let k := height s R P
  let e := 26 * (R + 1) * 2 ^ s
  refine (expansion_bound hR ht k).trans ?_
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have he : edge R k ^ e * 2 ^ R ≤ N := by
    have hz : 2 ^ R ≤ edge R k := by simpa using edge_mono R (Nat.zero_le k)
    refine (Nat.mul_le_mul_left (edge R k ^ e) hz).trans ?_
    rw [← pow_succ]
    exact (in_scale hR hP).1.trans hN
  exact_mod_cast he

end Chowla.Sieve
