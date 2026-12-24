/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Tilt
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Region

/-! # Product bounds for exponentially tilted slices -/
public section
namespace LiebAll.Rank
open Finset Lieb Lieb.Durfee

/-- The common pointwise factor after extracting the exponential tilt. -/
@[expose] def tiltBase (s k : ℕ) (t : ℚ) (x : ℕ) : ℚ :=
  (x : ℚ)^(s+1) / (((24:ℚ) + x)^s * (x+1) * t^(k*(27-x)))

/-- The pointwise tilted factor for a selected marked entry. -/
@[expose] def tiltAt (s k : ℕ) (t : ℚ) (x : ℕ) : ℚ :=
  tiltBase s k t x * t^(14*(27-x))

/-- The complementary factor for an unmarked entry. -/
@[expose] def tiltRest (s k : ℕ) (t : ℚ) (x : ℕ) : ℚ :=
  tiltBase s k t x * ((27-x : ℕ) : ℚ)

/-- The joint product cap for the tilted weights of fixed and variable entries. -/
@[expose] def tiltCap (s k : ℕ) (t μ ν : ℚ) (T I : Finset ℕ) : ℚ :=
  let W := fun x => max (tiltAt s k t x / μ) (tiltRest s k t x / ν)
  ((up 10 14 : ℚ)^s / (down 14 14 : ℚ)^(s+1)) * t^(phase k) *
    ((μ^k * ν^(14-k)) * ((∏ x ∈ T, W x) * ∏ x ∈ I, max 1 (W x)))

/-- The reflected mark product together with the tilt and its correction exponent. -/
@[expose] def tiltValue (k : ℕ) (t : ℚ) (S J : Finset ℕ) : ℚ :=
  (∏ x ∈ J, ((27-x : ℕ) : ℚ)) * t^(k * tipSum S) / t^(14 * tipSum J + phase k)

/-- The normalized ratio of the low and high products raised to consecutive exponents. -/
@[expose] def slope (s : ℕ) (S : Finset ℕ) : ℚ :=
  ((∏ x ∈ S, (x : ℚ)) / down 14 14)^(s+1) /
    ((∏ x ∈ S, (24+(x : ℚ))) / up 10 14)^s

/-- The product of the forward-to-reflected factor ratios. -/
@[expose] def rate (S : Finset ℕ) : ℚ :=
  ∏ x ∈ S, (((x : ℚ)+1) / ((27-x : ℕ) : ℚ))

private theorem scale_prod (k : ℕ) (t : ℚ) (S : Finset ℕ) :
    ∏ x ∈ S, t^(k*(27-x)) = t^(k * tipSum S) := by
  rw [prod_pow_eq_pow_sum, tipSum, mul_sum]

theorem tilt_cap_le {s k : ℕ} {t μ ν : ℚ} {T I S J : Finset ℕ}
    (ht : 0 < t) (hm : 0 < μ) (hn : 0 < ν)
    (hT : T ⊆ S) (hi : S \ T ⊆ I) (hb : ∀ x ∈ S, x ≤ 26)
    (hj : J ⊆ S) (hs : S.card = 14) (hk : J.card = k) :
    slope s S ≤ tiltCap s k t μ ν T I * (tiltValue k t S J * rate S) := by
  have hden : 0 < ∏ x ∈ S, ((27-x : ℕ) : ℚ) := by
    refine prod_pos fun x hx => Nat.cast_pos.mpr ?_
    have := hb x hx
    omega
  have hpos : 0 < ∏ x ∈ S, ((x : ℚ)+1) := prod_pos fun _ _ => by positivity
  have hprod := joint_prod_le (tiltAt s k t) (tiltRest s k t)
    (fun _ => by unfold tiltAt tiltBase; positivity)
    (fun _ => by unfold tiltRest tiltBase; positivity) hm hn hT hi hj hs hk
  have hv : 0 ≤ tiltValue k t S J * rate S := by
    unfold tiltValue rate
    positivity
  unfold tiltCap
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hprod (by positivity)) hv)
  have h₁ : (∏ x ∈ J, tiltAt s k t x) * (∏ x ∈ S \ J, tiltRest s k t x) =
      (∏ x ∈ S, tiltBase s k t x) * t^(14 * tipSum J) *
        (∏ x ∈ S \ J, ((27-x : ℕ) : ℚ)) := by
    unfold tiltAt tiltRest
    rw [prod_mul_distrib, prod_mul_distrib, scale_prod, mul_mul_mul_comm,
      mul_comm (∏ x ∈ J, tiltBase s k t x), prod_sdiff hj, mul_assoc]
  rw [h₁]
  unfold tiltBase tiltValue rate slope
  rw [prod_div_distrib, prod_mul_distrib, prod_mul_distrib, prod_pow, prod_pow,
    scale_prod, prod_div_distrib, pow_add t]
  have hd := prod_sdiff (f := fun x => ((27-x : ℕ) : ℚ)) hj
  rw [mul_assoc, mul_assoc, mul_assoc _ (∏ x ∈ S \ J, ((27-x : ℕ) : ℚ)), show (∏ x ∈ S \ J,
    ((27-x : ℕ) : ℚ)) *
      ((∏ x ∈ J, ((27-x : ℕ) : ℚ)) * t^(k * tipSum S) /
      (t^(14 * tipSum J) * t^(phase k)) *
      ((∏ x ∈ S, ((x : ℚ)+1)) / (∏ x ∈ S, ((27-x : ℕ) : ℚ)))) =
      t^(k * tipSum S) / (t^(14 * tipSum J) * t^(phase k)) * (∏ x ∈ S, ((x : ℚ)+1)) by
    rw [← mul_assoc, ← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, hd]
    field_simp]
  simp only [div_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp

end LiebAll.Rank
