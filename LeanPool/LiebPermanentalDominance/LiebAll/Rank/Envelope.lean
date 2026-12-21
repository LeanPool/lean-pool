/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.CubicCorners
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Gain

/-!
# A multiplicative bound for the negative full-strip margin

Write H and L for the two positive evaluations. We will bound the positive part of
L − (59/60)H by a multiple of L⁴/H³. The latter has a product formula. We compare
it to the minimum contribution of a three-box selection to the third Schmidt gain.
-/

public section
namespace LiebAll.Rank
open Finset

theorem margin_le {L H : ℚ} (hh : 0 < H) :
    L - 59/60*H ≤ (27/256)*(60/59)^3 * (L^4/H^3) := by
  have h : 0 ≤ (3*60*L - 4*59*H)^2 * ((3*60*L + 4*59*H)^2 + 2*(4*59*H)^2) :=
    mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (by positivity))
  field_simp
  linarith only [h]

theorem capped_prod {S U : Finset ℕ} (hs : S ⊆ U) (f : ℕ → ℚ)
    (hf : ∀ x ∈ S, 0 ≤ f x) (c : ℚ) (hc : 0 < c) :
    (∏ x ∈ S, f x) ≤ c^S.card * ∏ x ∈ U, max 1 (f x / c) := by
  have he : (∏ x ∈ S, f x) = c^S.card * ∏ x ∈ S, (f x / c) := by
    rw [prod_div_distrib, prod_const, mul_div_cancel₀ _ (pow_ne_zero _ hc.ne')]
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hc.le _)
  apply le_trans (prod_le_prod₀ (fun x hx => div_nonneg (hf x hx) hc.le)
    (fun x _ => le_max_right 1 (f x / c)))
  exact prod_le_prod_of_subset_of_one_le₀ hs (fun _ _ => zero_le_one.trans (le_max_left _ _))
    (fun x _ _ => le_max_left _ _)

/-- The pointwise factor in the cubic comparison of reflected strip products. -/
@[expose] def factor (q r x : ℕ) : ℚ :=
  (x : ℚ)^4 / ((((r+q : ℕ) : ℚ) + x)^3 * (x+1))

/-- The cubic factor weighted by the distance to the upper endpoint. -/
@[expose] def factorRest (q r x : ℕ) : ℚ :=
  factor q r x * ((2*q-2+1-x : ℕ) : ℚ)

/-- An upper bound assembled from a baseline cubic factor and the exceptional factors on the
interval. -/
@[expose] def cap (q r : ℕ) (I : Finset ℕ) : ℚ :=
  ((up r q : ℚ)^3 / (down q q : ℚ)^4) *
    ((153/1000)^3 * ∏ x ∈ I, max 1 (factor q r x / (153/1000))) *
    ((9/10)^(q-3) * ∏ x ∈ I, max 1 (factorRest q r x / (9/10)))

theorem cap_le {S J I : Finset ℕ} {q r : ℕ}
    (hs : S ⊆ I) (hj : J ⊆ S) (hc : J.card = 3) (hi : S.card = q)
    (hb : ∀ x ∈ S, x ≤ 2 * q - 2) :
    let H := (∏ x ∈ S, (((r+q : ℕ) : ℚ) + x)) / up r q
    let L := (∏ x ∈ S, (x : ℚ)) / down q q
    L^4/H^3 ≤ cap q r I *
      ((∏ x ∈ S, (((x : ℚ)+1) / ((2*q-2+1-x : ℕ) : ℚ))) *
        ∏ x ∈ J, ((2*q-2+1-x : ℕ) : ℚ)) := by
  let V := (∏ x ∈ S, (((x : ℚ)+1) / ((2*q-2+1-x : ℕ) : ℚ))) *
      ∏ x ∈ J, ((2*q-2+1-x : ℕ) : ℚ)
  have hv : 0 ≤ V := by
    apply mul_nonneg <;> exact prod_nonneg fun x _ => by positivity
  have hden : 0 < ∏ x ∈ S, ((2*q-2+1-x : ℕ) : ℚ) := by
    refine prod_pos fun x hx => Nat.cast_pos.mpr ?_
    have := hb x hx
    omega
  have hrest : S \ J ⊆ I := sdiff_subset.trans hs
  have h₁ := capped_prod (hj.trans hs) (factor q r)
    (fun _ _ => by unfold factor; positivity) (153/1000) (by norm_num)
  have h₂ := capped_prod hrest (factorRest q r)
    (fun _ _ => by unfold factorRest factor; positivity) (9/10) (by norm_num)
  rw [hc] at h₁
  rw [card_sdiff_of_subset hj, hi, hc] at h₂
  have h₃ := mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (prod_nonneg fun _ _ => by unfold factorRest factor; positivity)
      (by exact le_trans (prod_nonneg fun _ _ => by unfold factor; positivity) h₁))
    (by positivity : 0 ≤ (up r q : ℚ)^3 / (down q q : ℚ)^4)
  rw [← mul_assoc, ← mul_assoc] at h₃
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h₃ hv)
  unfold factorRest
  rw [prod_mul_distrib, mul_assoc _ (∏ x ∈ J, factor q r x), ← mul_assoc (∏ x ∈ J, factor q r x),
    mul_comm (∏ x ∈ J, factor q r x), prod_sdiff hj]
  have hd := prod_sdiff (f := fun x => ((2*q-2+1-x : ℕ) : ℚ)) hj
  rw [prod_div_distrib]
  unfold factor
  rw [prod_div_distrib, prod_mul_distrib, prod_pow, prod_pow]
  have he : (∏ x ∈ S \ J, ((2*q-2+1-x : ℕ) : ℚ)) *
      ((∏ x ∈ S, ((x : ℚ)+1)) / (∏ x ∈ S, ((2*q-2+1-x : ℕ) : ℚ)) *
        ∏ x ∈ J, ((2*q-2+1-x : ℕ) : ℚ)) = ∏ x ∈ S, ((x : ℚ)+1) := by
    rw [mul_left_comm, hd, div_mul_cancel₀ _ hden.ne']
  rw [mul_assoc, mul_assoc, he]
  have hpos : (∏ x ∈ S, ((x : ℚ)+1)) ≠ 0 := (prod_pos fun _ _ => by positivity).ne'
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp

end LiebAll.Rank
