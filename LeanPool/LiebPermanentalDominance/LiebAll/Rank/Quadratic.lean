/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Envelope

/-! # The multiplicative cap for L³/H² and arbitrary degree -/

public section
namespace LiebAll.Rank
open Finset

theorem quadratic_margin {L H c : ℚ} (hl : 0 ≤ L) (hh : 0 < H) (hc : 0 < c) :
    L - c*H ≤ 4/(27*c^2) * (L^3/H^2) := by
  have h : 0 ≤ (2*L - 3*c*H)^2 * (L + 3*c*H) := by positivity
  field_simp
  linarith only [h]

/-- The pointwise rational weight for the quadratic strip comparison. -/
@[expose] def weightAt (q r x : ℕ) : ℚ :=
  (x : ℚ)^3 / ((((r+q : ℕ) : ℚ) + x)^2 * (x+1))

/-- The quadratic comparison weight with its complementary endpoint factor. -/
@[expose] def weightRest (q r x : ℕ) : ℚ :=
  weightAt q r x * ((2*q-2+1-x : ℕ) : ℚ)

/-- The product cap for a quadratic comparison over an interval of strip entries. -/
@[expose] def quadraticCap (q r k : ℕ) (μ ν : ℚ) (I : Finset ℕ) : ℚ :=
  ((up r q : ℚ)^2 / (down q q : ℚ)^3) *
    (μ^k * ∏ x ∈ I, max 1 (weightAt q r x / μ)) *
    (ν^(q-k) * ∏ x ∈ I, max 1 (weightRest q r x / ν))

theorem quadratic_of_prod {S J : Finset ℕ} {q r : ℕ} {K : ℚ}
    (hj : J ⊆ S)
    (h₃ : ((up r q : ℚ) ^ 2 / (down q q : ℚ) ^ 3) *
      (∏ x ∈ J, weightAt q r x) * (∏ x ∈ S \ J, weightRest q r x) ≤ K)
    (hb : ∀ x ∈ S, x ≤ 2 * q - 2) :
    let H := (∏ x ∈ S, (((r+q : ℕ) : ℚ) + x)) / up r q
    let L := (∏ x ∈ S, (x : ℚ)) / down q q
    L^3/H^2 ≤ K *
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
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h₃ hv)
  unfold weightRest
  rw [prod_mul_distrib, mul_assoc _ (∏ x ∈ J, weightAt q r x), ← mul_assoc (∏ x ∈ J,
    weightAt q r x),
    mul_comm (∏ x ∈ J, weightAt q r x), prod_sdiff hj]
  have hd := prod_sdiff (f := fun x => ((2*q-2+1-x : ℕ) : ℚ)) hj
  rw [prod_div_distrib]
  unfold weightAt
  rw [prod_div_distrib, prod_mul_distrib, prod_pow, prod_pow]
  have he : (∏ x ∈ S \ J, ((2*q-2+1-x : ℕ) : ℚ)) *
      ((∏ x ∈ S, ((x : ℚ)+1)) / (∏ x ∈ S, ((2*q-2+1-x : ℕ) : ℚ)) *
        ∏ x ∈ J, ((2*q-2+1-x : ℕ) : ℚ)) = ∏ x ∈ S, ((x : ℚ)+1) := by
    rw [mul_left_comm, hd, div_mul_cancel₀ _ hden.ne']
  rw [mul_assoc, mul_assoc, he]
  have hpos : (∏ x ∈ S, ((x : ℚ)+1)) ≠ 0 := (prod_pos fun _ _ => by positivity).ne'
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp

theorem quadratic_cap_le {S J I : Finset ℕ} {q r k : ℕ} {μ ν : ℚ}
    (hm : 0 < μ) (hn : 0 < ν)
    (hs : S ⊆ I) (hj : J ⊆ S) (hc : J.card = k) (hi : S.card = q)
    (hb : ∀ x ∈ S, x ≤ 2 * q - 2) :
    let H := (∏ x ∈ S, (((r+q : ℕ) : ℚ) + x)) / up r q
    let L := (∏ x ∈ S, (x : ℚ)) / down q q
    L^3/H^2 ≤ quadraticCap q r k μ ν I *
      ((∏ x ∈ S, (((x : ℚ)+1) / ((2*q-2+1-x : ℕ) : ℚ))) *
        ∏ x ∈ J, ((2*q-2+1-x : ℕ) : ℚ)) := by
  have hrest : S \ J ⊆ I := sdiff_subset.trans hs
  have h₁ := capped_prod (hj.trans hs) (weightAt q r)
    (fun _ _ => by unfold weightAt; positivity) μ hm
  have h₂ := capped_prod hrest (weightRest q r)
    (fun _ _ => by unfold weightRest weightAt; positivity) ν hn
  rw [hc] at h₁
  rw [card_sdiff_of_subset hj, hi, hc] at h₂
  have h₃ := mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (prod_nonneg fun _ _ => by unfold weightRest weightAt; positivity)
      (by exact le_trans (prod_nonneg fun _ _ => by unfold weightAt; positivity) h₁))
    (by positivity : 0 ≤ (up r q : ℚ)^2 / (down q q : ℚ)^3)
  rw [← mul_assoc, ← mul_assoc] at h₃
  exact quadratic_of_prod hj h₃ hb

end LiebAll.Rank
