/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ladder.Removal
public import LeanPool.OrdinaryChowla.Ladder.Supply
public import LeanPool.OrdinaryChowla.Raising.Uniform

/-! # The ascent at the terminal prime ranges

For each even lower endpoint in the fixed first range, the chosen primes
fill the strip of width δ^10/32. We apply the same count and ascent as
at the earlier dyadic endpoints. The actual radius increment is charged
at the full width δ^10.
-/

@[expose] public section
noncomputable section

/-! ## Supplying the raising input at the earlier lengths

The polynomial dictionaries suffice for both the four removal estimates
and the ascent. The sole prime-count input is the same theta estimate
used by the selection argument.
-/

section

open Filter
open Real (exp log)

namespace Chowla.Raise

open Levels
open Ladder (Small width z goal threshold triple)

variable {W : Waves} {c Z ξ η δ : ℝ} {B H k : ℕ} {P : Finset ℕ}

theorem WaveNets.nets (hn : WaveNets W) : Ladder.Nets W := by
  obtain ⟨C, hC, hcov⟩ := hn.cover
  refine ⟨1 + 4 * C, by positivity, ?_⟩
  filter_upwards [hcov, eventually_ge_atTop 4] with m h hm
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0 : ℝ) < m := by linarith
  have hl := Real.log_le_log (by norm_num) hm'
  rw [one_div]
  refine Gram.loose_of_atom hn.relative h (by positivity) ?_
  rw [Real.log_mul (by norm_num) hp.ne']
  linarith [mul_le_mul_of_nonneg_left hl hC]

/-- Conditions shared by the two choices of narrow prime bands. -/
structure Ready (H : ℕ) (δ : ℝ) : Prop where
  pos : 0 < H
  small : Small δ
  large : 100 ≤ scale H
  height : 100 ≤ z δ
  cost : exp (z δ) ≤ scale H

theorem ready_eventually (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ H : ℕ in atTop, Ready H (threshold c H) := by
  filter_upwards [Ladder.usable_eventually hc hc', Ladder.room_eventually,
    scale_tendsto.eventually_ge_atTop 100,
    Ladder.log_smaller 1 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 100)]
    with H hu hr hs hl
  refine ⟨hu.pos, hu.ready.small, hs, ?_, ?_⟩
  · unfold z
    linarith [hu.ready.small.inv_sq_large (m := 100) (by decide)]
  · rw [Ladder.threshold_z c (by linarith [hr.third])]
    have hh : (triple H) ^ c ≤ triple H := by
      simpa using Real.rpow_le_rpow_of_exponent_le hr.third hc'.le
    have he : exp (triple H) = Ladder.R H := Real.exp_log (zero_lt_one.trans_le hr.loglog)
    exact (Real.exp_le_exp.mpr hh).trans (he.trans_le (hr.loglog_le.trans (by
      simpa [scale] using hl)))

namespace Ready

variable (h : Ready H δ)
include h

lemma log_lower (hl : (H : ℝ) ^ (1 / 20 : ℝ) ≤ log B) : scale H ≤ log B :=
  (le_self_pow₀ (show 1 ≤ scale H by linarith [h.large]) (by decide : 5 ≠ 0)).trans
    ((scale_fifth H).trans_le hl)

lemma width_lower (hl : (H : ℝ) ^ (1 / 20 : ℝ) ≤ log B) :
    100 / (log B) ^ 2 ≤ exp (-z δ) := by
  have hg := h.log_lower hl
  have hp : 0 < log B := by linarith [h.large]
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (by positivity) (Real.exp_pos _),
    one_mul, sq]
  exact mul_le_mul (h.large.trans hg) (h.cost.trans hg) (Real.exp_pos _).le hp.le

/-- The prime set may occupy any smaller subinterval at the lower
endpoint, as long as the log-width is at least exp(-z). -/
theorem of_band (hZ : 0 < Z) (hB : 0 < B) (he : Even B)
    (hl : (H : ℝ) ^ (1 / 20 : ℝ) ≤ log B) (hu : log B ≤ (H : ℝ) ^ (1 / 10 : ℝ))
    (hfit : (B : ℝ) ≤ Real.sqrt (log Z))
    (hη : exp (-z δ) ≤ η) (hξ : η ≤ ξ) (hξ' : ξ ≤ 1)
    (ht : Ladder.CountAt B)
    (hprime : ∀ p ∈ P, Nat.Prime p)
    (hr : ∀ p ∈ P, (B : ℝ) ≤ p ∧ (p : ℝ) ≤ B * (2 : ℝ) ^ ξ)
    (hf : ∀ p : ℕ, Nat.Prime p → (B : ℝ) < p → (p : ℝ) < B * (2 : ℝ) ^ η → p ∈ P) :
    Large H B P Z ξ (z δ) := by
  have hb : (0 : ℝ) < B := by exact_mod_cast hB
  refine ⟨h.pos, hB, h.large, h.height, h.cost, hl, hu, hη.trans hξ, hξ', hZ, hfit, hprime,
    ?_, fun p hp => (hr p hp).2, ?_⟩
  · intro p hp
    have hle : B ≤ p := by exact_mod_cast (hr p hp).1
    refine hle.lt_of_ne ?_
    intro hbp
    have hd : 2 ∣ p := hbp ▸ even_iff_two_dvd.mp he
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hprime p hp)).mp hd
    have hbig : (2 : ℝ) < B := by
      linarith [h.log_lower hl, h.large, Real.log_le_sub_one_of_pos hb]
    have hbig' : 2 < B := by exact_mod_cast hbig
    omega
  · have hc := ht η P ((h.width_lower hl).trans hη) (hξ.trans hξ') hf
    calc
      _ = exp (z δ) * (B * exp (-z δ)) := by
        rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ exp (z δ) * (B * η) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη hb.le) (Real.exp_pos _).le
      _ ≤ exp (z δ) * (32 * (P.card : ℝ) * log B) :=
        mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
      _ = _ := by ring

theorem dyadic (hZ : 0 < Z) (hn : Ladder.Narrow P k (width δ))
    (hf : Ladder.Full P k (width δ)) (hl : (H : ℝ) ^ (1 / 20 : ℝ) ≤ log ((2 : ℝ) ^ k))
    (hu : log ((2 : ℝ) ^ k) ≤ (H : ℝ) ^ (1 / 10 : ℝ))
    (hfit : (2 : ℝ) ^ k ≤ Real.sqrt (log Z)) (ht : Ladder.CountAt ((2 : ℝ) ^ k)) :
    Large H (2 ^ k) P Z (width δ) (z δ) := by
  have hk : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, Real.log_one] at hl
    have hp := h.pos
    exact (by positivity : 0 < (H : ℝ) ^ (1 / 20 : ℝ)).not_ge hl
  have hw : exp (-z δ) ≤ goal δ := Real.exp_le_exp.mpr (by linarith [h.height])
  refine h.of_band hZ (by positivity) (Even.pow_of_ne_zero (by decide : Even (2 : ℕ)) hk)
    (by push_cast; exact hl) (by push_cast; exact hu) (by push_cast; exact hfit)
    (hw.trans h.small.goal_le_width) le_rfl h.small.width_one (by push_cast; exact ht)
    hn.prime ?_ ?_
  · intro p hp
    push_cast
    exact ⟨(hn.range p hp).1, (hn.range p hp).2.le⟩
  · push_cast
    exact fun p hp hlo hhi => hf p hp hlo.le hhi

end Ready

/-- Supply the input to the early length iteration in §A.6. -/
theorem WaveNets.earlyRaising (hn : WaveNets W) (ha : LargeApprox W c)
    (hθ : Ladder.Theta) (hc : 0 < c) (hc' : c < 1) : Ladder.EarlyRaising W c := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp hθ.count
  filter_upwards [hn.raised ha 0, ready_eventually hc hc',
    scale_tendsto.eventually_ge_atTop M] with H h hr hH
  intro Z hz _ _ _ k P _ hP hf hl hu hfit _ _
  have hB : M ≤ (2 : ℝ) ^ k := by
    have hl' : (H : ℝ) ^ (1 / 20 : ℝ) ≤ log ((↑(2 ^ k : ℕ)) : ℝ) := by push_cast; exact hl
    have hm := hH.trans (hr.log_lower hl')
    push_cast at hm
    exact hm.trans (Real.log_le_self (by positivity))
  have hg := hr.dyadic (zero_lt_one.trans hz) hP hf hl hu hfit (hM _ hB)
  intros r K a
  have hrise := @h (2 ^ k) P Z _ hg 0 le_rfl r K a
  simpa only [pow_zero, mul_one, one_mul, zero_add, pow_one, Nat.cast_pow, Nat.cast_ofNat,
    mul_comm Z, mul_comm H] using hrise

end Chowla.Raise

end

open Filter
open Real (exp log)

namespace Chowla.Raise

open Levels
open Ladder (threshold z height R make narrow FixedBands)

variable {W : Waves} {a A D b c X Z δ : ℝ} {H i : ℕ}

/-- The loss of a factor 32 in the width is absorbed by the cost. -/
theorem Ready.final_width (h : Ready H δ) : exp (-z δ) ≤ δ ^ 10 / 32 := by
  have hp := h.small.pos
  have hw : 32 ≤ (1 / δ) ^ 90 :=
    (show 32 ≤ 1 / δ by linarith [h.small.inv_large]).trans
      (le_self_pow₀ h.small.inv_one (by decide : 90 ≠ 0))
  have hl : 32 * (1 / δ) ^ 10 ≤ exp (z δ) := by
    calc
      _ ≤ (1 / δ) ^ 90 * (1 / δ) ^ 10 := mul_le_mul_of_nonneg_right hw (by positivity)
      _ = z δ := by rw [← pow_add]; rfl
      _ ≤ _ := by linarith [Real.add_one_le_exp (z δ)]
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hl
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num), one_mul, mul_comm]
  exact hl

/-- Compare log-endpoints of the final bands with the base length. -/
theorem final_range (ha : 0 < a) (hr : 2 ≤ R X) (hra : 2 / a ^ 20 ≤ R X)
    (hh : H ≤ height X) (hh' : height X < 2 * H) :
    (H : ℝ) ^ (1 / 20 : ℝ) ≤ a * R X ∧ R X / 3 ≤ (H : ℝ) ^ (1 / 10 : ℝ) := by
  have hp : 1 ≤ R X := by linarith
  have hrp : 0 < R X := by linarith
  have hr₁ : 2 ≤ a ^ 20 * (R X) ^ 8 := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (hra.trans (le_self_pow₀ hp (by decide : 8 ≠ 0)))
  have hH : (H : ℝ) ≤ (a * R X) ^ 20 := by
    calc
      _ ≤ 2 * (R X) ^ 12 := (Nat.cast_le.mpr hh).trans (Ladder.height_upper hp)
      _ ≤ a ^ 20 * (R X) ^ 8 * (R X) ^ 12 := mul_le_mul_of_nonneg_right hr₁ (by positivity)
      _ = _ := by ring
  have hh₂ : (height X : ℝ) < 2 * H := by exact_mod_cast hh'
  have ht : (R X) ^ 10 ≤ (H : ℝ) := by
    have h₁ : 2 ≤ (R X) ^ 2 := hr.trans (le_self_pow₀ hp (by decide))
    have h₂ : 2 * (R X) ^ 10 ≤ (height X : ℝ) := by
      calc
        _ ≤ (R X) ^ 2 * (R X) ^ 10 := mul_le_mul_of_nonneg_right h₁ (by positivity)
        _ = (R X) ^ 12 := by ring
        _ ≤ _ := Nat.le_ceil _
    linarith
  constructor
  · refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hH (by norm_num : (0 : ℝ) ≤ 1 / 20)).trans ?_
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  · have hl := Real.rpow_le_rpow (by positivity) ht (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [← Real.rpow_natCast_mul hrp.le] at hl
    norm_num at hl
    linarith

/-- The entire final range also lies below sqrt(log Z). -/
theorem final_fit (hx : 1 < X) (hz : 2 * X ≤ Z) (hi : 0 < i)
    (hr : 0 < R X) (hle : log i ≤ R X / 3) : (i : ℝ) ≤ Real.sqrt (log Z) := by
  have hXZ : X ≤ Z := by linarith
  have hlog := Real.log_pos (hx.trans_le hXZ)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_sqrt hlog.le]
  have hR : R X ≤ log (log Z) :=
    Real.log_le_log (Real.log_pos hx) (Real.log_le_log (zero_lt_one.trans hx) hXZ)
  linarith

theorem Ready.final_band (h : Ready H δ)
    (hx : 1 < X) (hz : 2 * X ≤ Z) (hl : (H : ℝ) ^ (1 / 20 : ℝ) ≤ a * R X)
    (hu : R X / 3 ≤ (H : ℝ) ^ (1 / 10 : ℝ))
    (d : FixedBands X b a A D (δ ^ 10)) (hi : i ∈ (make a A D (R X) (δ ^ 10)).s) :
    Large H i (narrow (δ ^ 10) i) Z (δ ^ 10) (z δ) := by
  obtain ⟨hl', hu'⟩ := d.edge_bounds hi
  obtain ⟨he, hg⟩ := d.edge_even hi
  have hip : 0 < i := by omega
  have hcount : Ladder.CountAt (i : ℝ) := by
    obtain ⟨k, hk, hk'⟩ := Finset.mem_biUnion.mp hi
    exact d.first.count k hk i ((d.first.grid k hk).inside hk').1
  have hsub : δ ^ 10 / 32 ≤ δ ^ 10 := by linarith [show 0 ≤ δ ^ 10 by positivity]
  have hfit := final_fit hx hz hip d.pos hu'
  refine h.of_band (by linarith) hip he (hl.trans hl') (hu'.trans hu)
    hfit h.final_width hsub d.small hcount (Ladder.strip_prime _ _) ?_ ?_
  · intro p hp
    obtain ⟨_, h₁, h₂⟩ := (Ladder.mem_strip (hsub.trans d.small)).mp hp
    exact ⟨h₁, h₂.le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hsub) (Nat.cast_nonneg _))⟩
  · intro p hp h₁ h₂
    exact (Ladder.mem_strip (hsub.trans d.small)).mpr ⟨hp, h₁.le, h₂⟩

/-- The raising component of the two last estimates for the fixed bands. -/
theorem WaveNets.lateRaising (hn : WaveNets W) (ha : LargeApprox W c)
    (hc : 0 < c) (hc' : c < 1) (ha₀ : 0 < a) (J : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℕ, H ≤ height X → height X < 2 * H →
    ∀ Z : ℝ, 2 * X ≤ Z → FixedBands X b a A D ((threshold c H) ^ 10) →
    ∀ i ∈ (make a A D (R X) ((threshold c H) ^ 10)).s,
      ∀ j : ℕ, j + 1 < J →
      Ladder.Raised W (narrow ((threshold c H) ^ 10) i) (Z * (i : ℝ) ^ j) (Z * (i : ℝ) ^ (j + 1))
        (H * i ^ j) (H * i ^ (j + 1)) ((threshold c H) ^ 10) (z (threshold c H)) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((hn.raised ha J).and (ready_eventually hc hc'))
  filter_upwards [Ladder.height_tendsto.eventually_ge_atTop (2 * M),
    Ladder.R_tendsto.eventually_ge_atTop (2 / a ^ 20), eventually_gt_atTop 1] with X hX hr hx
  intro H hh hh' Z hz d i hi j hj
  obtain ⟨hrise, h⟩ := hM H (by omega)
  obtain ⟨hl, hu⟩ := final_range ha₀ (by linarith [d.positive]) hr hh hh'
  have hg := h.final_band hx hz hl hu d hi
  intros r K u
  exact @hrise i _ Z _ hg j (by omega) r K u

end Chowla.Raise
