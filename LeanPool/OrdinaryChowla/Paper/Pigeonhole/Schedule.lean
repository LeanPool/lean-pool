/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Gram.Families
public import LeanPool.OrdinaryChowla.Paper.Pigeonhole.Weights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted removal with a freely chosen large ratio

Fix a lower bound D for the ratio. Both the strip location and the
ratio lie in a finite menu, independent of H. After choosing H we
take one tag with enough harmonic weight, then use the existing
four-way removal estimate at every sufficiently large center X.
-/

@[expose] public section
noncomputable section

/-! ## The common entropy and moment budget using the elementary dyadic estimate -/

section

open Filter Finset
open Real (log)

namespace Chowla.Paper.Pigeonhole
open Ladder Levels Gram
open Law (primes)

variable {W : Waves} {B : ℕ} {ξ ε : ℝ}

private lemma base_supply :
    ∀ᶠ H : ℕ in atTop, (primes H).Nonempty ∧ oldBound H ≤ 17 * log H := by
  filter_upwards [Sieve.eventually_prime_count, eventually_gt_atTop 0,
    log_atTop.eventually_ge_atTop 1]
    with H hc hh hl
  have hs : (primes H).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero, mul_zero] at hc
    exact (not_lt_of_ge hc) (by positivity)
  have hpos : 0 < (primes H).card := card_pos.mpr hs
  refine ⟨hs, ?_⟩
  have he : 2 * (H : ℝ) / (primes H).card ≤ 16 * log H := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  unfold oldBound
  linarith

/-- A single exponent A suffices for both nets and the moment allowance.
The mesh is fixed at a value dictated by the requested removal error. -/
theorem parameters (hnet : PolyNet W) (hB : 0 < B)
    (hξ : 0 < ξ) (he : 0 < ε) :
    ∃ (A : ℕ) (ρ : ℝ), 10 ^ 8 * ρ ≤ ε ^ 2 ∧
      ∀ᶠ H : ℕ in atTop, WeightedWindows W H H (B * H) (log H ^ A) ρ ∧
        (primes H).Nonempty ∧ 128 * oldBound H * log H ≤ log H ^ A * ξ ∧
        10 ^ 8 / (log H ^ A) ≤ ε ^ 2 := by
  let ρ := ε ^ 2 / 10 ^ 8
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨A, hA, hmesh⟩ := eventually_loose hnet hρ hB
  refine ⟨A, ρ, by unfold ρ; linarith, ?_⟩
  filter_upwards [hmesh, eventually_log_power A, base_supply,
    log_atTop.eventually_ge_atTop 1, log_atTop.eventually_ge_atTop (2176 / ξ),
    log_atTop.eventually_ge_atTop (10 ^ 8 / ε ^ 2)] with H hn hh ho hl hlarge he'
  have hpos : 0 < log (H : ℝ) := zero_lt_one.trans_le hl
  have hR : 1 ≤ log (H : ℝ) ^ A := one_le_pow₀ hl
  refine ⟨⟨hR, hh, le_rfl, Nat.le_mul_of_pos_left H hB, hn.1, hn.2⟩, ho.1, ?_, ?_⟩
  · have h₁ : (2176 : ℝ) ≤ log H * ξ := (div_le_iff₀ hξ).mp hlarge
    have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (log H))
    have h₃ := mul_le_mul_of_nonneg_right ho.2 hpos.le
    have h₄ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl hA) hξ.le
    linarith only [h₂, h₃, h₄]
  · have h₁ := he'.trans (le_self_pow₀ hl (show A ≠ 0 by omega))
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < ε ^ 2)).mp h₁

end Chowla.Paper.Pigeonhole

end

/-! ## Matched strips after deleting divisors of the upper block length -/

section

open Filter Finset
open Real (log)

namespace Chowla.Paper.Pigeonhole
open Gram Ladder Levels Levels.Band
open Law (primes mem_primes)

/-- Upper prime band of the pair with the common exceptional factors removed. -/
def upper (u B H : ℕ) (ξ : ℝ) (k : ℕ) := band (2 ^ k * u * B) ((2 ^ k * u * B) * H) ξ

/-- Lower prime band of the pair with the common exceptional factors removed. -/
def lower (u B H : ℕ) (ξ : ℝ) (k : ℕ) := band (2 ^ k * u) ((2 ^ k * u * B) * H) ξ

/-- All numerical conditions required of one matched pair. -/
structure Ready (u B H : ℕ) (ξ R : ℝ) (L k : ℕ) : Prop where
  kpos : 0 < k
  base : 2 ≤ 2 ^ k * u
  large : log H ^ L ≤ (↑(2 ^ k * u : ℕ) : ℝ)
  small : (↑(2 * (2 ^ k * u * B)) : ℝ) ≤ (H : ℝ) ^ (1 / 100 : ℝ)
  below : 2 * (2 ^ k * u * B) ≤ H
  above : 3 * R ^ 9 ≤ (↑(2 ^ k * u : ℕ) : ℝ)
  slope : log (↑(2 ^ k * u * B) : ℝ) ≤ 2 * k
  dense : Dense (upper u B H ξ k) (2 ^ k * u * B) ξ
  dense' : Dense (lower u B H ξ k) (2 ^ k * u) ξ
  count : (↑(2 ^ k * u * B) : ℝ) ≤ 8 * log (↑(2 ^ k * u * B) : ℝ) * (primes (2 ^ k * u * B)).card

variable {u B H k : ℕ} {ξ : ℝ}

private lemma slot_log (hB : 0 < B) (hk : B ≤ k) :
    log (↑(2 ^ k * B) : ℝ) ≤ 2 * k := by
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  have ht : log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)]
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) k),
    Real.log_le_self (Nat.cast_nonneg (α:=ℝ) B), Nat.cast_le (α:=ℝ) |>.mpr hk]

private lemma slot_cost (hB : 0 < B) (hH : 0 < H) (hu : 2 ^ k * B ≤ H)
    (hξ : 0 < ξ) (hlog : 128 / ξ ≤ log H)
    (hl : log H ^ 2 ≤ (↑(2 ^ k : ℕ) : ℝ)) :
    64 * log (↑((2 ^ k * B) * H) : ℝ) ≤ (↑(2 ^ k : ℕ) : ℝ) * ξ := by
  have h₁ := Real.log_le_log (by positivity : 0 < (↑(2 ^ k * B) : ℝ)) (Nat.cast_le.mpr hu)
  rw [Nat.cast_mul _ H, Real.log_mul (by positivity) (by positivity)]
  have h₂ := (div_le_iff₀ hξ).mp hlog
  have h₃ := mul_le_mul_of_nonneg_right h₂ (Real.log_nonneg (by exact_mod_cast hH : (1 : ℝ) ≤ H))
  linarith only [h₁, h₃, mul_le_mul_of_nonneg_right hl hξ.le]

lemma eventual_ready (hu : 0 < u) (hB : 0 < B) (hξ : 0 < ξ)
    (J L A : ℕ) : ∀ᶠ H : ℕ in atTop, ∀ k ∈ matchedSlots H J ξ (u, B),
      Ready u B H ξ (log H ^ A) L k := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp Sieve.eventually_prime_count
  have hub' := Nat.mul_pos hu hB
  filter_upwards [firstSlot_atTop.eventually_ge_atTop (u * B), slot_power_lower L,
    slot_power_lower 1, slot_power_lower 2, slot_power_lower (A * 9 + 1), slot_power_upper hub' J,
    log_atTop.eventually_ge_atTop 3, log_atTop.eventually_ge_atTop (128 / ξ),
    log_atTop.eventually_ge_atTop N, eventually_gt_atTop 0] with
    H hJ hL h₁ h₂ hA hub hlog ht hn hH
  classical
  intro k hk'
  obtain ⟨hk, hk₁, hk₂⟩ := mem_filter.mp hk'
  change Good ξ (2 ^ k * u) at hk₁
  change Good ξ (2 ^ k * u * B) at hk₂
  have he := (mem_Ico.mp hk).1
  have hBk : u * B ≤ k := hJ.trans he
  have hkp : 0 < k := hub'.trans_le hBk
  have hp : 2 ≤ 2 ^ k := le_self_pow₀ (by decide) hkp.ne'
  have hx : N ≤ 2 ^ k := by
    have hh := hn.trans (by simpa only [pow_one] using h₁ k he : log H ≤ (↑(2 ^ k : ℕ) : ℝ))
    exact_mod_cast hh
  have hx' : 2 ^ k ≤ 2 ^ k * u := Nat.le_mul_of_pos_right _ hu
  have hx'' : 2 ^ k * u ≤ 2 ^ k * u * B := Nat.le_mul_of_pos_right _ hB
  have hm : (↑(2 ^ k : ℕ) : ℝ) ≤ (↑(2 ^ k * u) : ℝ) := Nat.cast_le.mpr hx'
  have hsmall := hub k hk
  rw [← Nat.mul_assoc (2 ^ k)] at hsmall
  have hbelow : 2 * (2 ^ k * u * B) ≤ H := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hH : (1 : ℝ) ≤ H)
      (by norm_num : (1 / 100 : ℝ) ≤ 1)
    rw [Real.rpow_one] at hh
    exact_mod_cast hsmall.trans hh
  have hl := slot_log hub' hBk
  have hi : 2 ^ k * (u * B) ≤ H := by rw [← Nat.mul_assoc]; omega
  have hv := slot_cost hub' hH hi hξ ht (h₂ k he)
  rw [← Nat.mul_assoc (2 ^ k)] at hv hl
  have hcost := hv.trans (mul_le_mul_of_nonneg_right hm hξ.le)
  have hcost' := hcost.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx'') hξ.le)
  have hbase := hp.trans hx'
  refine ⟨hkp, hbase, (hL k he).trans hm, hsmall, hbelow, ?_, hl,
    ⟨hbase.trans hx'', hξ, band_subset .., band_count (by positivity) (by positivity) hk₂ hcost'⟩,
    ⟨hbase, hξ, band_subset .., band_count (by positivity) (by positivity) hk₁ hcost⟩,
    hN _ ((hx.trans hx').trans hx'')⟩
  apply le_trans _ ((hA k he).trans hm)
  rw [pow_succ' (log (H : ℝ)) (A * 9), pow_mul]
  have hpos : 0 < log (H : ℝ) := by linarith
  exact mul_le_mul_of_nonneg_right hlog (by positivity)

end Chowla.Paper.Pigeonhole

end

/-! ## Two sparse families at one matched tag -/

section

open Filter Finset
open Real (log)

namespace Chowla.Paper.Pigeonhole
open Gram Ladder Levels Levels.Band
open Law (primes mem_primes)

variable {u B H k L : ℕ} {ξ R : ℝ} {s : Finset ℕ}

lemma Ready.separate (hB : 2 ≤ B) : Disjoint (upper u B H ξ k) (lower u B H ξ k) :=
  (dyadic_disjoint (band_subset ..) (band_subset ..)
    (show 2 * (2 ^ k * u) ≤ (2 ^ k * u) * B by
      rw [mul_comm 2 (2 ^ k * u)]
      exact Nat.mul_le_mul_left _ hB)).symm

lemma matched_bands (hB : 0 < B) (h : ∀ i ∈ s, Ready u B H ξ R L i) :
    Bands s (upper u B H ξ) (slotWeight ξ) ∧ Bands s (lower u B H ξ) (slotWeight ξ) := by
  constructor
  · exact ⟨fun i hi => (h i hi).dense.prime, fun i hi => (h i hi).dense.nonempty,
      fun i hi => (h i hi).dense.small,
      family_disjoint _ (u * B) (fun i hi => by rw [← mul_assoc]; exact (h i hi).dense.subset),
      fun i hi => (h i hi).dense.lower_weight (h i hi).kpos (h i hi).slope⟩
  · refine ⟨fun i hi => (h i hi).dense'.prime, fun i hi => (h i hi).dense'.nonempty,
      fun i hi => (h i hi).dense'.small,
      family_disjoint _ u (fun i hi => (h i hi).dense'.subset), ?_⟩
    intro i hi
    refine (h i hi).dense'.lower_weight (h i hi).kpos (le_trans ?_ (h i hi).slope)
    exact Real.log_le_log (Nat.cast_pos.mpr (h i hi).dense'.x_pos) (Nat.cast_le.mpr
      (Nat.le_mul_of_pos_right _ hB))

lemma matched_auxiliary (hB : 0 < B) (h : ∀ i ∈ s, Ready u B H ξ R L i)
    (hr : 128 * oldBound H * log H ≤ R * ξ) :
    Auxiliary s (upper u B H ξ) H R ∧ Auxiliary s (lower u B H ξ) H R := by
  have h₁ (i : ℕ) : 2 ^ i * u ≤ 2 ^ i * u * B := Nat.le_mul_of_pos_right _ hB
  have h₂ (i : ℕ) (hi : i ∈ s) : 2 ^ i * u * B ≤ H :=
    (Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans (h i hi).below
  constructor
  · refine ⟨fun i hi => (h i hi).dense.reciprocal (h₂ i hi) hr, ?_, ?_⟩
    · intro i hi p hp
      have hlow := (mem_primes.mp ((h i hi).dense.subset hp)).1.1
      exact (h i hi).above.trans (Nat.cast_le.mpr ((h₁ i).trans hlow))
    · intro i hi p hp
      exact (mem_primes.mp ((h i hi).dense.subset hp)).1.2.trans_le (h i hi).below
  · refine ⟨fun i hi => (h i hi).dense'.reciprocal ((h₁ i).trans (h₂ i hi)) hr, ?_, ?_⟩
    · intro i hi p hp
      have hlow := (mem_primes.mp ((h i hi).dense'.subset hp)).1.1
      exact (h i hi).above.trans (Nat.cast_le.mpr hlow)
    · intro i hi p hp
      exact (mem_primes.mp ((h i hi).dense'.subset hp)).1.2.trans_le
        ((Nat.mul_le_mul_left 2 (h₁ i)).trans (h i hi).below)

end Chowla.Paper.Pigeonhole

end

open Filter Finset
open Real (log)

namespace Chowla.Paper.Pigeonhole
open Gram Ladder Levels Levels.Band Levels.Harmonic

variable {W : Waves} {u B H L k : ℕ} {δ R X : ℝ}

private lemma choice_at_slot (hB : 2 ≤ B) (hH : 0 < H)
    (hs : Ready u B H (width δ) R L k)
    (ha : Removes W (Wave.weighted H) (upper u B H (width δ) k) X H (goal δ))
    (hb : Removes W (Wave.weighted H) (lower u B H (width δ) k) X H (goal δ))
    (hc : Removes W (Wave.weighted H) (upper u B H (width δ) k) ((B : ℝ) * X) (B * H) (goal δ))
    (hd : Removes W (Wave.weighted H) (lower u B H (width δ) k) ((B : ℝ) * X) (B * H) (goal δ)) :
    Choice W B H X δ L (512 / width δ) (2 ^ k * u)
      (upper u B H (width δ) k) (lower u B H (width δ) k) := by
  have hu := hs.base
  have hM : 0 < 2 ^ k * u * B * H := by positivity
  exact ⟨hs.base, hs.large, hs.small, hs.dense.prime, hs.dense'.prime, hs.dense.nonempty,
    hs.dense'.nonempty, Ready.separate hB, band_range _ _ _, band_range _ _ _,
    band_coprime hM _ _, band_coprime hM _ _, hs.dense.density', hs.dense.cap, hs.count,
    ha, hb, hc, hd⟩

private theorem choice_for_tag (hnet : PolyNet W) (hu : 0 < u) (hB : 2 ≤ B)
    (hd : Small δ) (L J : ℕ) :
    ∀ᶠ H : ℕ in atTop,
      10 ^ 6 < (∑ i ∈ matchedSlots H J (width δ) (u, B), slotWeight (width δ) i) * (goal δ) ^ 2 →
      ∀ᶠ X : ℝ in atTop, ∃ (C : ℕ) (P Q : Finset ℕ),
        Choice W B H X δ L (512 / width δ) C P Q := by
  have hB' : 0 < B := by omega
  have hξ : 0 < width δ := pow_pos hd.pos _
  have he := goal_pos δ
  obtain ⟨A, ρ, hρ, hpar⟩ := parameters hnet hB' hξ he
  filter_upwards [hpar, eventual_ready hu hB' hξ J L A, eventually_gt_atTop 0] with H hp hs hH
  intro hsum
  obtain ⟨hwin, hpr, hr, hR⟩ := hp
  obtain ⟨hp, hq⟩ := matched_bands hB' hs
  obtain ⟨hl, hl'⟩ := matched_auxiliary hB' hs hr
  have hw (i : ℕ) (_ : i ∈ matchedSlots H J (width δ) (u, B)) : 0 ≤ slotWeight (width δ) i :=
    div_nonneg hξ.le (by positivity)
  have hS : 0 < ∑ i ∈ matchedSlots H J (width δ) (u, B), slotWeight (width δ) i :=
    pos_of_mul_pos_left ((show (0 : ℝ)<10 ^ 6 by norm_num).trans hsum) (sq_nonneg _)
  have hb := weighted_budget hS hsum hR hρ
  filter_upwards [weightedFour hw he.le hp hq hwin hpr hl hl' hb,
    eventually_gt_atTop 0] with X hsel hX
  have hx : X ≤ (B : ℝ) * X := le_mul_of_one_le_left hX.le (by exact_mod_cast hB')
  obtain ⟨k, hk, ha, hb, hc, hd⟩ := hsel _ hx
  exact ⟨_, _, _, choice_at_slot hB hH (hs k hk) ha hb hc hd⟩

/-- An arbitrarily large integer ratio, with the elementary dyadic prime count. -/
theorem schedule (hnet : PolyNet W) {D : ℕ} (hD : 2 ≤ D)
    (hd : Small δ) (L : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∃ B : ℕ, D ≤ B ∧ ∀ᶠ X : ℝ in atTop, ∃ (C : ℕ) (P Q : Finset ℕ),
      Choice W B H X δ L (512 / width δ) C P Q := by
  have hξ : 0 < width δ := pow_pos hd.pos _
  have hu : width δ ≤ 1 / 2 := hd.width_sq.trans (hd.square_small.trans (by norm_num))
  obtain ⟨F, hF, hk⟩ := tags hξ hu hD
  obtain ⟨J, hJ⟩ := heavy_tag hξ (goal_pos δ) hk
  have ha : ∀ᶠ H : ℕ in atTop, ∀ t ∈ F,
      10 ^ 6 < (∑ i ∈ matchedSlots H J (width δ) t, slotWeight (width δ) i) * (goal δ) ^ 2 →
      ∀ᶠ X : ℝ in atTop, ∃ (C : ℕ) (P Q : Finset ℕ),
        Choice W t.2 H X δ L (512 / width δ) C P Q := by
    refine (eventually_all_finset F).mpr fun t ht => ?_
    exact choice_for_tag hnet (hF t ht).1 (hD.trans (hF t ht).2) hd L J
  filter_upwards [ha, hJ] with H hp hs
  obtain ⟨t, ht, hsum⟩ := hs
  exact ⟨t.2, (hF t ht).2, hp t ht hsum⟩

end Chowla.Paper.Pigeonhole
