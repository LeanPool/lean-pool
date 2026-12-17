/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Gram.Grid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous admissibility of the two prime families -/

@[expose] public section
noncomputable section

/-! ## The common entropy and moment scale at two fixed-ratio lengths -/

section

open Filter Finset
open Real (log)

namespace Chowla.Gram
open Ladder Levels
open Law (primes)

variable {W : Waves} {B H h A : ℕ} {ξ ε ρ : ℝ}

lemma old_supply (hθ : Theta) :
    ∀ᶠ H : ℕ in atTop, (primes H).Nonempty ∧ oldBound H ≤ 17 * log H := by
  filter_upwards [dyadic_lower hθ, eventually_gt_atTop 0, log_atTop.eventually_ge_atTop 1]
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

lemma eventually_log_power (A : ℕ) :
    ∀ᶠ H : ℕ in atTop, 3 * (log H ^ A) ^ 9 ≤ H := by
  have hs := (Real.isLittleO_pow_log_id_atTop (n := A * 9)).def
    (show (0 : ℝ) < 1 / 3 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hs, log_atTop.eventually_ge_atTop 0]
    with H ht hl
  change ‖log (H : ℝ) ^ (A * 9)‖ ≤ 1 / 3 * ‖(H : ℝ)‖ at ht
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_mul] at ht
  linarith only [ht]

private lemma compare_mesh (hH : 1 ≤ log (H : ℝ)) (h₂ : 0 < h)
    (hu : h ≤ H ^ 2) (hl : log 4 + 2 * (2 : ℝ) ^ A ≤ log H) :
    log 4 + 2 * log h ^ A ≤ log H ^ (A + 3) := by
  have hb : log (h : ℝ) ≤ 2 * log H := by
    have ht := Real.log_le_log (by positivity : 0 < (h : ℝ))
      (by exact_mod_cast hu : (h : ℝ) ≤ (H : ℝ) ^ 2)
    simpa using ht
  have hn : 0 ≤ log (h : ℝ) := Real.log_nonneg (by exact_mod_cast h₂)
  have he := pow_le_pow_left₀ hn hb A
  rw [mul_pow] at he
  have hlog : 0 ≤ log 4 := Real.log_nonneg (by norm_num)
  calc
    _ ≤ (log 4 + 2 * (2 : ℝ) ^ A) * log H ^ A := by
      linarith only [he, le_mul_of_one_le_right hlog (one_le_pow₀ hH (n := A))]
    _ ≤ log H * log H ^ A := mul_le_mul_of_nonneg_right hl (by positivity)
    _ ≤ _ := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hH (by omega)

lemma eventually_loose (hnet : PolyNet W) (hρ : 0 < ρ) (hB : 0 < B) :
    ∃ A : ℕ, 3 ≤ A ∧ ∀ᶠ H : ℕ in atTop,
      LooseNet W (3 * H) (log H ^ A) ρ ∧ LooseNet W (3 * (B * H)) (log H ^ A) ρ := by
  obtain ⟨M, hM⟩ := hnet.cover ρ hρ
  obtain ⟨N, hN⟩ := eventually_atTop.mp hM
  refine ⟨M + 3, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0, eventually_ge_atTop (3 * B),
    log_atTop.eventually_ge_atTop 1, log_atTop.eventually_ge_atTop (log 4 + 2 * (2 : ℝ) ^ M)]
    with H hn hh hb hl hd
  have h (k : ℕ) (hk : H ≤ k) (hk' : k ≤ H ^ 2) :
      LooseNet W k (log H ^ (M + 3)) ρ :=
    loose_of_atom hnet.relative (hN _ (hn.trans hk)) hρ.le
      (compare_mesh hl (hh.trans_le hk) hk' hd)
  have h₁ : 3 * H ≤ 3 * (B * H) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hB)
  have h₂ : 3 * (B * H) ≤ H ^ 2 := by rw [← mul_assoc, sq]; exact Nat.mul_le_mul_right H hb
  exact ⟨h _ (by omega) (h₁.trans h₂), h _ (by omega) h₂⟩

/-- A single exponent A suffices for both nets and the moment allowance.
The mesh is fixed at a value dictated by the requested removal error. -/
theorem eventually_parameters (hθ : Theta) (hnet : PolyNet W) (hB : 0 < B)
    (hξ : 0 < ξ) (he : 0 < ε) :
    ∃ (A : ℕ) (ρ : ℝ), 10 ^ 8 * ρ ≤ ε ^ 2 ∧
      ∀ᶠ H : ℕ in atTop, WeightedWindows W H H (B * H) (log H ^ A) ρ ∧
        (primes H).Nonempty ∧ 128 * oldBound H * log H ≤ log H ^ A * ξ ∧
        10 ^ 8 / (log H ^ A) ≤ ε ^ 2 := by
  let ρ := ε ^ 2 / 10 ^ 8
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨A, hA, hmesh⟩ := eventually_loose hnet hρ hB
  refine ⟨A, ρ, by unfold ρ; linarith, ?_⟩
  filter_upwards [hmesh, eventually_log_power A, old_supply hθ,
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

end Chowla.Gram

end

/-! ## Uniformly valid paired bands throughout the finite schedule -/

section

open Filter Finset
open Real (log)

namespace Chowla.Gram
open Ladder Levels Levels.Band
open Law (primes mem_primes)

/-- Prime band at scale `2 ^ k * B` with the common exceptional factors removed. -/
def first (B H : ℕ) (ξ : ℝ) (k : ℕ) := band (2 ^ k * B) ((2 ^ k * B) * H) ξ

/-- Prime band at scale `2 ^ k` with the same exceptional factors removed. -/
def second (B H : ℕ) (ξ : ℝ) (k : ℕ) := band (2 ^ k) ((2 ^ k * B) * H) ξ

/-- All numerical conditions required of one matched pair. -/
structure Slot (B H : ℕ) (ξ R : ℝ) (L k : ℕ) : Prop where
  kpos : 0 < k
  base : 2 ≤ 2 ^ k
  large : log H ^ L ≤ (↑(2 ^ k : ℕ) : ℝ)
  small : (↑(2 * (2 ^ k * B)) : ℝ) ≤ (H : ℝ) ^ (1 / 100 : ℝ)
  below : 2 * (2 ^ k * B) ≤ H
  above : 3 * R ^ 9 ≤ (↑(2 ^ k : ℕ) : ℝ)
  slope : log (↑(2 ^ k * B) : ℝ) ≤ 2 * k
  dense : Dense (first B H ξ k) (2 ^ k * B) ξ
  dense' : Dense (second B H ξ k) (2 ^ k) ξ
  count : (↑(2 ^ k * B) : ℝ) ≤ 8 * log (↑(2 ^ k * B) : ℝ) * (primes (2 ^ k * B)).card

variable {B H k L J : ℕ} {ξ R : ℝ}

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

theorem eventually_slots (hθ : Theta) (hB : 0 < B) (hξ : 0 < ξ) (hξ' : ξ ≤ 1)
    (J L A : ℕ) : ∀ᶠ H : ℕ in atTop, ∀ k ∈ slots H J, Slot B H ξ (log H ^ A) L k := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_strip hθ hξ hξ').and (dyadic_lower hθ))
  filter_upwards [firstSlot_atTop.eventually_ge_atTop B, slot_power_lower L,
    slot_power_lower 1, slot_power_lower 2, slot_power_lower (A * 9 + 1), slot_power_upper hB J,
    log_atTop.eventually_ge_atTop 3, log_atTop.eventually_ge_atTop (128 / ξ),
    log_atTop.eventually_ge_atTop N, eventually_gt_atTop 0] with
    H hJ hL h₁ h₂ hA hub hlog ht hn hH
  intro k hk
  have he := (mem_Ico.mp hk).1
  have hBk : B ≤ k := hJ.trans he
  have hkp : 0 < k := hB.trans_le hBk
  have hp : 2 ≤ 2 ^ k := le_self_pow₀ (by decide) hkp.ne'
  have hx : N ≤ 2 ^ k := by
    have hh := hn.trans (by simpa only [pow_one] using h₁ k he : log H ≤ (↑(2 ^ k : ℕ) : ℝ))
    exact_mod_cast hh
  have hx' : 2 ^ k ≤ 2 ^ k * B := Nat.le_mul_of_pos_right _ hB
  have hu : 2 * (2 ^ k * B) ≤ H := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hH : (1 : ℝ) ≤ H)
      (by norm_num : (1 / 100 : ℝ) ≤ 1)
    rw [Real.rpow_one] at hh
    exact_mod_cast (hub k hk).trans hh
  have hv := slot_cost hB hH (by omega : 2 ^ k * B ≤ H) hξ ht (h₂ k he)
  have hv' := hv.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx') hξ.le)
  obtain ⟨hc, hd⟩ := hN _ (hx.trans hx')
  obtain ⟨hc', _⟩ := hN _ hx
  refine ⟨hkp, hp, hL k he, hub k hk, hu, ?_, slot_log hB hBk,
    ⟨hp.trans hx', hξ, band_subset .., band_count (by positivity) (by positivity) hc hv'⟩,
    ⟨hp, hξ, band_subset .., band_count (by positivity) (by positivity) hc' hv⟩, hd⟩
  apply le_trans _ (hA k he)
  rw [pow_succ' (log (H : ℝ)) (A * 9), pow_mul]
  have hpos : 0 < log (H : ℝ) := by linarith
  exact mul_le_mul_of_nonneg_right hlog (by positivity)

end Chowla.Gram

end

open Filter Finset
open Real (log)

namespace Chowla.Gram
open Ladder Levels Levels.Band
open Law (primes mem_primes)

variable {B H k L : ℕ} {ξ R : ℝ} {s : Finset ℕ}

lemma dyadic_disjoint {P Q : Finset ℕ} {x y : ℕ}
    (hp : P ⊆ primes x) (hq : Q ⊆ primes y) (hxy : 2 * x ≤ y) : Disjoint P Q :=
  disjoint_left.mpr fun _ h h' =>
    (mem_primes.mp (hp h)).1.2.not_ge (hxy.trans (mem_primes.mp (hq h')).1.1)

lemma Slot.separate (hB : 2 ≤ B) : Disjoint (first B H ξ k) (second B H ξ k) :=
  (dyadic_disjoint (band_subset ..) (band_subset ..)
    (show 2 * 2 ^ k ≤ 2 ^ k * B by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hB)).symm

lemma family_disjoint (P : ℕ → Finset ℕ) (B : ℕ)
    (hp : ∀ i ∈ s, P i ⊆ primes (2 ^ i * B)) : Set.PairwiseDisjoint (↑s) P := by
  have he (i j : ℕ) (h : i < j) : 2 * (2 ^ i * B) ≤ 2 ^ j * B := by
    rw [← Nat.mul_assoc, ← pow_succ']
    exact Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide) h)
  intro i hi j hj hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact dyadic_disjoint (hp i hi) (hp j hj) (he i j h)
  · exact (dyadic_disjoint (hp j hj) (hp i hi) (he j i h)).symm

lemma paired_bands (hB : 0 < B) (h : ∀ i ∈ s, Slot B H ξ R L i) :
    Bands s (first B H ξ) (slotWeight ξ) ∧ Bands s (second B H ξ) (slotWeight ξ) := by
  constructor
  · exact ⟨fun i hi => (h i hi).dense.prime, fun i hi => (h i hi).dense.nonempty,
      fun i hi => (h i hi).dense.small,
      family_disjoint _ B (fun i hi => (h i hi).dense.subset),
      fun i hi => (h i hi).dense.lower_weight (h i hi).kpos (h i hi).slope⟩
  · refine ⟨fun i hi => (h i hi).dense'.prime, fun i hi => (h i hi).dense'.nonempty,
      fun i hi => (h i hi).dense'.small,
      family_disjoint _ 1 (fun i hi => by simpa using (h i hi).dense'.subset), ?_⟩
    intro i hi
    refine (h i hi).dense'.lower_weight (h i hi).kpos (le_trans ?_ (h i hi).slope)
    exact Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ hB))

lemma paired_auxiliary (hB : 0 < B) (h : ∀ i ∈ s, Slot B H ξ R L i)
    (hr : 128 * oldBound H * log H ≤ R * ξ) :
    Auxiliary s (first B H ξ) H R ∧ Auxiliary s (second B H ξ) H R := by
  have h₁ (i : ℕ) : 2 ^ i ≤ 2 ^ i * B := Nat.le_mul_of_pos_right _ hB
  have h₂ (i : ℕ) (hi : i ∈ s) : 2 ^ i * B ≤ H :=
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

end Chowla.Gram
