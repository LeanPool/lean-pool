/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ladder.Scale
public import LeanPool.OrdinaryChowla.Ladder.Windows
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Supplying simultaneous mark removal from prime counts and wave nets -/

@[expose] public section
noncomputable section

/-! ## The common available reciprocal mass at two adjacent bands -/

section

open Finset

namespace Chowla.Ladder

/-- Share of the stage width allocated to each removal. -/
def allowance (δ : ℝ) (k : ℕ) := width δ / (64 * k)

variable {H : ℕ} {c : ℝ}

theorem allowance_nonneg (δ : ℝ) (k : ℕ) : 0 ≤ allowance δ k :=
  div_nonneg (width_nonneg _) (by positivity)

theorem index_sum (r : Room H) :
    Real.log H / 300 ≤ ∑ k ∈ indices H, 1 / (k : ℝ) := by
  have ht (n : ℕ) : (harmonic n : ℝ) = ∑ k ∈ Ioc 0 n, 1 / (k : ℝ) := by
    have he : Ioc 0 n = Icc 1 n := by ext k; simp only [mem_Ioc, mem_Icc]; omega
    simp only [he, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  let A := ⌊left H⌋₊
  let B := ⌊right H⌋₊
  have h₀ := r.pos
  have h₁ : 1 ≤ left H := Real.one_le_rpow (by exact_mod_cast h₀) (by norm_num)
  have ha : 1 ≤ A := Nat.le_floor (by simpa using h₁)
  have hab : A ≤ B := Nat.floor_mono (widths h₀).1
  have hsub : Ioc 0 A ⊆ Ioc 0 B := fun k hk =>
    mem_Ioc.mpr ⟨(mem_Ioc.mp hk).1, (mem_Ioc.mp hk).2.trans hab⟩
  have hd : Ioc 0 B \ Ioc 0 A = indices H := by
    change Ioc 0 B \ Ioc 0 A = Ioc A B
    ext k
    simp only [mem_sdiff, mem_Ioc]
    omega
  have he : ∑ k ∈ indices H, 1 / (k : ℝ) + ∑ k ∈ Ioc 0 A, 1 / (k : ℝ) =
      ∑ k ∈ Ioc 0 B, 1 / (k : ℝ) := by
    rw [← hd]
    exact sum_sdiff hsub
  rw [← ht, ← ht] at he
  have hl := harmonic_le_one_add_log A
  have hu := log_add_one_le_harmonic B
  have hla : Real.log A ≤ (29 / 400) * Real.log H := by
    have hlA : (A : ℝ) ≤ left H := Nat.floor_le (le_trans zero_le_one h₁)
    have hb := Real.log_le_log (by positivity : 0 < (A : ℝ)) hlA
    unfold left at hb
    rw [Real.log_rpow (by positivity)] at hb
    exact hb
  have hub : (19 / 240) * Real.log H ≤ Real.log (↑(B + 1) : ℝ) := by
    have hle : right H ≤ (↑(B + 1) : ℝ) := by
      push_cast
      exact (Nat.lt_floor_add_one _).le
    have hb := Real.log_le_log (by unfold right; positivity : 0 < right H) hle
    unfold right at hb
    rw [Real.log_rpow (by positivity)] at hb
    exact hb
  linarith [r.log]

theorem allowance_sum (r : Room H) (hc : c ≤ 1) :
    1000000 * (R H) ^ 2 ≤ ∑ k ∈ indices H, allowance (threshold c H) k := by
  have hr : 0 < R H := by linarith [r.loglog]
  have hl : 0 < Real.log H := by linarith [r.log]
  have he : ∑ k ∈ indices H, allowance (threshold c H) k =
      width (threshold c H) / 64 * (∑ k ∈ indices H, 1 / (k : ℝ)) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    unfold allowance
    ring
  rw [he]
  refine le_trans ?_ (mul_le_mul
    (div_le_div_of_nonneg_right (r.threshold_control hc).1 (by norm_num : (0 : ℝ) ≤ 64))
    (index_sum r) (by positivity) (div_nonneg (width_nonneg _) (by norm_num)))
  field_simp
  linarith [r.budget, pow_pos hr 3]

theorem selection_price (r : Room H) (hc : c ≤ 1) :
    4 * (100 * (768 + 49152 / scale H * ∑ i ∈ indices H, allowance (threshold c H) i)) <
      (∑ i ∈ indices H, allowance (threshold c H) i) * goal (threshold c H) ^ 2 := by
  let S := ∑ i ∈ indices H, allowance (threshold c H) i
  have hr : 0 < R H := by linarith [r.loglog]
  have hs : 1000000 * (R H) ^ 2 ≤ S := allowance_sum r hc
  have hs' : 0 < S := lt_of_lt_of_le (by positivity) hs
  have hscale : 1000000000000 * (R H) ^ 2 ≤ scale H := by
    linarith [r.loglog_cube, r.budget, r.log_le]
  have hscale' : 0 < scale H := zero_lt_one.trans_le r.scale_one
  have h₁ : 4 * (100 * (49152 / scale H * S)) ≤ S / (2 * R H ^ 2) := by
    field_simp
    linarith [sq_nonneg (R H)]
  have h₂ : 4 * (100 * 768) < S / (2 * R H ^ 2) := by
    field_simp
    linarith [pow_pos hr 2]
  have h₃ : S / (2 * R H ^ 2) + S / (2 * R H ^ 2) ≤ S * goal (threshold c H) ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (r.threshold_control hc).2 2) hs'.le)
    exact le_of_eq (by field_simp; ring)
  change 4 * (100 * (768 + 49152 / scale H * S)) < S * goal (threshold c H) ^ 2
  linarith

end Chowla.Ladder

end

open Filter Finset

namespace Chowla.Ladder
open Levels Levels.Band

variable {Z c δ : ℝ} {H j k ℓ : ℕ} {W : Waves}

/-- All the controls needed to select a single index at the two lengths. -/
structure Available (H ℓ : ℕ) (Z δ : ℝ) : Prop where
  size : H ≤ 2 ^ ℓ * H
  small : Small δ
  center : 1 < Z
  large : ∀ k ∈ indices H, ℓ < k
  prime : ∀ k ∈ indices H, ∀ j : ℕ, k - ℓ ≤ j → j ≤ k →
    2 ^ ℓ * H ≤ 2 ^ j ∧
    allowance δ k ≤ mass (row (width δ) j) ∧
    (mass (row (width δ) j))⁻¹ ≤ scale H ∧
    (Erase.modulus (row (width δ) j) : ℝ) ^ 2 ≤ Z / 32

theorem mass_control (r : Room H) (hc : c ≤ 1) (hu : Usable c H)
    (hi : Index H k) (g : Gap H ℓ) (hj : k - ℓ ≤ j) (hj' : j ≤ k)
    (ht : CountAt ((2 : ℝ) ^ j)) :
    allowance (threshold c H) k ≤ mass (row (width (threshold c H)) j) ∧
    (mass (row (width (threshold c H)) j))⁻¹ ≤ scale H := by
  let δ := threshold c H
  have hd := hu.ready.small
  have hl := (hu.index k ℓ hi g).1
  have hjp : 0 < j := by omega
  have hkp : 0 < k := by omega
  have hp : 1 < (↑(2 ^ j : ℕ) : ℝ) := by
    push_cast
    exact one_lt_pow₀ (by norm_num) hjp.ne'
  have hlog := Real.log_pos hp
  have h₁ : 100 * Real.log H ≤ Real.log (↑(2 ^ j : ℕ) : ℝ) ^ 2 := by
    push_cast
    exact (r.growth hi g hj).2
  have hr : 0 < R H := by linarith [r.loglog]
  have h₂ : 100 / Real.log (↑(2 ^ j : ℕ) : ℝ) ^ 2 ≤ width δ := by
    apply le_trans _ (r.threshold_control hc).1
    rw [div_le_div_iff₀ (by positivity) hr]
    linarith [r.loglog_le]
  have hn : CountAt (↑(2 ^ j : ℕ) : ℝ) := by push_cast; exact ht
  have h₃ := strip_lower hp hn hd.width_one h₂
  have h₄ : Real.log (↑(2 ^ j : ℕ) : ℝ) ≤ (k : ℝ) := by
    push_cast
    rw [Real.log_pow]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (show Real.log 2 ≤ 1 by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])).trans
        (Nat.cast_le.mpr hj')
  have hs : allowance δ k ≤ mass (row (width δ) j) :=
    (div_le_div_of_nonneg_left (width_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left h₄ (by norm_num : (0 : ℝ) ≤ 64))).trans h₃
  refine ⟨hs, ?_⟩
  have hw : 1 / R H ≤ width δ := (r.threshold_control hc).1
  have h₅ : (scale H)⁻¹ ≤ allowance δ k := by
    have hp' := zero_lt_one.trans_le r.scale_one
    rw [allowance, ← one_div]
    apply le_trans _ (div_le_div_of_nonneg_right hw (by positivity : 0 ≤ 64 * (k : ℝ)))
    rw [← div_mul_eq_div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hv : (k : ℝ) ≤ right H := hi.2
    calc
      _ = 64 * (k : ℝ) * R H := by ring
      _ ≤ 64 * right H * Real.log H := mul_le_mul
        (mul_le_mul_of_nonneg_left hv (by norm_num)) r.loglog_le hr.le
        (by unfold right; positivity)
      _ ≤ _ := r.exponent
  have hl' := h₅.trans hs
  have hs' := inv_anti₀ (inv_pos.mpr (zero_lt_one.trans_le r.scale_one)) hl'
  simpa only [inv_inv] using hs'

theorem available_eventually (hθ : Theta) (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ H : ℕ in atTop, ∀ Z : ℝ, 1 < Z → 0 < R Z → 64 * (H : ℝ) ≤ Z →
      (H : ℝ) ≤ 2 * (R Z) ^ 12 → ∀ ℓ : ℕ, Gap H ℓ → Available H ℓ Z (threshold c H) := by
  obtain ⟨A, hA⟩ := eventually_atTop.1 hθ.count
  filter_upwards [usable_eventually hc hc', room_eventually, uniform_scale,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop A] with H hu r hs hH
  intro Z hz hr hh ht ℓ g
  obtain ⟨hl, hf⟩ := hs Z hz hr hh ht
  have hle : H ≤ 2 ^ ℓ * H := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨hle, hu.ready.small, hz, fun k h => (hu.index k ℓ (mem_indices h) g).1, ?_⟩
  intro k hk j hj hj'
  have hi := mem_indices hk
  have h₁ := (r.growth hi g hj).1
  have h₂ := band_below_sqrt hi le_rfl hz hf
  have h₃ : A ≤ (2 : ℝ) ^ j := hH.trans (by exact_mod_cast hle.trans h₁)
  have hm := mass_control r hc'.le hu hi g hj hj' (hA _ h₃)
  exact ⟨h₁, hm.1, hm.2, period_small hz hl h₂ hj'⟩

namespace Available
variable (D : Available H ℓ Z δ)
include D

theorem bands (t : ℕ) (ht : t ≤ ℓ) :
    Gram.Bands (indices H) (fun k => row (width δ) (k - t)) (allowance δ) where
  prime _ _ := strip_prime _ _
  nonempty := by
    intro k hk
    have h₁ := D.large k hk
    have hp : 0 < allowance δ k := by
      have hδ := D.small.pos
      have hkp : 0 < k := by omega
      unfold allowance width
      positivity
    exact nonempty_of_mass_pos (hp.trans_le
      (D.prime k hk (k - t) (by omega) (by omega)).2.1)
  small _ _ := strip_upper (by positivity) _
  disjoint := by
    intro i hi j hj h
    have h₁ := D.large i hi
    have h₂ := D.large j hj
    exact row_disjoint _ (by omega)
  weight k hk := (D.prime k hk (k - t) (by omega) (by omega)).2.1

theorem large_at (t : ℕ) (ht : t ≤ ℓ) :
    Gram.Large (indices H) (fun k => row (width δ) (k - t))
      Z ((2 : ℝ) ^ ℓ * Z) H (2 ^ ℓ * H) (scale H) where
  reciprocal k hk := (D.prime k hk (k - t) (by omega) (by omega)).2.2.1
  period := by
    intro k hk
    have hlo : Z ≤ (2 : ℝ) ^ ℓ * Z :=
      le_mul_of_one_le_left (zero_le_one.trans D.center.le) (one_le_pow₀ (by norm_num))
    rw [min_eq_left hlo]
    exact (D.prime k hk (k - t) (by omega) (by omega)).2.2.2
  lower := by
    intro k hk p hp
    rw [max_eq_right D.size]
    exact (D.prime k hk (k - t) (by omega) (by omega)).1.trans
      (strip_dyadic _ _ _ hp).1

end Available

/-- The simultaneous selection in §A.3 requires just theta and nets. -/
theorem selector_eventually (hθ : Theta) (hn : Nets W) (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ H : ℕ in atTop, ∀ Z : ℝ, 1 < Z → 0 < R Z → 64 * (H : ℝ) ≤ Z →
      (H : ℝ) ≤ 2 * (R Z) ^ 12 → ∀ ℓ : ℕ, Gap H ℓ → Selector W Z H ℓ (threshold c H) := by
  filter_upwards [available_eventually hθ hc hc', hn.windows, room_eventually] with H h₁ h₂ r
  intro Z hz hr hh ht ℓ g f hf
  have D := h₁ Z hz hr hh ht ℓ g
  have hleft := D.bands 0 (Nat.zero_le _)
  have hright := D.bands ℓ le_rfl
  obtain ⟨k, hk, hp, hq, hp', _⟩ := Gram.four (fun k _ => allowance_nonneg _ k)
    (goal_pos (threshold c H)).le (f := f) hf hleft hright (h₂ ℓ g Z hh)
    (D.large_at 0 (Nat.zero_le _)) (D.large_at ℓ le_rfl) (selection_price r hc'.le)
  exact ⟨k, _, _, _, mem_indices hk, row_range D.small.width_one (hleft.nonempty k hk),
    row_full D.small.width_one k, row_range D.small.width_one (hright.nonempty k hk),
    le_rfl, hp, hq, hp'⟩

/-- The remaining analytic input at the small lengths. -/
def EarlyRaising (W : Waves) (c : ℝ) : Prop :=
  ∀ᶠ H : ℕ in atTop, ∀ Z : ℝ, 1 < Z → 0 < R Z → 64 * (H : ℝ) ≤ Z →
    (H : ℝ) ≤ 2 * (R Z) ^ 12 → RaiseAt W Z H (threshold c H)

theorem early_supply (hθ : Theta) (hn : Nets W) (hc : 0 < c) (hc' : c < 1)
    (hr : EarlyRaising W c) : ∃ M, Early W c M := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((selector_eventually hθ hn hc hc').and hr)
  refine ⟨M, ?_⟩
  intro H hh Z hz hR h₁ h₂ ℓ g
  exact ⟨(hM H hh).1 Z hz hR h₁ h₂ ℓ g, (hM H hh).2 Z hz hR h₁ h₂⟩

end Chowla.Ladder
