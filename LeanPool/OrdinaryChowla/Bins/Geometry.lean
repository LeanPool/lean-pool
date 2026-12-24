/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Bins.Supply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rounded lengths and period growth of a prime stage

The rounded product of the lower endpoints pays for the incoming length
and log period. The extra factor of the scheduled width absorbs rounding.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen)
namespace Chowla.Bins.Supply

variable {Q : ℕ} (s : Supply Q)

theorem stage_X_lower (j : ℕ) (a : Label (s.stage j)) :
    (X Q (j * k Q)) ^ 4 ≤ Fixed.X (chosen (s.stage j) a) := by
  let i : Fin (k Q) := ⟨0, s.ranges.hk⟩
  exact ((s.adm _).lo (a i)).trans (s.stage_x_le j a i)

theorem stage_D_lower (j : ℕ) (a : Label (s.stage j)) :
    X Q (j * k Q) ≤ (⌊Fixed.X (chosen (s.stage j) a)⌋₊ : ℝ) := by
  have hx : (200 : ℝ) ^ 4 ≤ X Q (j * k Q) :=
    s.ranges.large.trans (X_mono Q (Nat.zero_le _))
  have h1 : 2 ≤ X Q (j * k Q) := by linarith only [hx]
  have h2 : X Q (j * k Q) + 1 ≤ (X Q (j * k Q)) ^ 2 := by nlinarith only [h1]
  have h3 : (X Q (j * k Q)) ^ 2 ≤ (X Q (j * k Q)) ^ 4 :=
    pow_le_pow_right₀ (X_gt_one ..).le (by decide)
  linarith only [h2, h3, s.stage_X_lower j a, Nat.lt_floor_add_one (Fixed.X (chosen (s.stage j) a))]

theorem stage_D_pos (j : ℕ) (a : Label (s.stage j)) :
    0 < ⌊Fixed.X (chosen (s.stage j) a)⌋₊ := by
  exact_mod_cast (X_pos ..).trans_le (s.stage_D_lower j a)

theorem stage_D_le (j : ℕ) (a : Label (s.stage j)) (c : Fixed.Choice (chosen (s.stage j) a)) :
    ⌊Fixed.X (chosen (s.stage j) a)⌋₊ ≤ Fixed.d (chosen (s.stage j) a) c := by
  exact_mod_cast (Nat.floor_le (Fixed.X_pos _).le).trans (Fixed.X_le _ c)

/-- The number of possible composite steps is paid for by the rounded
length multiplier. -/
theorem stage_count (j : ℕ) (a : Label (s.stage j)) :
    Fintype.card (Fixed.Choice (chosen (s.stage j) a)) ≤
      ⌊Fixed.X (chosen (s.stage j) a)⌋₊ := by
  let b := chosen (s.stage j) a
  apply Nat.le_floor
  rw [Fintype.card_pi, Nat.cast_prod]
  refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => ?_)
  rw [(b i).card]
  exact (s.adm _).size (a i)

theorem stage_H_le_D (j : ℕ) (a : Label (s.stage j)) {H : ℕ}
    (hh : (H : ℝ) ≤ X Q (j * k Q)) : H ≤ ⌊Fixed.X (chosen (s.stage j) a)⌋₊ := by
  exact_mod_cast hh.trans (s.stage_D_lower j a)

theorem stage_H (j : ℕ) (a : Label (s.stage j)) {H : ℕ}
    (hh : (H : ℝ) ≤ X Q (j * k Q)) :
    ((⌊Fixed.X (chosen (s.stage j) a)⌋₊ * H : ℕ) : ℝ) ≤ X Q ((j + 1) * k Q) := by
  rw [Nat.cast_mul, mul_comm]
  exact (mul_le_mul hh (Nat.floor_le (Fixed.X_pos _).le)
    (by positivity) (X_pos ..).le).trans (s.stage_X j a)

include s in
theorem X_wide (t : ℕ) : 10 * (n Q : ℝ) ^ 2 ≤ X Q t := by
  have hn : (2 : ℝ) ≤ n Q := by exact_mod_cast s.ranges.hn
  have h := pow_le_pow_right₀ (by linarith : 1 ≤ (n Q : ℝ)) (by decide : 2 ≤ 4)
  exact (by linarith only [h, sq_nonneg (n Q : ℝ), s.ranges.wide] :
    10 * (n Q : ℝ) ^ 2 ≤ X Q 0).trans (X_mono Q (Nat.zero_le _))

theorem stage_rounding (j : ℕ) (a : Label (s.stage j)) :
    Fixed.X (chosen (s.stage j) a) ≤
      (1 + 1 / (n Q : ℝ) ^ 2) * ⌊Fixed.X (chosen (s.stage j) a)⌋₊ := by
  let Y := Fixed.X (chosen (s.stage j) a)
  have hn : (2 : ℝ) ≤ n Q := by exact_mod_cast s.ranges.hn
  have hn' : 0 < (n Q : ℝ) := by linarith only [hn]
  have hd : 10 * (n Q : ℝ) ^ 2 ≤ (⌊Y⌋₊ : ℝ) :=
    (s.X_wide _).trans (s.stage_D_lower j a)
  have hh : (n Q : ℝ) ^ 2 ≤ (⌊Y⌋₊ : ℝ) := by linarith only [hd, sq_nonneg (n Q : ℝ)]
  rw [add_mul, one_mul, one_div, inv_mul_eq_div]
  exact (Nat.lt_floor_add_one Y).le.trans
    (add_le_add le_rfl ((one_le_div (by positivity)).mpr hh))

theorem stage_d_le (j : ℕ) (a : Label (s.stage j)) (c : Fixed.Choice (chosen (s.stage j) a)) :
    (Fixed.d (chosen (s.stage j) a) c : ℝ) ≤
      Sample.Schedule.L Q * ⌊Fixed.X (chosen (s.stage j) a)⌋₊ := by
  let b := chosen (s.stage j) a
  let w := 1 + 1 / (n Q : ℝ) ^ 2
  unfold Fixed.d step
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ i, w * (b i).x := by
      refine prod_le_prod₀ (fun i _ => by positivity) (fun i _ => ?_)
      exact (s.adm _).narrow (a i) _ (c i).property
    _ = w ^ (k Q) * Fixed.X b := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      rfl
    _ ≤ w ^ (k Q) * (w * ⌊Fixed.X b⌋₊) :=
      mul_le_mul_of_nonneg_left (s.stage_rounding j a) (by unfold w; positivity)
    _ = _ := by rw [← mul_assoc, ← pow_succ]; rfl

include s in
theorem k_le_n : k Q ≤ n Q := by
  have hm : 0 < m Q := by
    by_contra! hm
    have h := s.ranges.hn
    simp [n, Nat.eq_zero_of_le_zero hm] at h
  exact Nat.le_mul_of_pos_left _ hm

theorem stage_log_q (j : ℕ) (a : Label (s.stage j)) :
    Real.log (Fixed.q (chosen (s.stage j) a)) ≤
      8 * (n Q : ℝ) * ⌊Fixed.X (chosen (s.stage j) a)⌋₊ := by
  let b := chosen (s.stage j) a
  let D := (⌊Fixed.X b⌋₊ : ℝ)
  have hd : 1 ≤ D := (X_gt_one ..).le.trans (s.stage_D_lower j a)
  have hx : Fixed.X b ≤ 2 * D := by
    have hl : Fixed.X b < D + 1 := Nat.lt_floor_add_one _
    linarith only [hl, hd]
  have hk : (k Q : ℝ) ≤ n Q := by exact_mod_cast s.k_le_n
  rw [Fixed.q, Nat.cast_prod, Real.log_prod (fun i _ =>
    Nat.cast_ne_zero.mpr (b i).q_pos.ne')]
  calc
    _ ≤ ∑ _ : Fin (k Q), 8 * D := by
      refine sum_le_sum fun i _ => (log_modulus_le (b i)).trans ?_
      have hi : (b i).x ≤ Fixed.X b := s.stage_x_le j a i
      linarith only [hi, hx]
    _ ≤ 8 * (n Q : ℝ) * D := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right hk (zero_le_one.trans hd)]

theorem stage_period (j : ℕ) (a : Label (s.stage j)) {M : ℕ} (hM : 0 < M)
    (hm : Real.log (M : ℝ) ≤ X Q (j * k Q)) :
    Real.log (2 * ((M * Fixed.q (chosen (s.stage j) a) : ℕ) : ℝ)) ≤
      10 * (n Q : ℝ) * ⌊Fixed.X (chosen (s.stage j) a)⌋₊ := by
  let b := chosen (s.stage j) a
  let D := (⌊Fixed.X b⌋₊ : ℝ)
  have hd : 1 ≤ D := (X_gt_one ..).le.trans (s.stage_D_lower j a)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hq : (0 : ℝ) < Fixed.q b := by exact_mod_cast Fixed.q_pos b
  have hn : (2 : ℝ) ≤ n Q := by exact_mod_cast s.ranges.hn
  have hmq : Real.log (M : ℝ) ≤ D := hm.trans (s.stage_D_lower j a)
  have hu : Real.log (Fixed.q b) ≤ 8 * (n Q : ℝ) * D := s.stage_log_q j a
  change Real.log (2 * ((M * Fixed.q b : ℕ) : ℝ)) ≤ 10 * (n Q : ℝ) * D
  rw [Nat.cast_mul, Real.log_mul (by norm_num) (mul_pos hM' hq).ne',
    Real.log_mul hM'.ne' hq.ne']
  linarith only [hd, hmq, hu, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_le_mul_of_nonneg_right hn (zero_le_one.trans hd)]

theorem stage_log (j : ℕ) (a : Label (s.stage j)) {M : ℕ} (hM : 0 < M)
    (hm : Real.log (M : ℝ) ≤ X Q (j * k Q)) :
    Real.log ((M * Fixed.q (chosen (s.stage j) a) : ℕ) : ℝ) ≤ X Q ((j + 1) * k Q) := by
  let b := chosen (s.stage j) a
  have hpos : (0 : ℝ) < (M * Fixed.q b : ℕ) :=
    by exact_mod_cast Nat.mul_pos hM (Fixed.q_pos b)
  have hn : (2 : ℝ) ≤ n Q := by exact_mod_cast s.ranges.hn
  have hwide : 10 * (n Q : ℝ) ≤ X Q (j * k Q) :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith : 1 ≤ (n Q : ℝ))
      (by decide : (2 : ℕ) ≠ 0)) (by norm_num)).trans (s.X_wide _)
  calc
    _ ≤ Real.log (2 * ((M * Fixed.q b : ℕ) : ℝ)) :=
      Real.log_le_log hpos (le_mul_of_one_le_left hpos.le (by norm_num))
    _ ≤ 10 * (n Q : ℝ) * ⌊Fixed.X b⌋₊ := s.stage_period j a hM hm
    _ ≤ X Q (j * k Q) * Fixed.X b :=
      mul_le_mul hwide (Nat.floor_le (Fixed.X_pos b).le) (by positivity) (X_pos ..).le
    _ ≤ _ := s.stage_X j a

end Chowla.Bins.Supply
