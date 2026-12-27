/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.CherenkovThresholdInterface.Basic
public import LeanPool.CherenkovThresholdInterface.Interval

/-! # Cherenkov threshold interface: evolution

A beta ramp toward one crosses the threshold speed
in finite steps and stays radiating below one. A
width ramp crosses the critical width in finite
steps and stays dark. Accumulated margin and load
over a linear beta ramp have exact quadratic forms,
and accumulated yield and margin at fixed beta are
exact step multiples. Candidate model only; ramp
starts and increments are declared inputs.
-/

namespace LeanPool.CherenkovThresholdInterface

public section
theorem betaRamp_lt_one {b0 : Rat} (hb : b0 < 1)
    (n : Nat) : betaRamp b0 n < 1 := by
  unfold betaRamp
  have hpos : 0 < (1 - b0) / ((n : Rat) + 1) :=
    div_pos_of_pos_of_pos (by grind)
      (by have := nat_cast_nonneg n; grind)
  grind

theorem betaRamp_ge_start {b0 : Rat} (hb : b0 < 1)
    (n : Nat) : b0 ≤ betaRamp b0 n := by
  unfold betaRamp
  have hle : (1 - b0) / ((n : Rat) + 1) ≤ 1 - b0 := by
    rw [div_le_iff_of_pos
      (by have := nat_cast_nonneg n; grind :
        (0:Rat) < (n : Rat) + 1)]
    have hnn := nat_cast_nonneg n
    have e1 : (1 - b0) * 1
        ≤ (1 - b0) * ((n : Rat) + 1) :=
      Rat.mul_le_mul_of_nonneg_left (by grind)
        (by grind)
    grind
  grind

theorem betaRamp_pos {b0 : Rat} (hb0 : 0 < b0)
    (hb : b0 < 1) (n : Nat) : 0 < betaRamp b0 n := by
  have h := betaRamp_ge_start hb n
  grind

theorem betaRamp_zero (b0 : Rat) :
    betaRamp b0 0 = b0 := by
  unfold betaRamp
  grind

theorem betaRamp_step_diff {b0 : Rat} (_hb : b0 < 1)
    (n : Nat) :
    betaRamp b0 (n + 1) - betaRamp b0 n
      = (1 - b0) / (((n : Rat) + 1) * ((n : Rat) + 2)) := by
  unfold betaRamp
  have hcast : (((n + 1 : Nat)) : Rat) = (n : Rat) + 1 := by
    simp
  rw [hcast]
  have hnn := nat_cast_nonneg n
  have h1 : (n : Rat) + 1 ≠ 0 := by grind
  have h2 : (n : Rat) + 1 + 1 ≠ 0 := by grind
  grind

theorem betaRamp_mono_step {b0 : Rat} (hb : b0 < 1)
    (n : Nat) :
    betaRamp b0 n < betaRamp b0 (n + 1) := by
  have h := betaRamp_step_diff hb n
  have hpos : 0 < (1 - b0)
      / (((n : Rat) + 1) * ((n : Rat) + 2)) :=
    div_pos_of_pos_of_pos (by grind)
      (Rat.mul_pos
        (by have := nat_cast_nonneg n; grind)
        (by have := nat_cast_nonneg n; grind))
  grind

theorem betaRamp_ne_one {b0 : Rat} (hb : b0 < 1)
    (n : Nat) : betaRamp b0 n ≠ 1 := by
  have h := betaRamp_lt_one hb n
  grind

theorem exists_betaRamp_gt {b0 t : Rat}
    (_hb : b0 < 1) (ht : t < 1) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → t < betaRamp b0 n := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 - b0) / (1 - t))
  refine ⟨N, ?_⟩
  intro n hn
  unfold betaRamp
  have hcast : (N : Rat) ≤ n := nat_cast_le_of_le hn
  have hnn := nat_cast_nonneg n
  have hgt : (1 - b0) / (1 - t) < (n : Rat) + 1 := by
    grind
  have hlt : (1 - b0) / ((n : Rat) + 1) < 1 - t := by
    rw [div_lt_iff_of_pos (by grind :
      (0:Rat) < (n : Rat) + 1)]
    rw [div_lt_iff_of_pos (by grind : (0:Rat) < 1 - t)]
      at hgt
    grind
  grind

theorem exists_betaRamp_close_one {b0 eps : Rat}
    (_hb : b0 < 1) (heps : 0 < eps) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n
      → 1 - betaRamp b0 n < eps := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 - b0) / eps)
  refine ⟨N, ?_⟩
  intro n hn
  unfold betaRamp
  have hcast : (N : Rat) ≤ n := nat_cast_le_of_le hn
  have hnn := nat_cast_nonneg n
  have hgt : (1 - b0) / eps < (n : Rat) + 1 := by grind
  have hlt : (1 - b0) / ((n : Rat) + 1) < eps := by
    rw [div_lt_iff_of_pos (by grind :
      (0:Rat) < (n : Rat) + 1)]
    rw [div_lt_iff_of_pos heps] at hgt
    have e1 : eps * ((n : Rat) + 1)
        = ((n : Rat) + 1) * eps := by grind
    grind
  grind

theorem widthRamp_step (s0 d : Rat) (n : Nat) :
    widthRamp s0 d (n + 1) - widthRamp s0 d n = d := by
  unfold widthRamp
  have hcast : (((n + 1 : Nat)) : Rat) = (n : Rat) + 1 := by
    simp
  rw [hcast]
  grind

theorem widthRamp_mono_step {s0 d : Rat} (hd : 0 < d)
    (n : Nat) :
    widthRamp s0 d n < widthRamp s0 d (n + 1) := by
  have h := widthRamp_step s0 d n
  grind

theorem widthRamp_pos {s0 d : Rat} (hs0 : 0 < s0)
    (hd : 0 < d) (n : Nat) : 0 < widthRamp s0 d n := by
  unfold widthRamp
  have hnn := nat_cast_nonneg n
  have hprod : 0 ≤ (n : Rat) * d :=
    Rat.mul_nonneg hnn (by grind)
  grind

theorem exists_widthRamp_gt {s0 d c : Rat}
    (hd : 0 < d) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → c < widthRamp s0 d n := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((c - s0) / d)
  refine ⟨N, ?_⟩
  intro n hn
  unfold widthRamp
  have hcast : (N : Rat) ≤ n := nat_cast_le_of_le hn
  rw [div_lt_iff_of_pos hd] at hN
  have e1 : (N : Rat) * d ≤ (n : Rat) * d :=
    Rat.mul_le_mul_of_nonneg_right hcast (by grind)
  grind

theorem betaLinRamp_step (b0 d : Rat) (n : Nat) :
    betaLinRamp b0 d (n + 1) - betaLinRamp b0 d n
      = d := by
  unfold betaLinRamp
  have hcast : (((n + 1 : Nat)) : Rat) = (n : Rat) + 1 := by
    simp
  rw [hcast]
  grind

theorem accumLoadLin_exact (H sigma e b0 d : Rat)
    (n : Nat) :
    accumLoadLin H sigma e b0 d n
      = refIndex H sigma e
        * ((n : Rat) * b0
          + d * ((n : Rat) * ((n : Rat) - 1) / 2)) := by
  induction n with
  | zero => rw [accumLoadLin_zero]; grind
  | succ k ih =>
    rw [accumLoadLin_succ, ih]
    unfold load betaLinRamp
    have hcast : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    rw [hcast]
    grind

theorem accumMarginLin_exact (H sigma e b0 d : Rat)
    (n : Nat) :
    accumMarginLin H sigma e b0 d n
      = refIndex H sigma e
          * ((n : Rat) * b0
            + d * ((n : Rat) * ((n : Rat) - 1) / 2))
        - n := by
  induction n with
  | zero => rw [accumMarginLin_zero]; grind
  | succ k ih =>
    rw [accumMarginLin_succ, ih]
    unfold margin load betaLinRamp
    have hcast : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    rw [hcast]
    grind

theorem accumYieldConst_exact (H sigma e beta : Rat)
    (n : Nat) :
    accumYieldConst H sigma e beta n
      = n * yieldF H sigma e beta := by
  induction n with
  | zero => rw [accumYieldConst_zero]; grind
  | succ k ih =>
    rw [accumYieldConst_succ, ih]
    have hcast : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    rw [hcast]
    grind

theorem accumMarginConst_exact (H sigma e beta : Rat)
    (n : Nat) :
    accumMarginConst H sigma e beta n
      = n * margin H sigma e beta := by
  induction n with
  | zero => rw [accumMarginConst_zero]; grind
  | succ k ih =>
    rw [accumMarginConst_succ, ih]
    have hcast : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    rw [hcast]
    grind

theorem accumMarginLin_eq_load_sub (H sigma e b0 d : Rat)
    (n : Nat) :
    accumMarginLin H sigma e b0 d n
      = accumLoadLin H sigma e b0 d n - n := by
  rw [accumMarginLin_exact, accumLoadLin_exact]

theorem accumYieldConst_step (H sigma e beta : Rat)
    (n : Nat) :
    accumYieldConst H sigma e beta (n + 1)
      - accumYieldConst H sigma e beta n
      = yieldF H sigma e beta := by
  rw [accumYieldConst_succ]
  grind

theorem accumMarginLin_step (H sigma e b0 d : Rat)
    (n : Nat) :
    accumMarginLin H sigma e b0 d (n + 1)
      - accumMarginLin H sigma e b0 d n
      = margin H sigma e (betaLinRamp b0 d n) := by
  rw [accumMarginLin_succ]
  grind


/-! ## Main results -/

theorem ramp_evolution {H sigma e beta b0 s0 d : Rat}
    (hH : 0 < H) (hs : 0 < sigma)
    (he : 0 < e) (hb : 0 < beta)
    (hb1 : beta < 1) (hb0 : 0 < b0)
    (hb01 : b0 < 1) (hs0 : 0 < s0)
    (hd : 0 < d) :
    (∃ N : Nat, ∀ n : Nat, N ≤ n → thresh H sigma e < betaRamp b0 n
    ∧ betaRamp b0 n < 1
    ∧ 1 < load H sigma e (betaRamp b0 n))
    ∧ (∃ N : Nat, ∀ n : Nat, N ≤ n → critWidth H e beta < widthRamp s0 d
      n
    ∧ load H (widthRamp s0 d n) e beta < 1
    ∧ yieldF H (widthRamp s0 d n) e beta < 0
    ∧ margin H (widthRamp s0 d n) e beta < 0)
    ∧ (∀ n : Nat, betaRamp b0 n < betaRamp b0 (n + 1))
    ∧ (∀ n : Nat, widthRamp s0 d n < widthRamp s0 d (n + 1))
    ∧ (∀ n : Nat, betaRamp b0 (n + 1) - betaRamp b0 n = (1 - b0) / (((n
      : Rat) + 1) * ((n : Rat) + 2)))
    ∧ (∀ n : Nat, widthRamp s0 d (n + 1) - widthRamp s0 d n = d) := by
  refine ⟨?_, ?_,
    fun n => betaRamp_mono_step hb01 n,
    fun n => widthRamp_mono_step hd n,
    fun n => betaRamp_step_diff hb01 n,
    fun n => widthRamp_step s0 d n⟩
  · have hthresh : thresh H sigma e < 1 :=
      thresh_lt_one hH (by grind) he
    obtain ⟨N, hN⟩ := exists_betaRamp_gt hb01 hthresh
    refine ⟨N, fun n hn => ⟨hN n hn, betaRamp_lt_one hb01 n,
      ?_⟩⟩
    exact (load_gt_one_iff_thresh_lt_beta hH (by grind) he
      (betaRamp_pos hb0 hb01 n)).mpr (hN n hn)
  · obtain ⟨N, hN⟩ := exists_widthRamp_gt (s0 := s0)
      (d := d) (c := critWidth H e beta) hd
    refine ⟨N, fun n hn => ⟨hN n hn, ?_, ?_, ?_⟩⟩
    · exact (critWidth_lt_sigma_iff_load hH
        (widthRamp_pos hs0 hd n) he hb hb1).mp (hN n hn)
    · have hload : load H (widthRamp s0 d n) e beta < 1 :=
        (critWidth_lt_sigma_iff_load hH
          (widthRamp_pos hs0 hd n) he hb hb1).mp (hN n hn)
      exact (yieldF_neg_iff_load hH
        (by have hp := widthRamp_pos hs0 hd n; grind)
        he hb).mpr hload
    · have hload : load H (widthRamp s0 d n) e beta < 1 :=
        (critWidth_lt_sigma_iff_load hH
          (widthRamp_pos hs0 hd n) he hb hb1).mp (hN n hn)
      exact margin_neg_iff_load.mpr hload

theorem accumulation_exact {H sigma e beta b0 d : Rat} {n : Nat}
    (hH : 0 < H) (hs : 0 < sigma)
    (he : 0 < e) (hb : 0 < beta) :
    accumLoadLin H sigma e b0 d n = refIndex H sigma e * ((n : Rat) * b0
      + d * ((n : Rat) * ((n : Rat) - 1) / 2))
    ∧ accumMarginLin H sigma e b0 d n = refIndex H sigma e * ((n : Rat)
      * b0 + d * ((n : Rat) * ((n : Rat) - 1) / 2)) - n
    ∧ accumYieldConst H sigma e beta n = n * yieldF H sigma e beta
    ∧ accumMarginConst H sigma e beta n = n * margin H sigma e beta
    ∧ accumMarginLin H sigma e b0 d n = accumLoadLin H sigma e b0 d n -
      n
    ∧ accumYieldConst H sigma e beta (n + 1) - accumYieldConst H sigma e
      beta n = yieldF H sigma e beta
    ∧ accumMarginLin H sigma e b0 d (n + 1) - accumMarginLin H sigma e
      b0 d n = margin H sigma e (betaLinRamp b0 d n)
    ∧ 0 < coneSq H sigma e beta
    ∧ yieldF H sigma e beta < 1 := by
  exact ⟨accumLoadLin_exact H sigma e b0 d n,
    accumMarginLin_exact H sigma e b0 d n,
    accumYieldConst_exact H sigma e beta n,
    accumMarginConst_exact H sigma e beta n,
    accumMarginLin_eq_load_sub H sigma e b0 d n,
    accumYieldConst_step H sigma e beta n,
    accumMarginLin_step H sigma e b0 d n,
    coneSq_pos hH (by grind) he hb,
    yieldF_lt_one hH (by grind) he hb⟩

