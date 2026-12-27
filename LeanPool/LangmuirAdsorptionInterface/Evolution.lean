/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.LangmuirAdsorptionInterface.Basic
public import LeanPool.LangmuirAdsorptionInterface.Interval

/-! # Langmuir adsorption interface: evolution

A species-one load ramp raises species-one coverage
and total coverage, lowers the empty share, and
displaces species two off the surface step by step
even though its own load never changes. A width
ramp eventually keeps total coverage strictly below one-half.
A load ramp eventually keeps total coverage strictly above one-half.
Accumulated total coverage is trapped between step count times
the first total and step count itself.
-/

namespace LeanPool.LangmuirAdsorptionInterface

public section

theorem loadRamp_pos {a d : Rat} (ha : 0 < a)
    (hd : 0 < d) (n : Nat) :
    0 < loadRamp a d n := by
  unfold loadRamp
  have h1 : (0:Rat) ≤ n := nat_cast_nonneg n
  have h2 : 0 ≤ (n : Rat) * d :=
    Rat.mul_nonneg h1 (by grind)
  grind

theorem widthRamp_pos {s d : Rat} (hs : 0 < s)
    (hd : 0 < d) (n : Nat) :
    0 < widthRamp s d n := by
  unfold widthRamp
  have h1 : (0:Rat) ≤ n := nat_cast_nonneg n
  have h2 : 0 ≤ (n : Rat) * d :=
    Rat.mul_nonneg h1 (by grind)
  grind

theorem loadRamp_succ (a d : Rat) (n : Nat) :
    loadRamp a d (n + 1) = loadRamp a d n + d := by
  unfold loadRamp
  have h : (((n + 1 : Nat)) : Rat) = (n : Rat) + 1 := by
    simp
  rw [h]
  grind

theorem widthRamp_succ (s d : Rat) (n : Nat) :
    widthRamp s d (n + 1) = widthRamp s d n + d := by
  unfold widthRamp
  have h : (((n + 1 : Nat)) : Rat) = (n : Rat) + 1 := by
    simp
  rw [h]
  grind

theorem loadRamp_mono {a d : Rat} (hd : 0 < d)
    {m n : Nat} (h : m ≤ n) :
    loadRamp a d m ≤ loadRamp a d n := by
  unfold loadRamp
  have h1 : (m : Rat) ≤ n := by
    induction n with
    | zero =>
      have : m = 0 := by omega
      rw [this]; grind
    | succ k ih =>
      by_cases hm : m ≤ k
      · have h2 := ih hm
        have h3 : (((k + 1 : Nat)) : Rat)
            = (k : Rat) + 1 := by simp
        rw [h3]; grind
      · have : m = k + 1 := by omega
        rw [this]; grind
  have h2 : (m : Rat) * d ≤ (n : Rat) * d :=
    Rat.mul_le_mul_of_nonneg_right h1 (by grind)
  grind

theorem cover1_le_of_le_load {H sigma a1 a2 b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha1 : 0 < a1)
    (hb : 0 < b) (h : a1 ≤ a2) :
    cover1 H sigma a1 b ≤ cover1 H sigma a2 b := by
  by_cases he : a1 = a2
  · rw [he]; grind
  · have hlt := cover1_mono_load (a2 := a2) hH hs
      ha1 hb (by grind)
    grind

theorem cover2_le_of_le_load {H sigma a1 a2 b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha1 : 0 < a1)
    (hb : 0 < b) (h : a1 ≤ a2) :
    cover2 H sigma a2 b ≤ cover2 H sigma a1 b := by
  by_cases he : a1 = a2
  · rw [he]; grind
  · have hlt := cover2_antitone_load (a2 := a2) hH hs
      ha1 hb (by grind)
    grind

theorem totalCover_le_of_le_load
    {H sigma a1 a2 b : Rat} (hH : 0 < H)
    (hs : 0 < sigma) (ha1 : 0 < a1) (hb : 0 < b)
    (h : a1 ≤ a2) :
    totalCover H sigma a1 b
      ≤ totalCover H sigma a2 b := by
  by_cases he : a1 = a2
  · rw [he]; grind
  · have hlt := totalCover_mono_load (a2 := a2) hH hs
      ha1 hb (by grind)
    grind

theorem displacement_step {H sigma a b d : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) (hd : 0 < d) (n : Nat) :
    cover2 H sigma (loadRamp a d (n + 1)) b
        < cover2 H sigma (loadRamp a d n) b
      ∧ cover1 H sigma (loadRamp a d n) b
          < cover1 H sigma (loadRamp a d (n + 1)) b
      ∧ totalCover H sigma (loadRamp a d n) b
          < totalCover H sigma
              (loadRamp a d (n + 1)) b
      ∧ emptyShare H sigma (loadRamp a d (n + 1)) b
          < emptyShare H sigma (loadRamp a d n) b := by
  have hpos := loadRamp_pos ha hd n
  rw [loadRamp_succ]
  exact ⟨cover2_antitone_load hH hs hpos hb
      (by grind),
    cover1_mono_load hH hs hpos hb (by grind),
    totalCover_mono_load hH hs hpos hb (by grind),
    emptyShare_antitone_load hH hs hpos hb
      (by grind)⟩

theorem displacement_evolution
    {H sigma a b d : Rat} (hH : 0 < H)
    (hs : 0 < sigma) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) :
    (∀ n : Nat,
      cover2 H sigma (loadRamp a d (n + 1)) b
          < cover2 H sigma (loadRamp a d n) b
        ∧ cover1 H sigma (loadRamp a d n) b
            < cover1 H sigma (loadRamp a d (n + 1)) b
        ∧ totalCover H sigma (loadRamp a d n) b
            < totalCover H sigma
                (loadRamp a d (n + 1)) b
        ∧ emptyShare H sigma
              (loadRamp a d (n + 1)) b
            < emptyShare H sigma (loadRamp a d n) b)
      ∧ (∀ m n : Nat, m ≤ n →
          cover2 H sigma (loadRamp a d n) b
            ≤ cover2 H sigma (loadRamp a d m) b
            ∧ cover1 H sigma (loadRamp a d m) b
                ≤ cover1 H sigma (loadRamp a d n) b
            ∧ totalCover H sigma (loadRamp a d m) b
                ≤ totalCover H sigma
                    (loadRamp a d n) b)
      ∧ (∀ n : Nat,
          cover1 H sigma (loadRamp a d n) b
            + cover2 H sigma (loadRamp a d n) b
            + emptyShare H sigma (loadRamp a d n) b
            = 1
            ∧ cover1 H sigma (loadRamp a d n) b
                / cover2 H sigma (loadRamp a d n) b
                = loadRamp a d n / b) := by
  refine ⟨fun n => displacement_step hH hs ha hb hd n,
    ?_, ?_⟩
  · intro m n hmn
    have hle := loadRamp_mono (a := a) hd hmn
    have hpos := loadRamp_pos ha hd m
    exact ⟨cover2_le_of_le_load hH hs hpos hb hle,
      cover1_le_of_le_load hH hs hpos hb hle,
      totalCover_le_of_le_load hH hs hpos hb hle⟩
  · intro n
    have hpos := loadRamp_pos ha hd n
    exact ⟨cover_sum_eq_one hH hs hpos hb,
      cover_ratio_eq_selectivity hH hs hpos hb⟩

theorem width_ramp_crosses_half
    {H s a b d : Rat} (hH : 0 < H) (hs : 0 < s)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    ∃ n : Nat,
      totalCover H (widthRamp s d n) a b < 1 / 2
        ∧ ∀ m : Nat, n ≤ m →
            totalCover H (widthRamp s d m) a b
              < 1 / 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((H * (a + b - 1) - s) / d)
  have hwidth : H * (a + b - 1) < widthRamp s d n := by
    unfold widthRamp
    rw [div_lt_iff_of_pos hd] at hn
    grind
  refine ⟨n, ?_, ?_⟩
  · exact (total_lt_half_iff hH
      (widthRamp_pos hs hd n) ha hb).mpr hwidth
  · intro m hmn
    have hle : widthRamp s d n ≤ widthRamp s d m :=
      loadRamp_mono hd hmn
    exact (total_lt_half_iff hH
      (widthRamp_pos hs hd m) ha hb).mpr (by grind)

theorem load_ramp_crosses_half
    {H sigma a b d : Rat} (hH : 0 < H)
    (hs : 0 < sigma) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) :
    ∃ n : Nat,
      1 / 2 < totalCover H sigma (loadRamp a d n) b
        ∧ ∀ m : Nat, n ≤ m →
            1 / 2 < totalCover H sigma
              (loadRamp a d m) b := by
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((sigma / H + 1 - b - a) / d)
  have hload : sigma < H * (loadRamp a d n + b - 1) := by
    unfold loadRamp
    rw [div_lt_iff_of_pos hd] at hn
    have h1 : sigma / H * H = sigma := by
      have hne : H ≠ 0 := by grind
      grind
    have h2 : 0 < H * ((n : Rat) * d
        - (sigma / H + 1 - b - a)) :=
      Rat.mul_pos hH (by grind)
    grind
  refine ⟨n, ?_, ?_⟩
  · exact (half_lt_total_iff hH hs
      (loadRamp_pos ha hd n) hb).mpr hload
  · intro m hmn
    have hle : loadRamp a d n ≤ loadRamp a d m :=
      loadRamp_mono hd hmn
    exact (half_lt_total_iff hH hs
      (loadRamp_pos ha hd m) hb).mpr (by
        have h1 : H * (loadRamp a d n + b - 1)
            ≤ H * (loadRamp a d m + b - 1) :=
          Rat.mul_le_mul_of_nonneg_left (by grind)
            (by grind)
        grind)

theorem load_ramp_cover1_exceeds
    {H sigma a b d t : Rat} (hH : 0 < H)
    (hs : 0 < sigma) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (ht : t < 1) :
    ∃ n : Nat,
      t < cover1 H sigma (loadRamp a d n) b := by
  by_cases ht0 : t ≤ 0
  · exact ⟨0, by
      have h1 := cover1_pos hH hs ha hb
      unfold loadRamp
      simp
      grind⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt
      ((t * (H + sigma + H * b)
        / (H * (1 - t)) - a) / d)
    refine ⟨n, ?_⟩
    have hpos := loadRamp_pos ha hd n
    unfold cover1 denom
    have hdpos := denom_pos hH hs hpos hb
    unfold denom at hdpos
    rw [lt_div_iff_of_pos hdpos]
    unfold loadRamp at *
    rw [div_lt_iff_of_pos hd] at hn
    have h1 : t * (H + sigma + H * b)
        / (H * (1 - t)) * (H * (1 - t))
        = t * (H + sigma + H * b) := by
      have hne : H * (1 - t) ≠ 0 :=
        mul_ne_zero_of_ne (by grind) (by grind)
      grind
    have h2 : 0 < H * (1 - t) :=
      Rat.mul_pos hH (by grind)
    have h3 : 0 < H * (1 - t) * ((n : Rat) * d
        - (t * (H + sigma + H * b)
          / (H * (1 - t)) - a)) :=
      Rat.mul_pos h2 (by grind)
    grind

theorem load_ramp_cover2_below
    {H sigma a b d eps : Rat} (hH : 0 < H)
    (hs : 0 < sigma) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (heps : 0 < eps) :
    ∃ n : Nat,
      cover2 H sigma (loadRamp a d n) b < eps := by
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((H * b / eps - (H + sigma) - H * (a + b))
      / (H * d))
  refine ⟨n, ?_⟩
  have hpos := loadRamp_pos ha hd n
  unfold cover2 denom
  have hdpos := denom_pos hH hs hpos hb
  unfold denom at hdpos
  rw [div_lt_iff_of_pos hdpos]
  unfold loadRamp at *
  rw [div_lt_iff_of_pos
    (Rat.mul_pos hH hd)] at hn
  have h1 : H * b / eps * eps = H * b := by
    have hne : eps ≠ 0 := by grind
    grind
  have h2 : 0 < eps * ((n : Rat) * (H * d)
      - (H * b / eps - (H + sigma) - H * (a + b))) :=
    Rat.mul_pos heps (by grind)
  grind

theorem crossing_evolution
    {H sigma a b d : Rat} (hH : 0 < H)
    (hs : 0 < sigma) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) :
    (∃ n : Nat,
      totalCover H (widthRamp sigma d n) a b < 1 / 2
        ∧ ∀ m : Nat, n ≤ m →
            totalCover H (widthRamp sigma d m) a b
              < 1 / 2)
      ∧ (∃ n : Nat,
          1 / 2 < totalCover H sigma
              (loadRamp a d n) b
            ∧ ∀ m : Nat, n ≤ m →
                1 / 2 < totalCover H sigma
                  (loadRamp a d m) b)
      ∧ (∀ t : Rat, t < 1 → ∃ n : Nat,
          t < cover1 H sigma (loadRamp a d n) b)
      ∧ (∀ eps : Rat, 0 < eps → ∃ n : Nat,
          cover2 H sigma (loadRamp a d n) b
            < eps) := by
  exact ⟨width_ramp_crosses_half hH hs ha hb hd,
    load_ramp_crosses_half hH hs ha hb hd,
    fun t ht =>
      load_ramp_cover1_exceeds hH hs ha hb hd ht,
    fun eps heps =>
      load_ramp_cover2_below hH hs ha hb hd heps⟩

theorem accumTotal_bounds {H sigma a b d : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) (hd : 0 < d) (n : Nat) :
    (n : Rat) * totalCover H sigma a b
        ≤ accumTotal H sigma a b d n
      ∧ accumTotal H sigma a b d n ≤ n
      ∧ 0 ≤ accumTotal H sigma a b d n := by
  induction n with
  | zero =>
    unfold accumTotal
    simp
  | succ k ih =>
    rw [accumTotal_succ]
    have hpos := loadRamp_pos ha hd k
    have hterm_pos :
        0 < totalCover H sigma (loadRamp a d k) b :=
      totalCover_pos hH hs hpos hb
    have hterm_lt :
        totalCover H sigma (loadRamp a d k) b < 1 :=
      totalCover_lt_one hH hs hpos hb
    have hterm_ge :
        totalCover H sigma a b
          ≤ totalCover H sigma (loadRamp a d k) b := by
      have hle : a ≤ loadRamp a d k := by
        unfold loadRamp
        have h1 : (0:Rat) ≤ k := nat_cast_nonneg k
        have h2 : 0 ≤ (k : Rat) * d :=
          Rat.mul_nonneg h1 (by grind)
        grind
      exact totalCover_le_of_le_load hH hs ha hb hle
    have hcast : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    rw [hcast]
    refine ⟨by grind, by grind, by grind⟩

theorem accumTotal_mono_steps {H sigma a b d : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) (hd : 0 < d) (n : Nat) :
    accumTotal H sigma a b d n
      ≤ accumTotal H sigma a b d (n + 1) := by
  rw [accumTotal_succ]
  have hpos := loadRamp_pos ha hd n
  have hterm :=
    totalCover_pos hH hs hpos hb
  grind

theorem accumulation_exact {H sigma a b d : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) (hd : 0 < d) :
    (∀ n : Nat,
      accumTotal H sigma a b d (n + 1)
        = accumTotal H sigma a b d n
          + totalCover H sigma (loadRamp a d n) b)
      ∧ (∀ n : Nat,
          (n : Rat) * totalCover H sigma a b
              ≤ accumTotal H sigma a b d n
            ∧ accumTotal H sigma a b d n ≤ n
            ∧ 0 ≤ accumTotal H sigma a b d n)
      ∧ (∀ n : Nat,
          accumTotal H sigma a b d n
            ≤ accumTotal H sigma a b d (n + 1))
      ∧ accumTotal H sigma a b d 0 = 0 := by
  exact ⟨fun n => accumTotal_succ H sigma a b d n,
    fun n => accumTotal_bounds hH hs ha hb hd n,
    fun n => accumTotal_mono_steps hH hs ha hb hd n,
    accumTotal_zero H sigma a b d⟩
