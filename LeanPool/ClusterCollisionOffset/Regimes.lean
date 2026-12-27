/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.ClusterCollisionOffset.Attainment

/-! # Regimes: mass dominance, drag, speed

Exact regime boundaries. Which component the lensing
centroid sits nearer is decided by the mass comparison
alone. Retention `q = 1` is no drag, `q = 0` is full
drag, and between them the gas stopping distance is
finite. Speed comparison decides the early separation
sign, while drag decides the late sign. Candidate
only; no added numbers.
-/

namespace LeanPool.ClusterCollisionOffset

public section

theorem centroid_nearer_sector_iff {M m xc xg : Rat}
    (hM : 0 < M) (hm : 0 < m) (hsep : xg < xc) :
    offsetSector M m xc xg < offsetGas M m xc xg ↔ m < M := by
  have hs : 0 < separation xc xg := by
    simp [separation]; grind
  exact offsetGas_gt_offsetSector_iff hM hm hs

theorem centroid_nearer_gas_iff {M m xc xg : Rat}
    (hM : 0 < M) (hm : 0 < m) (hsep : xg < xc) :
    offsetGas M m xc xg < offsetSector M m xc xg ↔ M < m := by
  have hsum : M + m ≠ 0 := by grind
  have hs : 0 < separation xc xg := by
    simp [separation]; grind
  rw [offsetGas_eq hsum, offsetSector_eq hsum]
  constructor
  · intro h
    by_cases hc : M < m
    · exact hc
    · exfalso
      have hpos : (0 : Rat) < M + m := by grind
      have hfrac : m / (M + m) ≤ massFraction M m := by
        simp [massFraction]
        apply div_le_div_of_cross hpos hpos
        have h1 : m * (M + m) ≤ M * (M + m) :=
          Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
        grind
      have hmul := Rat.mul_le_mul_of_nonneg_right hfrac
        (by grind : (0 : Rat) ≤ separation xc xg)
      grind
  · intro h
    have hpos : (0 : Rat) < M + m := by grind
    have hfrac : massFraction M m < m / (M + m) := by
      simp [massFraction]
      apply div_lt_div_of_cross_lt hpos hpos
      have h1 : M * (M + m) < m * (M + m) :=
        Rat.mul_lt_mul_of_pos_right h hpos
      grind
    exact Rat.mul_lt_mul_of_pos_right hfrac hs

theorem centroid_equidistant_iff {M m xc xg : Rat}
    (hM : 0 < M) (hm : 0 < m) (hsep : xg < xc) :
    offsetGas M m xc xg = offsetSector M m xc xg ↔ M = m := by
  constructor
  · intro h
    by_cases hc : M = m
    · exact hc
    · exfalso
      by_cases hlt : M < m
      · have := (centroid_nearer_gas_iff hM hm hsep).mpr hlt
        grind
      · have hgt : m < M := by grind
        have := (centroid_nearer_sector_iff hM hm hsep).mpr hgt
        grind
  · intro h
    rw [h]
    exact (equal_masses_midpoint hm).2.1.trans
      (equal_masses_midpoint hm).2.2.symm

theorem massFraction_gt_half_iff {M m : Rat}
    (_hM : 0 < M) (_hm : 0 < m) :
    1 / 2 < massFraction M m ↔ m < M := by
  simp [massFraction]
  constructor
  · intro h
    rw [Rat.lt_div_iff (by grind : (0:Rat) < M + m)] at h
    grind
  · intro h
    rw [Rat.lt_div_iff (by grind : (0:Rat) < M + m)]
    grind

theorem massFraction_eq_half_iff {M m : Rat}
    (_hM : 0 < M) (_hm : 0 < m) :
    massFraction M m = 1 / 2 ↔ M = m := by
  simp [massFraction]
  constructor
  · intro h
    have hsum : M + m ≠ 0 := by grind
    grind
  · intro h
    rw [h]
    grind

theorem offsetAt_gt_sectorAt_iff {M m v q : Rat}
    (hM : 0 < M) (hm : 0 < m) (hv : 0 < v)
    (hq0 : 0 ≤ q) (hq1 : q < 1) {n : Nat} (hn : 1 < n) :
    offsetSectorAt M m v v q n < offsetAt M m v v q n
      ↔ m < M := by
  have hs : 0 < sepAt v v q n :=
    sepAt_pos_of_equal_start hv hq0 hq1 hn
  have hsum : M + m ≠ 0 := by grind
  rw [offsetAt_eq hsum, offsetSectorAt_eq hsum]
  constructor
  · intro h
    by_cases hc : m < M
    · exact hc
    · exfalso
      have hpos : (0 : Rat) < M + m := by grind
      have hfrac : massFraction M m ≤ m / (M + m) := by
        simp [massFraction]
        apply div_le_div_of_cross hpos hpos
        have h1 : M * (M + m) ≤ m * (M + m) :=
          Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
        grind
      have hmul := Rat.mul_le_mul_of_nonneg_right hfrac
        (by grind : (0 : Rat) ≤ sepAt v v q n)
      grind
  · intro h
    have hpos : (0 : Rat) < M + m := by grind
    have hfrac : m / (M + m) < massFraction M m := by
      simp [massFraction]
      apply div_lt_div_of_cross_lt hpos hpos
      have h1 : m * (M + m) < M * (M + m) :=
        Rat.mul_lt_mul_of_pos_right h hpos
      grind
    exact Rat.mul_lt_mul_of_pos_right hfrac hs

theorem no_drag_sepAt (v u : Rat) (n : Nat) :
    sepAt v u 1 n = n * (v - u) :=
  sepAt_no_drag v u n

theorem no_drag_equal_speed (v : Rat) (n : Nat) :
    sepAt v v 1 n = 0 := by
  rw [sepAt_no_drag]
  grind

theorem full_drag_sepAt {v u : Rat} (n : Nat) :
    sepAt v u 0 (n + 1) = (n + 1 : Nat) * v - u := by
  simp [sepAt, separation, sectorPos, gasPos_full_drag]

theorem full_drag_gas_stopped (u : Rat) (n : Nat) :
    gasVel u 0 (n + 1) = 0 := by
  simp [gasVel]
  have h : (0 : Rat) ^ (n + 1) = (0 : Rat) ^ n * 0 := by grind
  rw [h]; grind

theorem drag_stopping_distance_mono {u q₁ q₂ : Rat}
    (hu : 0 < u) (h1 : q₁ < 1) (h2 : q₂ < 1)
    (hq : q₁ < q₂) :
    u / (1 - q₁) < u / (1 - q₂) := by
  apply div_lt_div_of_cross_lt (by grind) (by grind)
  have hmul := Rat.mul_lt_mul_of_pos_left
    (show (1 : Rat) - q₂ < 1 - q₁ by grind) hu
  grind

theorem powR_mono_base {q₁ q₂ : Rat} (hq : q₁ ≤ q₂)
    (hq0 : 0 ≤ q₁) : ∀ n : Nat, q₁ ^ n ≤ q₂ ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := powR_mono_base hq hq0 n
    have h1 : q₁ ^ (n + 1) = q₁ ^ n * q₁ := by grind
    have h2 : q₂ ^ (n + 1) = q₂ ^ n * q₂ := by grind
    rw [h1, h2]
    have hnn1 := powR_nonneg hq0 n
    have hmul1 := Rat.mul_le_mul_of_nonneg_right ih
      (by grind : (0:Rat) ≤ q₂)
    have hmul2 := Rat.mul_le_mul_of_nonneg_left hq hnn1
    grind

theorem drag_gasPos_mono_retention {u q₁ q₂ : Rat}
    (hu : 0 ≤ u) (hq : q₁ ≤ q₂) (hq0 : 0 ≤ q₁) :
    ∀ n : Nat, gasPos u q₁ n ≤ gasPos u q₂ n
  | 0 => by simp [gasPos]
  | n + 1 => by
    have ih := drag_gasPos_mono_retention hu hq hq0 n
    rw [gasPos_succ, gasPos_succ]
    have hpow : q₁ ^ n ≤ q₂ ^ n := powR_mono_base hq hq0 n
    have hmul := Rat.mul_le_mul_of_nonneg_right hpow hu
    grind

theorem sepAt_anti_retention {v u q₁ q₂ : Rat}
    (hu : 0 ≤ u) (hq : q₁ ≤ q₂) (hq0 : 0 ≤ q₁) (n : Nat) :
    sepAt v u q₂ n ≤ sepAt v u q₁ n := by
  have h := drag_gasPos_mono_retention hu hq hq0 n
  simp [sepAt, separation] at *
  grind

theorem early_sepAt_sign {v u q : Rat} :
    (0 < sepAt v u q 1 ↔ u < v)
      ∧ (sepAt v u q 1 = 0 ↔ u = v)
      ∧ (sepAt v u q 1 < 0 ↔ v < u) := by
  rw [sepAt_one]
  refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h <;> grind

theorem late_sepAt_positive {v u q : Rat}
    (hv : 0 < v) (hu : 0 ≤ u) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ n : Nat, 0 < sepAt v u q n :=
  sepAt_exceeds_target hv hu hq0 hq1 0

theorem sector_stationary_sepAt_bounded {u q : Rat}
    (hu : 0 ≤ u) (hq0 : 0 ≤ q) (n : Nat) :
    sepAt 0 u q n ≤ 0 := by
  have hnn := gasPos_nonneg hu hq0 n
  simp [sepAt, separation, sectorPos]
  grind

theorem gas_stationary_sepAt {v : Rat} (q : Rat) (n : Nat) :
    sepAt v 0 q n = n * v := by
  have hq : q ≠ 1 ∨ q = 1 := by
    by_cases h : q = 1
    · exact Or.inr h
    · exact Or.inl h
  rcases hq with h | h
  · rw [sepAt_closed h]
    simp
    grind
  · rw [h, sepAt_no_drag]
    grind

theorem equal_speed_no_drag_no_offset {M m v : Rat}
    (hM : 0 < M) (hm : 0 < m) (n : Nat) :
    offsetAt M m v v 1 n = 0 := by
  have hsum : M + m ≠ 0 := by grind
  rw [offsetAt_eq hsum, no_drag_equal_speed]
  grind

theorem equal_speed_drag_offset_pos {M m v q : Rat}
    (hM : 0 < M) (hm : 0 < m) (hv : 0 < v)
    (hq0 : 0 ≤ q) (hq1 : q < 1) {n : Nat} (hn : 1 < n) :
    0 < offsetAt M m v v q n := by
  have hsum : M + m ≠ 0 := by grind
  rw [offsetAt_eq hsum]
  exact Rat.mul_pos (massFraction_pos hM hm)
    (sepAt_pos_of_equal_start hv hq0 hq1 hn)

/-- Main: mass dominance regimes. The lensing centroid
sits nearer the sector component exactly when sector
mass exceeds gas mass, nearer the gas exactly when gas
mass exceeds sector mass, and equidistant exactly at
equal masses; the mass fraction crosses one half at
the same boundary. -/
theorem mass_dominance_regimes
    {M m xc xg : Rat} (hM : 0 < M) (hm : 0 < m)
    (hsep : xg < xc) :
    (offsetSector M m xc xg < offsetGas M m xc xg ↔ m < M)
      ∧ (offsetGas M m xc xg < offsetSector M m xc xg
          ↔ M < m)
      ∧ (offsetGas M m xc xg = offsetSector M m xc xg
          ↔ M = m)
      ∧ (1 / 2 < massFraction M m ↔ m < M)
      ∧ (massFraction M m = 1 / 2 ↔ M = m) :=
  ⟨centroid_nearer_sector_iff hM hm hsep,
    centroid_nearer_gas_iff hM hm hsep,
    centroid_equidistant_iff hM hm hsep,
    massFraction_gt_half_iff hM hm,
    massFraction_eq_half_iff hM hm⟩

/-- Main: drag regimes. No drag gives linear separation
in the speed difference and no offset at equal speeds;
full drag stops the gas after one step; partial drag
bounds the gas by a stopping distance that grows with
retention, and stronger drag never reduces separation. -/
theorem drag_regimes
    {M m v u q : Rat} (hM : 0 < M) (hm : 0 < m)
    (hu : 0 < u) (hq0 : 0 ≤ q) (hq1 : q < 1) (n : Nat) :
    sepAt v u 1 n = n * (v - u)
      ∧ offsetAt M m v v 1 n = 0
      ∧ gasVel u 0 (n + 1) = 0
      ∧ gasPos u q n ≤ u / (1 - q)
      ∧ (∀ q₂ : Rat, q < q₂ → q₂ < 1 →
          u / (1 - q) < u / (1 - q₂))
      ∧ sepAt v u q n ≤ sepAt v u 0 n := by
  refine ⟨sepAt_no_drag v u n, equal_speed_no_drag_no_offset hM hm n,
    full_drag_gas_stopped u n,
    gasPos_le_limit (by grind) hq0 hq1 n,
    fun q₂ hq hq₂ => drag_stopping_distance_mono hu hq1 hq₂ hq, ?_⟩
  exact sepAt_anti_retention (by grind) hq0 (by grind) n

/-- Main: speed regimes. Early separation sign is the
speed comparison; with any drag below full retention
and positive sector speed, late separation is positive
regardless of the starting gas speed; a stationary
sector never separates ahead. -/
theorem speed_regimes
    {v u q : Rat} (hv : 0 < v) (hu : 0 ≤ u)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (n : Nat) :
    (0 < sepAt v u q 1 ↔ u < v)
      ∧ (∃ k : Nat, 0 < sepAt v u q k)
      ∧ sepAt 0 u q n ≤ 0
      ∧ sepAt v 0 q n = n * v :=
  ⟨early_sepAt_sign.1, late_sepAt_positive hv hu hq0 hq1,
    sector_stationary_sepAt_bounded hu hq0 n,
    gas_stationary_sepAt q n⟩

/-- Main: eventual separation growth. Past some step,
separation strictly increases every step, because the
dragged gas speed falls below the sector speed and
stays there. -/
theorem eventual_separation_growth
    {v u q : Rat} (hv : 0 < v) (hu : 0 ≤ u)
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      sepAt v u q n < sepAt v u q (n + 1) :=
  sepAt_eventually_mono hv hu hq0 hq1
