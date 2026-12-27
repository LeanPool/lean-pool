/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.ClusterCollisionOffset.Basic

/-! # Evolution: collisionless sector, dragged gas

Specified dynamics, candidate only. The sector
component keeps its declared speed `v` every step.
The gas keeps a declared retention fraction `q` of
its speed each step, starting at declared speed `u`.
Both start at a common declared position, taken as
zero; translation invariance in Basic moves the
origin anywhere. No added numbers: speeds, retention,
and masses are declared inputs, and every closed form
falls out of the step rule.

The physical reading being tested: after core
passage the collisionless component runs ahead while
ram pressure holds the gas back, so separation and
the lensing-gas offset grow in a specific way. Whether
a physical density sector realizes this remains open.
-/

namespace LeanPool.ClusterCollisionOffset

public section

/-- Sector position after `n` steps at declared speed
`v`, from a common start. -/
@[expose] def sectorPos (v : Rat) (n : Nat) : Rat := n * v

/-- Gas speed at step `n`: initial declared speed `u`
times retention `q` applied `n` times. -/
@[expose] def gasVel (u q : Rat) (n : Nat) : Rat := q ^ n * u

/-- Gas position after `n` steps: each step advances
by the current gas speed. -/
@[expose] def gasPos (u q : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => gasPos u q n + gasVel u q n

/-- Separation after `n` steps. -/
@[expose] def sepAt (v u q : Rat) (n : Nat) : Rat :=
  separation (sectorPos v n) (gasPos u q n)

/-- Lensing-gas offset after `n` steps. -/
@[expose] def offsetAt (M m v u q : Rat) (n : Nat) : Rat :=
  offsetGas M m (sectorPos v n) (gasPos u q n)

/-- Sector-lensing offset after `n` steps. -/
@[expose] def offsetSectorAt (M m v u q : Rat) (n : Nat) :
    Rat :=
  offsetSector M m (sectorPos v n) (gasPos u q n)

/-- Lensing centroid after `n` steps. -/
@[expose] def centroidAt (M m v u q : Rat) (n : Nat) : Rat :=
  centroid M m (sectorPos v n) (gasPos u q n)

theorem gasPos_zero (u q : Rat) : gasPos u q 0 = 0 := rfl

theorem gasPos_succ (u q : Rat) (n : Nat) :
    gasPos u q (n + 1) = gasPos u q n + q ^ n * u := rfl

theorem sectorPos_zero (v : Rat) : sectorPos v 0 = 0 := by
  simp [sectorPos]

theorem sectorPos_succ (v : Rat) (n : Nat) :
    sectorPos v (n + 1) = sectorPos v n + v := by
  simp [sectorPos]
  grind

theorem gasVel_zero (u q : Rat) : gasVel u q 0 = u := by
  simp [gasVel]

theorem gasVel_succ (u q : Rat) (n : Nat) :
    gasVel u q (n + 1) = q * gasVel u q n := by
  simp [gasVel]
  have h : q ^ (n + 1) = q ^ n * q := by grind
  rw [h]; grind

theorem sepAt_zero (v u q : Rat) : sepAt v u q 0 = 0 := by
  simp [sepAt, separation, sectorPos, gasPos]
  grind

theorem offsetAt_zero (M m v u q : Rat) :
    offsetAt M m v u q 0 = 0 := by
  simp [offsetAt, offsetGas, centroid, sectorPos, gasPos]
  grind

theorem sepAt_succ (v u q : Rat) (n : Nat) :
    sepAt v u q (n + 1) = sepAt v u q n + (v - q ^ n * u) := by
  simp [sepAt, separation, sectorPos_succ, gasPos_succ]
  grind

theorem sepAt_one (v u q : Rat) : sepAt v u q 1 = v - u := by
  have h := sepAt_succ v u q 0
  simp [sepAt_zero] at h
  grind

/-- Closed form for the dragged gas position: the
geometric sum of retained speeds. -/
theorem gasPos_closed {u q : Rat} (hq : q ≠ 1) :
    ∀ n : Nat, gasPos u q n = u * (1 - q ^ n) / (1 - q)
  | 0 => by simp [gasPos]; grind
  | n + 1 => by
    have ih : gasPos u q n = u * (1 - q ^ n) / (1 - q) :=
      gasPos_closed hq n
    rw [gasPos_succ, ih]
    have h : q ^ (n + 1) = q ^ n * q := by grind
    rw [h]
    grind

theorem gasPos_no_drag (u : Rat) (n : Nat) :
    gasPos u 1 n = n * u := by
  induction n with
  | zero => simp [gasPos]
  | succ k ih =>
    rw [gasPos_succ, ih, powR_one]
    simp
    grind

theorem gasPos_full_drag (u : Rat) :
    ∀ n : Nat, gasPos u 0 (n + 1) = u
  | 0 => by simp [gasPos, gasVel]; grind
  | n + 1 => by
    have ih := gasPos_full_drag u n
    rw [gasPos_succ, ih]
    have hpow : (0 : Rat) ^ (n + 1) = 0 := by
      have h : (0 : Rat) ^ (n + 1) = (0 : Rat) ^ n * 0 := by
        grind
      rw [h]; grind
    rw [hpow]
    grind

theorem sepAt_closed {v u q : Rat} (hq : q ≠ 1) (n : Nat) :
    sepAt v u q n = n * v - u * (1 - q ^ n) / (1 - q) := by
  simp [sepAt, separation, sectorPos, gasPos_closed hq n]

theorem sepAt_no_drag (v u : Rat) (n : Nat) :
    sepAt v u 1 n = n * (v - u) := by
  simp [sepAt, separation, sectorPos, gasPos_no_drag]
  grind

theorem gasVel_nonneg {u q : Rat} (hu : 0 ≤ u) (hq : 0 ≤ q)
    (n : Nat) : 0 ≤ gasVel u q n :=
  Rat.mul_nonneg (powR_nonneg hq n) hu

theorem gasVel_pos {u q : Rat} (hu : 0 < u) (hq : 0 < q)
    (n : Nat) : 0 < gasVel u q n :=
  Rat.mul_pos (powR_pos hq n) hu

theorem gasVel_le_initial {u q : Rat} (hu : 0 ≤ u)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : Nat) :
    gasVel u q n ≤ u := by
  simp [gasVel]
  have hle := powR_le_one hq0 hq1 n
  have hmul := Rat.mul_le_mul_of_nonneg_right hle hu
  grind

theorem gasVel_strictAnti {u q : Rat} (hu : 0 < u)
    (hq0 : 0 < q) (hq1 : q < 1) (n : Nat) :
    gasVel u q (n + 1) < gasVel u q n := by
  simp [gasVel]
  have h := powR_strictAnti_succ hq0 hq1 n
  exact Rat.mul_lt_mul_of_pos_right h hu

theorem gasPos_nonneg {u q : Rat} (hu : 0 ≤ u) (hq : 0 ≤ q) :
    ∀ n : Nat, 0 ≤ gasPos u q n
  | 0 => by simp [gasPos]
  | n + 1 => by
    have ih := gasPos_nonneg hu hq n
    rw [gasPos_succ]
    have hv := gasVel_nonneg hu hq n
    simp [gasVel] at hv
    grind

theorem gasPos_mono {u q : Rat} (hu : 0 ≤ u) (hq : 0 ≤ q)
    (n : Nat) : gasPos u q n ≤ gasPos u q (n + 1) := by
  rw [gasPos_succ]
  have hv := gasVel_nonneg hu hq n
  simp [gasVel] at hv
  grind

/-- The dragged gas never passes its declared stopping
distance `u / (1 - q)`: the whole geometric tail is
bounded, while the sector component is not. -/
theorem gasPos_lt_limit {u q : Rat} (hu : 0 < u)
    (hq0 : 0 < q) (hq1 : q < 1) (n : Nat) :
    gasPos u q n < u / (1 - q) := by
  have hq : q ≠ 1 := by grind
  rw [gasPos_closed hq n]
  have hpos : (0 : Rat) < 1 - q := by grind
  rw [Rat.div_lt_iff hpos]
  have hpow : 0 ≤ q ^ n := powR_nonneg (by grind) n
  have h1 : u * (1 - q ^ n) < u := by
    by_cases hn : n = 0
    · simp [hn]; grind
    · have hpowpos : 0 < q ^ n := by
        by_cases hq0' : q = 0
        · cases n with
          | zero => omega
          | succ k =>
            have hpow : (0 : Rat) ^ (k + 1) = 0 := by
              have h : (0 : Rat) ^ (k + 1)
                  = (0 : Rat) ^ k * 0 := by grind
              rw [h]; grind
            rw [hq0', hpow]
            grind
        · exact powR_pos (by grind) n
      have := Rat.mul_pos hu hpowpos
      grind
  have h2 : u / (1 - q) * (1 - q) = u := by grind
  grind

theorem gasPos_le_limit {u q : Rat} (hu : 0 ≤ u)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (n : Nat) :
    gasPos u q n ≤ u / (1 - q) := by
  by_cases hu0 : u = 0
  · have hq : q ≠ 1 := by grind
    rw [gasPos_closed hq n, hu0]
    simp
  · by_cases hq0' : q = 0
    · rw [hq0']
      cases n with
      | zero => simp [gasPos]; grind
      | succ k =>
        rw [gasPos_full_drag]
        grind
    · have := gasPos_lt_limit (by grind : (0:Rat) < u)
        (by grind) hq1 n
      grind

theorem gas_limit_gap {u q : Rat} (hq : q ≠ 1) (n : Nat) :
    u / (1 - q) - gasPos u q n = u * q ^ n / (1 - q) := by
  rw [gasPos_closed hq n]
  grind

theorem sepAt_lower_bound {v u q : Rat} (hu : 0 ≤ u)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (n : Nat) :
    n * v - u / (1 - q) ≤ sepAt v u q n := by
  have hlim := gasPos_le_limit hu hq0 hq1 n
  simp [sepAt, separation, sectorPos]
  grind

theorem sepAt_upper_bound {v u q : Rat} (hu : 0 ≤ u)
    (hq : 0 ≤ q) (n : Nat) :
    sepAt v u q n ≤ n * v := by
  have hnn := gasPos_nonneg hu hq n
  simp [sepAt, separation, sectorPos]
  grind

theorem offsetAt_eq {M m v u q : Rat} (hsum : M + m ≠ 0)
    (n : Nat) :
    offsetAt M m v u q n
      = massFraction M m * sepAt v u q n := by
  simp [offsetAt, sepAt, offsetGas_eq hsum]

theorem offsetSectorAt_eq {M m v u q : Rat}
    (hsum : M + m ≠ 0) (n : Nat) :
    offsetSectorAt M m v u q n
      = (m / (M + m)) * sepAt v u q n := by
  simp [offsetSectorAt, sepAt, offsetSector_eq hsum]

theorem offsetAt_sum {M m v u q : Rat} (hsum : M + m ≠ 0)
    (n : Nat) :
    offsetAt M m v u q n + offsetSectorAt M m v u q n
      = sepAt v u q n := by
  simp [offsetAt, offsetSectorAt, sepAt,
    offset_sum_eq_separation hsum]

theorem centroidAt_between {M m v u q : Rat}
    (hM : 0 < M) (hm : 0 < m) (n : Nat)
    (hsep : gasPos u q n ≤ sectorPos v n) :
    gasPos u q n ≤ centroidAt M m v u q n
      ∧ centroidAt M m v u q n ≤ sectorPos v n :=
  centroid_between hM hm hsep

/-- Equal starting speeds: separation never decreases
and is nonnegative at every step. The offset can only
grow out of the drag, never appear reversed. -/
theorem sepAt_nonneg_of_equal_start {v q : Rat}
    (hv : 0 ≤ v) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ n : Nat, 0 ≤ sepAt v v q n
  | 0 => by simp [sepAt_zero]
  | n + 1 => by
    have ih := sepAt_nonneg_of_equal_start hv hq0 hq1 n
    rw [sepAt_succ]
    have hle : q ^ n * v ≤ v := by
      have h := gasVel_le_initial hv hq0 hq1 n
      simp [gasVel] at h
      exact h
    grind

theorem sepAt_mono_of_equal_start {v q : Rat}
    (hv : 0 ≤ v) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : Nat) :
    sepAt v v q n ≤ sepAt v v q (n + 1) := by
  rw [sepAt_succ]
  have hle : q ^ n * v ≤ v := by
    have h := gasVel_le_initial hv hq0 hq1 n
    simp [gasVel] at h
    exact h
  grind

theorem sepAt_pos_of_equal_start {v q : Rat}
    (hv : 0 < v) (hq0 : 0 ≤ q) (hq1 : q < 1)
    {n : Nat} (hn : 1 < n) :
    0 < sepAt v v q n := by
  cases n with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ j =>
      have hmono := sepAt_mono_of_equal_start
        (by grind : (0:Rat) ≤ v) hq0 (by grind) (j + 1)
      have hstep := sepAt_succ v v q (j + 1)
      have hbase := sepAt_nonneg_of_equal_start
        (by grind : (0:Rat) ≤ v) hq0 (by grind) (j + 1)
      have hvel : q ^ (j + 1) * v < v := by
        have hlt : q ^ (j + 1) < 1 := by
          by_cases hq0' : q = 0
          · rw [hq0']
            have hpow : (0 : Rat) ^ (j + 1) = 0 := by
              have h : (0 : Rat) ^ (j + 1)
                  = (0 : Rat) ^ j * 0 := by grind
              rw [h]; grind
            rw [hpow]; grind
          · exact powR_lt_one (by grind) hq1 (by omega)
        have hmul := Rat.mul_lt_mul_of_pos_right hlt hv
        grind
      grind

theorem sepAt_increment_sign {v u q : Rat} (n : Nat) :
    (0 < sepAt v u q (n + 1) - sepAt v u q n
        ↔ q ^ n * u < v)
      ∧ (sepAt v u q (n + 1) - sepAt v u q n = 0
        ↔ q ^ n * u = v) := by
  rw [sepAt_succ]
  constructor <;> constructor <;> intro h <;> grind

theorem sepAt_eventually_mono {v u q : Rat}
    (hv : 0 < v) (hu : 0 ≤ u) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      sepAt v u q n < sepAt v u q (n + 1) := by
  by_cases hu0 : u = 0
  · refine ⟨0, fun n _ => ?_⟩
    rw [sepAt_succ, hu0]
    grind
  · by_cases hq0' : q = 0
    · refine ⟨1, fun n hn => ?_⟩
      rw [sepAt_succ, hq0']
      have hpow : (0 : Rat) ^ n = 0 := by
        cases n with
        | zero => omega
        | succ k =>
          have h : (0 : Rat) ^ (k + 1) = (0 : Rat) ^ k * 0 := by
            grind
          rw [h]; grind
      rw [hpow]
      grind
    · obtain ⟨N, hN⟩ := exists_pow_lt (by grind : (0:Rat) < q)
        hq1 (show (0:Rat) < v / u from
          div_pos_of_pos_of_pos hv (by grind))
      refine ⟨N, fun n hn => ?_⟩
      rw [sepAt_succ]
      have hpow_le : q ^ n ≤ q ^ N := by
        obtain ⟨k, hk⟩ : ∃ k, n = N + k := ⟨n - N, by omega⟩
        rw [hk]
        have hsplit : q ^ (N + k) = q ^ N * q ^ k := by
          clear hk hn hN
          induction k with
          | zero => simp
          | succ j ih =>
            have h1 : q ^ (N + (j + 1)) = q ^ (N + j) * q := by
              have he : N + (j + 1) = (N + j) + 1 := by omega
              rw [he]; grind
            rw [h1, ih]
            have h2 : q ^ (j + 1) = q ^ j * q := by grind
            rw [h2]; grind
        rw [hsplit]
        have hle := powR_le_one hq0 (by grind) k
        have hnn := powR_nonneg hq0 N
        have hmul := Rat.mul_le_mul_of_nonneg_left hle hnn
        grind
      have hlt : q ^ n * u < v := by
        have h1 : q ^ n * u ≤ q ^ N * u :=
          Rat.mul_le_mul_of_nonneg_right hpow_le hu
        have h2 : q ^ N * u < v := by
          have h3 : q ^ N < v / u := hN
          rw [Rat.lt_div_iff (by grind : (0:Rat) < u)] at h3
          grind
        grind
      grind

theorem offsetAt_mono_of_equal_start {M m v q : Rat}
    (hM : 0 < M) (hm : 0 < m) (hv : 0 ≤ v)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : Nat) :
    offsetAt M m v v q n ≤ offsetAt M m v v q (n + 1) := by
  have hsum : M + m ≠ 0 := by grind
  rw [offsetAt_eq hsum, offsetAt_eq hsum]
  have hf := massFraction_pos hM hm
  have hmono := sepAt_mono_of_equal_start hv hq0 hq1 n
  exact Rat.mul_le_mul_of_nonneg_left hmono (by grind)

theorem offsetAt_nonneg_of_equal_start {M m v q : Rat}
    (hM : 0 < M) (hm : 0 < m) (hv : 0 ≤ v)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : Nat) :
    0 ≤ offsetAt M m v v q n := by
  have hsum : M + m ≠ 0 := by grind
  rw [offsetAt_eq hsum]
  have hf := massFraction_pos hM hm
  have hs := sepAt_nonneg_of_equal_start hv hq0 hq1 n
  exact Rat.mul_nonneg (by grind) hs

/-- Main: specified evolution closed forms. Sector
runs at declared speed, gas position is the geometric
sum, separation and offset are exact, gas stays below
its stopping distance, and from equal starting speeds
separation is nonnegative and nondecreasing. -/
theorem evolution_closed_forms
    {M m v q : Rat} (hM : 0 < M) (hm : 0 < m)
    (hv : 0 < v) (hq0 : 0 ≤ q) (hq1 : q < 1) (n : Nat) :
    sectorPos v n = n * v
      ∧ gasPos v q n = v * (1 - q ^ n) / (1 - q)
      ∧ sepAt v v q n
        = n * v - v * (1 - q ^ n) / (1 - q)
      ∧ offsetAt M m v v q n
        = massFraction M m * sepAt v v q n
      ∧ gasPos v q n ≤ v / (1 - q)
      ∧ 0 ≤ sepAt v v q n
      ∧ sepAt v v q n ≤ sepAt v v q (n + 1)
      ∧ sepAt v v q 0 = 0
      ∧ offsetAt M m v v q 0 = 0 := by
  have hq : q ≠ 1 := by grind
  have hsum : M + m ≠ 0 := by grind
  exact ⟨rfl, gasPos_closed hq n, sepAt_closed hq n,
    offsetAt_eq hsum n,
    gasPos_le_limit (by grind) hq0 hq1 n,
    sepAt_nonneg_of_equal_start (by grind) hq0 (by grind) n,
    sepAt_mono_of_equal_start (by grind) hq0 (by grind) n,
    sepAt_zero v v q, offsetAt_zero M m v v q⟩

/-- Main: offset evolution. At every step the offset
is the mass fraction of separation, the two offsets
sum to separation, their ratio is the mass ratio
whenever separation is nonzero, and from equal starts
the offset is nonnegative and nondecreasing. -/
theorem offset_evolution
    {M m v q : Rat} (hM : 0 < M) (hm : 0 < m)
    (hv : 0 ≤ v) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : Nat) :
    offsetAt M m v v q n
        = massFraction M m * sepAt v v q n
      ∧ offsetAt M m v v q n + offsetSectorAt M m v v q n
        = sepAt v v q n
      ∧ (sepAt v v q n ≠ 0 →
          offsetAt M m v v q n / offsetSectorAt M m v v q n
            = M / m)
      ∧ 0 ≤ offsetAt M m v v q n
      ∧ offsetAt M m v v q n ≤ offsetAt M m v v q (n + 1) := by
  have hsum : M + m ≠ 0 := by grind
  refine ⟨offsetAt_eq hsum n, offsetAt_sum hsum n, ?_,
    offsetAt_nonneg_of_equal_start hM hm hv hq0 hq1 n,
    offsetAt_mono_of_equal_start hM hm hv hq0 hq1 n⟩
  intro hsep
  simp [offsetAt, offsetSectorAt, sepAt] at hsep ⊢
  exact offset_ratio_eq_mass_ratio hM hm hsep
