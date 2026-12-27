/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.ToomreDiskInterface.Interval

/-! # Toomre disk interface: evolution

A positive dispersion ramp reaches strict stability after finitely many ticks.
At fixed wavenumber, its signed modal drive changes linearly, and the drive
sum is quadratic in the tick count. The separate energy model uses an
independent constant drive. Its energy multiplier is one plus the step
size times that constant, so the energy and its accumulated sum are geometric.
-/

namespace LeanPool.ToomreDiskInterface

public section

/-- Linear ramp after `n` steps. -/
@[expose] def ramp (x0 d : Rat) (n : Nat) : Rat :=
  x0 + n * d

/-- One-step modal energy amplification factor. -/
@[expose] def ampFactor (h drive : Rat) : Rat :=
  1 + h * drive

/-- Modal energy after `n` steps. -/
@[expose] def energyAt
    (h drive E0 : Rat) (n : Nat) : Rat :=
  ampFactor h drive ^ n * E0

/-- Accumulated modal energy over `n` steps,
starting at step zero. -/
@[expose] def accumEnergy
    (h drive E0 : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => accumEnergy h drive E0 n
      + energyAt h drive E0 n

/-- Accumulated linear sequence over `n` steps. -/
@[expose] def accumLinear
    (x0 step : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => accumLinear x0 step n
      + (x0 + n * step)

theorem nat_cast_mono {m n : Nat} (h : m ≤ n) :
    (m : Rat) ≤ n := by
  obtain ⟨t, ht⟩ := Nat.le.dest h
  rw [← ht]
  have hnn := nat_cast_nonneg t
  have e : (((m + t : Nat)) : Rat)
      = (m : Rat) + t := by simp
  rw [e]
  grind

theorem ramp_zero (x0 d : Rat) :
    ramp x0 d 0 = x0 := by
  unfold ramp; grind

theorem ramp_succ (x0 d : Rat) (n : Nat) :
    ramp x0 d (n + 1) = ramp x0 d n + d := by
  unfold ramp
  have e : (((n + 1 : Nat)) : Rat)
      = (n : Rat) + 1 := by simp
  rw [e]; grind

theorem ramp_mono {x0 d : Rat} (hd : 0 ≤ d)
    {m n : Nat} (h : m ≤ n) :
    ramp x0 d m ≤ ramp x0 d n := by
  unfold ramp
  have hcast := nat_cast_mono h
  have hmul := Rat.mul_le_mul_of_nonneg_right
    hcast hd
  grind

theorem ramp_step_mono {x0 d : Rat} (hd : 0 < d)
    (n : Nat) : ramp x0 d n < ramp x0 d (n + 1) := by
  rw [ramp_succ]; grind

theorem ramp_exceeds {x0 d T : Rat} (hd : 0 < d) :
    ∃ n : Nat, T < ramp x0 d n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((T - x0) / d)
  refine ⟨n, ?_⟩
  unfold ramp
  have h := (div_lt_iff_of_pos hd).mp hn
  grind

theorem ramp_eventually_above {x0 d T : Rat}
    (hd : 0 < d) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → T < ramp x0 d n := by
  obtain ⟨N, hN⟩ := ramp_exceeds hd (x0 := x0) (T := T)
  refine ⟨N, fun n hn => ?_⟩
  have hmono := ramp_mono (x0 := x0) (show (0:Rat) ≤ d by grind) hn
  grind

theorem dispSq_ramp_min {K B D0 d : Rat}
    (n : Nat) :
    minOmegaSq K B (ramp D0 d n)
      = K - B * B / (4 * ramp D0 d n) := rfl

theorem dispSq_ramp_peak {B D0 d : Rat}
    (n : Nat) :
    peakK B (ramp D0 d n)
      = B / (2 * ramp D0 d n) := rfl

theorem dispSq_ramp_qSq {K B D0 d : Rat}
    (n : Nat) :
    qSq K B (ramp D0 d n)
      = 4 * K * ramp D0 d n / (B * B) := rfl

theorem dispSq_ramp_crosses_critical
    {K B D0 d : Rat} (hd : 0 < d) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      critDispSq K B < ramp D0 d n := by
  exact ramp_eventually_above hd

theorem dispSq_ramp_eventually_stable
    {K B D0 d : Rat}
    (hK : 0 < K) (hB : 0 < B) (hd : 0 < d) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      1 < qSq K B (ramp D0 d n)
      ∧ ∀ k : Rat, 0 ≤ k →
          0 < omegaSq K B (ramp D0 d n) k := by
  obtain ⟨N, hN⟩ := ramp_eventually_above hd (x0 := D0)
    (T := critDispSq K B)
  refine ⟨N, fun n hn => ?_⟩
  have hcrit := hN n hn
  have hD : 0 < ramp D0 d n := by
    have hc := critDispSq_pos hK hB
    grind
  have hq : 1 < qSq K B (ramp D0 d n) :=
    (qSq_gt_one_iff hK hB hD).mpr hcrit
  exact ⟨hq, (strict_stable_all_iff hK hB hD).mpr hq⟩

theorem dispSq_ramp_peak_below
    {B D0 d eps : Rat}
    (hB : 0 < B) (hd : 0 < d) (heps : 0 < eps) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      peakK B (ramp D0 d n) < eps := by
  obtain ⟨N, hN⟩ := ramp_eventually_above hd (x0 := D0)
    (T := B / (2 * eps))
  refine ⟨N, fun n hn => ?_⟩
  have hgt := hN n hn
  have hD : 0 < ramp D0 d n := by
    have hp : 0 < B / (2 * eps) :=
      div_pos_of_pos_of_pos hB (by grind)
    grind
  unfold peakK
  rw [div_lt_iff_of_pos (by grind : (0:Rat) < 2 * ramp D0 d n)]
  have h := (div_lt_iff_of_pos
    (show (0:Rat) < 2 * eps by grind)).mp hgt
  grind

theorem dispSq_ramp_min_above
    {K B D0 d T : Rat}
    (hB : 0 < B) (hd : 0 < d) (hT : T < K) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      T < minOmegaSq K B (ramp D0 d n) := by
  obtain ⟨N, hN⟩ := ramp_eventually_above hd (x0 := D0)
    (T := B * B / (4 * (K - T)))
  refine ⟨N, fun n hn => ?_⟩
  have hgt := hN n hn
  have hD : 0 < ramp D0 d n := by
    have hp : 0 < B * B / (4 * (K - T)) :=
      div_pos_of_pos_of_pos
        (sq_pos_of_ne (by grind : B ≠ 0)) (by grind)
    grind
  unfold minOmegaSq
  have hfrac : B * B / (4 * ramp D0 d n) < K - T := by
    rw [div_lt_iff_of_pos (by grind)]
    have h := (div_lt_iff_of_pos
      (show (0:Rat) < 4 * (K - T) by grind)).mp hgt
    grind
  grind

theorem omegaSq_mono_of_peak_le
    {K B D k1 k2 : Rat}
    (hD : 0 < D) (h1 : peakK B D ≤ k1)
    (h2 : k1 ≤ k2) :
    omegaSq K B D k1 ≤ omegaSq K B D k2 := by
  rw [omegaSq_complete_square (by grind : D ≠ 0),
    omegaSq_complete_square (by grind : D ≠ 0)]
  have hsq := sq_mono_of_nonneg
    (show (0:Rat) ≤ k1 - peakK B D by grind)
    (show k1 - peakK B D ≤ k2 - peakK B D by grind)
  have hmul := Rat.mul_le_mul_of_nonneg_left hsq
    (show (0:Rat) ≤ D by grind)
  grind

theorem omegaSq_ramp_eventually_above
    {K B D k0 d T : Rat}
    (hB : 0 < B) (hD : 0 < D) (hd : 0 < d) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      T < omegaSq K B D (ramp k0 d n) := by
  obtain ⟨N, hN⟩ := ramp_eventually_above hd (x0 := k0)
    (T := peakK B D + 1
      + (B + (T - K) * (T - K) + 1) / D)
  refine ⟨N, fun n hn => ?_⟩
  have hk := hN n hn
  have hfrac_pos : 0
      < (B + (T - K) * (T - K) + 1) / D := by
    apply div_pos_of_pos_of_pos _ hD
    have hs := sq_nonneg (T - K)
    grind
  have hk1 : 1 < ramp k0 d n := by
    have hp := peakK_pos hB hD
    grind
  have hDk : B + (T - K) * (T - K) + 1
      < D * (ramp k0 d n - peakK B D - 1) := by
    have hgt : (B + (T - K) * (T - K) + 1) / D
        < ramp k0 d n - peakK B D - 1 := by grind
    have h := (div_lt_iff_of_pos hD).mp hgt
    grind
  have hexpand : D * (ramp k0 d n - peakK B D - 1)
      = D * ramp k0 d n - D * peakK B D - D := by
    grind
  rw [hexpand] at hDk
  have hsqgt : T - K
      < (T - K) * (T - K) + 1 := by
    have hs := sq_nonneg (T - K - 1)
    by_cases hx : T - K ≤ 0
    · have hs2 := sq_nonneg (T - K)
      grind
    · grind
  have hgap : T - K < D * ramp k0 d n - B := by
    have hp := peakK_pos hB hD
    have hDpeak : 0 < D * peakK B D :=
      Rat.mul_pos hD hp
    grind
  have hgap_pos : 0 < D * ramp k0 d n - B := by
    have hp := peakK_pos hB hD
    have hDpeak : 0 < D * peakK B D :=
      Rat.mul_pos hD hp
    have hs2 := sq_nonneg (T - K)
    grind
  have hprod : T - K
      < ramp k0 d n * (D * ramp k0 d n - B) := by
    have h := Rat.mul_lt_mul_of_pos_right
      hk1 hgap_pos
    grind
  unfold omegaSq
  grind

theorem energyAt_zero (h drive E0 : Rat) :
    energyAt h drive E0 0 = E0 := by
  unfold energyAt; grind

theorem energyAt_succ (h drive E0 : Rat) (n : Nat) :
    energyAt h drive E0 (n + 1)
      = ampFactor h drive * energyAt h drive E0 n := by
  unfold energyAt
  have e : ampFactor h drive ^ (n + 1)
      = ampFactor h drive ^ n * ampFactor h drive := by
    grind
  rw [e]; grind

theorem energyAt_nonneg {h drive E0 : Rat}
    (hfac : 0 ≤ ampFactor h drive) (hE : 0 ≤ E0)
    (n : Nat) : 0 ≤ energyAt h drive E0 n := by
  unfold energyAt
  exact Rat.mul_nonneg (pow_nonneg_of_nonneg hfac n) hE

theorem energyAt_step_mono {h drive E0 : Rat}
    (hfac : 1 ≤ ampFactor h drive) (hE : 0 ≤ E0)
    (n : Nat) :
    energyAt h drive E0 n
      ≤ energyAt h drive E0 (n + 1) := by
  rw [energyAt_succ]
  have hnn := energyAt_nonneg
    (show (0:Rat) ≤ ampFactor h drive by grind) hE n
  have h := Rat.mul_le_mul_of_nonneg_right hfac hnn
  grind

theorem energyAt_growth_exceeds {h drive E0 T : Rat}
    (hh : 0 < h) (hdrive : 0 < drive)
    (hE : 0 < E0) :
    ∃ n : Nat, T < energyAt h drive E0 n := by
  have hfac : 1 < ampFactor h drive := by
    unfold ampFactor
    have := Rat.mul_pos hh hdrive
    grind
  obtain ⟨n, hn⟩ := exists_pow_mul_gt hfac hE (T := T)
  exact ⟨n, hn⟩

theorem energyAt_decay_below {h drive E0 eps : Rat}
    (hfac0 : 0 ≤ ampFactor h drive)
    (hfac1 : ampFactor h drive < 1)
    (hE : 0 ≤ E0) (heps : 0 < eps) :
    ∃ n : Nat, energyAt h drive E0 n < eps := by
  obtain ⟨n, hn⟩ := exists_pow_mul_lt
    hfac0 hfac1 hE heps
  exact ⟨n, hn⟩

theorem energyAt_marginal (h E0 : Rat) (n : Nat) :
    energyAt h 0 E0 n = E0 := by
  unfold energyAt ampFactor
  rw [show (1 : Rat) + h * 0 = 1 by grind,
    pow_one_base]
  grind

theorem accumEnergy_zero (h drive E0 : Rat) :
    accumEnergy h drive E0 0 = 0 := rfl

theorem accumEnergy_succ (h drive E0 : Rat)
    (n : Nat) :
    accumEnergy h drive E0 (n + 1)
      = accumEnergy h drive E0 n
        + energyAt h drive E0 n := rfl

theorem accumLinear_zero (x0 step : Rat) :
    accumLinear x0 step 0 = 0 := rfl

theorem pow_le_one_of_nonneg_le_one {r : Rat}
    (h0 : 0 ≤ r) (h1 : r ≤ 1) (n : Nat) :
    r ^ n ≤ 1 := by
  induction n with
  | zero => grind
  | succ k ih =>
    have e : r ^ (k + 1) = r ^ k * r := by grind
    rw [e]
    have hnn := pow_nonneg_of_nonneg h0 k
    have h := Rat.mul_le_mul_of_nonneg_left h1 hnn
    grind

theorem accumEnergy_closed_form {h drive E0 : Rat}
    (hfac : ampFactor h drive ≠ 1) (n : Nat) :
    accumEnergy h drive E0 n
      = E0 * (ampFactor h drive ^ n - 1)
        / (ampFactor h drive - 1) := by
  induction n with
  | zero => rw [accumEnergy_zero]; grind
  | succ k ih =>
    rw [accumEnergy_succ, ih]
    unfold energyAt
    have e : ampFactor h drive ^ (k + 1)
        = ampFactor h drive ^ k
          * ampFactor h drive := by grind
    rw [e]
    grind

theorem accumEnergy_unit_factor (h E0 : Rat)
    (n : Nat) :
    accumEnergy h 0 E0 n = n * E0 := by
  induction n with
  | zero => rw [accumEnergy_zero]; grind
  | succ k ih =>
    rw [accumEnergy_succ, ih, energyAt_marginal]
    have e : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    rw [e]; grind

theorem accumEnergy_nonneg {h drive E0 : Rat}
    (hfac : 0 ≤ ampFactor h drive) (hE : 0 ≤ E0)
    (n : Nat) : 0 ≤ accumEnergy h drive E0 n := by
  induction n with
  | zero => rw [accumEnergy_zero]; grind
  | succ k ih =>
    rw [accumEnergy_succ]
    have hterm := energyAt_nonneg hfac hE k
    grind

theorem accumEnergy_ge_count {h drive E0 : Rat}
    (hfac : 1 ≤ ampFactor h drive) (hE : 0 ≤ E0)
    (n : Nat) :
    n * E0 ≤ accumEnergy h drive E0 n := by
  induction n with
  | zero => rw [accumEnergy_zero]; grind
  | succ k ih =>
    rw [accumEnergy_succ]
    have hterm : E0 ≤ energyAt h drive E0 k := by
      unfold energyAt
      have hpow : (1 : Rat) ≤ ampFactor h drive ^ k := by
        have hb := bernoulli
          (show (0:Rat) ≤ ampFactor h drive - 1 by grind) k
        have e : (1 + (ampFactor h drive - 1)) ^ k
            = ampFactor h drive ^ k := by grind
        rw [e] at hb
        have hnn := nat_cast_nonneg k
        have hprod : 0 ≤ (k : Rat)
            * (ampFactor h drive - 1) :=
          Rat.mul_nonneg hnn (by grind)
        grind
      have h := Rat.mul_le_mul_of_nonneg_right hpow hE
      grind
    have e : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    rw [e]
    grind

theorem accumEnergy_le_count {h drive E0 : Rat}
    (hfac0 : 0 ≤ ampFactor h drive)
    (hfac1 : ampFactor h drive ≤ 1) (hE : 0 ≤ E0)
    (n : Nat) :
    accumEnergy h drive E0 n ≤ n * E0 := by
  induction n with
  | zero => rw [accumEnergy_zero]; grind
  | succ k ih =>
    rw [accumEnergy_succ]
    have hterm : energyAt h drive E0 k ≤ E0 := by
      unfold energyAt
      have hpow : ampFactor h drive ^ k ≤ 1 :=
        pow_le_one_of_nonneg_le_one hfac0 hfac1 k
      have h := Rat.mul_le_mul_of_nonneg_right hpow hE
      grind
    have e : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    rw [e]
    grind

theorem accumLinear_closed_form (x0 step : Rat)
    (n : Nat) :
    accumLinear x0 step n
      = n * x0
        + step * ((n : Rat) * ((n : Rat) - 1) / 2) := by
  induction n with
  | zero => rw [accumLinear_zero]; grind
  | succ k ih =>
    have e1 : accumLinear x0 step (k + 1)
        = accumLinear x0 step k
          + (x0 + k * step) := rfl
    rw [e1, ih]
    have e2 : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    rw [e2]
    grind

theorem drive_dispSq_ramp {K B D0 d k : Rat}
    (n : Nat) :
    drive K B (ramp D0 d n) k
      = drive K B D0 k - n * (d * k * k) := by
  unfold drive ramp
  grind

theorem accum_drive_dispSq_ramp
    {K B D0 d k : Rat} (n : Nat) :
    accumLinear (drive K B D0 k) (-(d * k * k)) n
      = n * drive K B D0 k
        - d * k * k
          * ((n : Rat) * ((n : Rat) - 1) / 2) := by
  rw [accumLinear_closed_form]
  grind

/-! ## Evolution mains -/

/-- The dispersion ramp gives a time-dependent drive and eventual stability.
Independently, the energy model at constant positive `drv` grows past any target. -/
theorem evolution_closed_form
    {K B D0 d k0 h drv E0 T : Rat}
    (hK : 0 < K)
    (hB : 0 < B)
    (hd : 0 < d)
    (hh : 0 < h)
    (hdrive : 0 < drv)
    (hE : 0 < E0)
    :
    (∀ n : Nat, ramp D0 d (n + 1)
      = ramp D0 d n + d)
      ∧ (∀ n : Nat, energyAt h drv E0 (n + 1)
          = ampFactor h drv
            * energyAt h drv E0 n)
      ∧ (∃ N : Nat, ∀ n : Nat, N ≤ n →
          1 < qSq K B (ramp D0 d n)
          ∧ ∀ k : Rat, 0 ≤ k →
              0 < omegaSq K B (ramp D0 d n) k)
      ∧ (∃ n : Nat, T < energyAt h drv E0 n)
      ∧ (∀ n : Nat, drive K B (ramp D0 d n) k0
          = drive K B D0 k0 - n * (d * k0 * k0)) := by
  refine ⟨fun n => ramp_succ D0 d n,
    fun n => energyAt_succ h drv E0 n,
    dispSq_ramp_eventually_stable hK hB hd,
    energyAt_growth_exceeds hh hdrive hE,
    fun n => drive_dispSq_ramp n⟩

/-- Geometric accumulation for constant-drive energy and the separate arithmetic
sum of the time-dependent drive along the dispersion ramp. -/
theorem accumulation_bounds
    {K B D0 d k h drv E0 : Rat}
    (hfac : ampFactor h drv ≠ 1)
    (hfac_ge : 1 ≤ ampFactor h drv)
    (hE : 0 ≤ E0)
    (n : Nat)
    :
    accumEnergy h drv E0 n
        = E0 * (ampFactor h drv ^ n - 1)
          / (ampFactor h drv - 1)
      ∧ n * E0 ≤ accumEnergy h drv E0 n
      ∧ 0 ≤ accumEnergy h drv E0 n
      ∧ accumLinear (drive K B D0 k)
            (-(d * k * k)) n
          = n * drive K B D0 k
            - d * k * k
              * ((n : Rat) * ((n : Rat) - 1) / 2) := by
  exact ⟨accumEnergy_closed_form hfac n,
    accumEnergy_ge_count hfac_ge hE n,
    accumEnergy_nonneg (by grind) hE n,
    accum_drive_dispSq_ramp n⟩
