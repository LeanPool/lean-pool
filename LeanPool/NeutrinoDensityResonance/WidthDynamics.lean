/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.NeutrinoDensityResonance.Evolution

/-!
# Width-dependent population evolution

The candidate dynamics uses the width score itself as the jump fraction for each
step. Widths at or above the threshold rule out overshoot, and an upper bound on
width supplies a positive jump floor and uniform contraction.
-/

namespace LeanPool.NeutrinoDensityResonance

public section

/-- The selected jump fraction at a given interface width. -/
@[expose] def widthJump (D s delta sigma : Rat) : Rat :=
  jumpBound (adiabaticGamma D s sigma delta)

/-- Apply the width-dependent jump at the current step of the supplied profile. -/
@[expose] def widthPopulation (D s delta : Rat) (width : Nat → Rat) (p0 : Rat) :
    Nat → Rat
  | 0 => p0
  | n + 1 => popStep (widthJump D s delta (width n)) (widthPopulation D s delta width p0 n)

/-- Bounded widths above the threshold give a positive floor and a
no-overshoot upper bound on the actual jump fraction. -/
theorem width_jump_bounds {D s delta sigma ceiling : Rat}
    (splitting : 0 < D) (mixing : 0 < s) (change_pos : 0 < delta)
    (threshold : sigmaStar D s delta ≤ sigma) (bounded : sigma ≤ ceiling) :
    0 < widthJump D s delta ceiling ∧
      widthJump D s delta ceiling ≤ widthJump D s delta sigma ∧
      widthJump D s delta sigma ≤ 1 / 2 := by
  have gamma_low := (gamma_ge_one_iff splitting mixing change_pos).mpr threshold
  have gamma_ceiling :=
    (gamma_ge_one_iff splitting mixing change_pos).mpr (Rat.le_trans threshold bounded)
  have gamma_low_nonneg : 0 ≤ adiabaticGamma D s sigma delta := by grind
  unfold widthJump
  refine ⟨jumpBound_pos (by grind), ?_, (jumpBound_le_half_iff gamma_low_nonneg).mpr gamma_low⟩
  by_cases equal : sigma = ceiling
  · rw [equal]
    exact Rat.le_refl
  · have gamma_lt := gamma_mono_sigma splitting mixing change_pos
      (show sigma < ceiling by grind)
    exact Rat.le_of_lt (jumpBound_antitone gamma_low_nonneg gamma_lt)

private theorem width_population_offset_step {D s delta ceiling : Rat} {width : Nat → Rat}
    {p0 : Rat} (splitting : 0 < D) (mixing : 0 < s) (change_pos : 0 < delta)
    (lower : ∀ n, sigmaStar D s delta ≤ width n) (upper : ∀ n, width n ≤ ceiling)
    (n : Nat) :
    absR (widthPopulation D s delta width p0 (n + 1) - 1 / 2) ≤
      (1 - 2 * widthJump D s delta ceiling) * absR (widthPopulation D s delta width p0 n - 1 / 2) := by
  obtain ⟨_, jump_floor, jump_half⟩ := width_jump_bounds splitting mixing change_pos (lower n) (upper n)
  rw [widthPopulation, popStep_offset, absR_mul, absR_of_nonneg (by grind : 0 ≤
    1 - 2 * widthJump D s delta (width n))]
  exact Rat.mul_le_mul_of_nonneg_right (by grind) (absR_nonneg _)

/-- Away from the equal split, every width-constrained step strictly lowers
the population error. -/
theorem width_population_strict_decay {D s delta ceiling p0 : Rat} {width : Nat → Rat}
    (splitting : 0 < D) (mixing : 0 < s) (change_pos : 0 < delta)
    (lower : ∀ n, sigmaStar D s delta ≤ width n) (upper : ∀ n, width n ≤ ceiling)
    (n : Nat) (off_split : widthPopulation D s delta width p0 n ≠ 1 / 2) :
    absR (widthPopulation D s delta width p0 (n + 1) - 1 / 2) <
      absR (widthPopulation D s delta width p0 n - 1 / 2) := by
  have jump_pos := (width_jump_bounds splitting mixing change_pos (lower 0) (upper 0)).1
  have positive : 0 < absR (widthPopulation D s delta width p0 n - 1 / 2) := by
    have nonneg := absR_nonneg (widthPopulation D s delta width p0 n - 1 / 2)
    have nonzero : absR (widthPopulation D s delta width p0 n - 1 / 2) ≠ 0 := by
      intro zero
      have := absR_eq_zero.mp zero
      grind
    grind
  have factor_lt : 1 - 2 * widthJump D s delta ceiling < 1 := by grind
  have strict := (Rat.mul_lt_mul_right positive).mpr factor_lt
  rw [Rat.one_mul] at strict
  have next := width_population_offset_step (p0 := p0) splitting mixing change_pos lower upper n
  grind

/-- The population's distance to the equal split obeys a uniform geometric
bound determined by the ceiling on the interface width. -/
theorem width_population_geometric_decay {D s delta ceiling : Rat} {width : Nat → Rat} (p0 : Rat)
    (splitting : 0 < D) (mixing : 0 < s) (change_pos : 0 < delta)
    (lower : ∀ n, sigmaStar D s delta ≤ width n) (upper : ∀ n, width n ≤ ceiling) (n : Nat) :
    absR (widthPopulation D s delta width p0 n - 1 / 2) ≤
      powR (1 - 2 * widthJump D s delta ceiling) n * absR (p0 - 1 / 2) := by
  have bounds := width_jump_bounds splitting mixing change_pos (lower 0) (upper 0)
  have rate_nonneg : 0 ≤ 1 - 2 * widthJump D s delta ceiling := by grind
  induction n with
  | zero =>
    rw [widthPopulation, powR_zero, Rat.one_mul]
    exact Rat.le_refl
  | succ n ih =>
    have step := width_population_offset_step (p0 := p0) splitting mixing change_pos lower upper n
    rw [powR_succ, Rat.mul_assoc]
    exact Rat.le_trans step (Rat.mul_le_mul_of_nonneg_left ih rate_nonneg)

private theorem popStep_unit_interval {J p : Rat}
    (jump_nonneg : 0 ≤ J) (jump_half : J ≤ 1 / 2)
    (initial_nonneg : 0 ≤ p) (initial_le_one : p ≤ 1) :
    0 ≤ popStep J p ∧ popStep J p ≤ 1 := by
  have factor_nonneg : 0 ≤ 1 - 2 * J := by grind
  have first := Rat.mul_nonneg factor_nonneg initial_nonneg
  have complement := Rat.mul_nonneg factor_nonneg (show 0 ≤ 1 - p by grind)
  rw [popStep_eq]
  grind

/-- The width-dependent trajectory stays in the population interval and
eventually remains within every positive tolerance of the equal split. -/
theorem width_population_physical_convergence {D s delta ceiling p0 : Rat} {width : Nat → Rat}
    (splitting : 0 < D) (mixing : 0 < s) (change_pos : 0 < delta)
    (lower : ∀ n, sigmaStar D s delta ≤ width n) (upper : ∀ n, width n ≤ ceiling)
    (initial_nonneg : 0 ≤ p0) (initial_le_one : p0 ≤ 1) :
    (∀ n, 0 ≤ widthPopulation D s delta width p0 n ∧ widthPopulation D s delta width p0 n ≤ 1) ∧
      (∀ tolerance : Rat, 0 < tolerance → ∃ start : Nat, ∀ n, start ≤ n →
        absR (widthPopulation D s delta width p0 n - 1 / 2) < tolerance) := by
  constructor
  · intro n
    induction n with
    | zero => exact ⟨initial_nonneg, initial_le_one⟩
    | succ n ih =>
      have bounds := width_jump_bounds splitting mixing change_pos (lower n) (upper n)
      exact popStep_unit_interval (by grind) bounds.2.2 ih.1 ih.2
  · intro tolerance tolerance_pos
    let rate := 1 - 2 * widthJump D s delta ceiling
    have bounds := width_jump_bounds splitting mixing change_pos (lower 0) (upper 0)
    have rate_nonneg : 0 ≤ rate := by dsimp [rate]; grind
    have rate_lt_one : rate < 1 := by dsimp [rate]; grind
    obtain ⟨start, enough⟩ := powR_tendsto_zero rate_nonneg rate_lt_one tolerance_pos
    have initial_error : absR (p0 - 1 / 2) ≤ 1 := by
      by_cases above : 0 ≤ p0 - 1 / 2
      · rw [absR_of_nonneg above]
        grind
      · rw [absR_of_nonpos (by grind)]
        grind
    have first := width_population_geometric_decay p0 splitting mixing change_pos lower upper start
    have first_lt : absR (widthPopulation D s delta width p0 start - 1 / 2) < tolerance := by
      have product := Rat.mul_le_mul_of_nonneg_left initial_error (powR_nonneg rate_nonneg start)
      rw [Rat.mul_one] at product
      have bounded := Rat.le_trans first product
      grind
    refine ⟨start, fun n after => ?_⟩
    obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le after
    induction extra with
    | zero => simpa only [Nat.add_zero] using first_lt
    | succ extra ih =>
      rw [Nat.add_succ]
      have next := width_population_offset_step (p0 := p0) splitting mixing change_pos lower upper
        (start + extra)
      have shrinks := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt rate_lt_one)
        (absR_nonneg (widthPopulation D s delta width p0 (start + extra) - 1 / 2))
      rw [Rat.one_mul] at shrinks
      have bounded := Rat.le_trans next shrinks
      grind

end

end LeanPool.NeutrinoDensityResonance
