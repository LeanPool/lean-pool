/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.NeutrinoDensityResonance.Attainment
public import LeanPool.NeutrinoDensityResonance.Basic
public import LeanPool.NeutrinoDensityResonance.Evolution
public import LeanPool.NeutrinoDensityResonance.Regimes

import LeanPool.PreparedStability.Dynamics

/-!
# Width-dependent population dynamics

The model selects half the reciprocal width score as its jump fraction. For a fixed
positive width, this choice gives an exact positive contraction factor. When the width
varies between the adiabatic threshold and a finite ceiling, the jump at that ceiling
controls a uniform geometric error bound. Populations that start in the unit interval
stay there and eventually remain within every positive tolerance of the equal split.

The population and its complement follow PreparedStability's proportional-transfer
relaxation at twice the jump fraction. Section 14.5 of the Particle Data Group's
neutrino review supplies the conventional matter-potential sign and mixing relations.
The width law and jump rule define the candidate population model.
-/

namespace LeanPool.NeutrinoDensityResonance

public section

/-- Admissible jump fraction specified by the width
law: half the jump score. -/
@[expose] def widthJump (D s sigma delta : Rat) : Rat :=
  jumpBound (adiabaticGamma D s sigma delta) / 2

/-- Pair population step on complementary fractions. -/
@[expose] def pairPopStep (J p : Rat) : Rat × Rat :=
  (popStep J p, popStep J (1 - p))

theorem widthJump_pos {D s sigma delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (hsig : 0 < sigma)
    (hdel : 0 < delta) :
    0 < widthJump D s sigma delta := by
  unfold widthJump
  have hg := gamma_pos hD hs hsig hdel
  have hb := jumpBound_pos (show (0 : Rat)
    ≤ adiabaticGamma D s sigma delta by grind)
  grind

theorem widthJump_lt_half {D s sigma delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (hsig : 0 < sigma)
    (hdel : 0 < delta) :
    widthJump D s sigma delta < 1 / 2 := by
  unfold widthJump
  have hg := gamma_pos hD hs hsig hdel
  have hb := jumpBound_lt_one hg
  grind

theorem widthJump_factor {D s sigma delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (hsig : 0 < sigma)
    (hdel : 0 < delta) :
    1 - 2 * widthJump D s sigma delta
      = adiabaticGamma D s sigma delta
        / (1 + adiabaticGamma D s sigma delta) := by
  unfold widthJump jumpBound
  have hg := gamma_pos hD hs hsig hdel
  have hne : (1 : Rat)
      + adiabaticGamma D s sigma delta ≠ 0 := by grind
  grind

theorem widthJump_factor_pos {D s sigma delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (hsig : 0 < sigma)
    (hdel : 0 < delta) :
    0 < 1 - 2 * widthJump D s sigma delta := by
  have h := widthJump_lt_half hD hs hsig hdel
  grind

theorem widthJump_factor_lt_one {D s sigma delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (hsig : 0 < sigma)
    (hdel : 0 < delta) :
    1 - 2 * widthJump D s sigma delta < 1 := by
  have h := widthJump_pos hD hs hsig hdel
  grind

theorem widthJump_antitone_sigma {D s sigma1 sigma2 delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (h1 : 0 < sigma1)
    (hdel : 0 < delta) (h : sigma1 < sigma2) :
    widthJump D s sigma2 delta
      < widthJump D s sigma1 delta := by
  unfold widthJump
  have hb := width_comparison_jump hD hs h1 hdel h
  grind

theorem widthJump_le_quarter_iff {D s sigma delta : Rat}
    (hD : 0 < D) (hs : 0 < s) (hsig : 0 < sigma)
    (hdel : 0 < delta) :
    widthJump D s sigma delta ≤ 1 / 4
      ↔ sigmaStar D s delta ≤ sigma := by
  unfold widthJump
  have hg := gamma_pos hD hs hsig hdel
  have hb : jumpBound (adiabaticGamma D s sigma delta)
        ≤ 1 / 2
      ↔ sigmaStar D s delta ≤ sigma := by
    rw [jumpBound_le_half_iff (by grind : (0 : Rat)
      ≤ adiabaticGamma D s sigma delta)]
    exact gamma_ge_one_iff hD hs hdel
  constructor <;> intro hh
  · exact hb.mp (by grind)
  · have := hb.mpr hh
    grind

theorem popStep_mem_unit {J p : Rat}
    (hJ0 : 0 ≤ J) (hJ1 : J ≤ 1 / 2)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ popStep J p ∧ popStep J p ≤ 1 := by
  rw [popStep_eq]
  have h1 := Rat.mul_nonneg
    (show (0 : Rat) ≤ 1 - 2 * J by grind) hp0
  have h2 := Rat.mul_nonneg
    (show (0 : Rat) ≤ 1 - 2 * J by grind)
    (show (0 : Rat) ≤ 1 - p by grind)
  have h3 : (1 - 2 * J) * p ≤ 1 - 2 * J := by grind
  constructor <;> grind

theorem popIter_mem_unit {J p0 : Rat}
    (hJ0 : 0 ≤ J) (hJ1 : J ≤ 1 / 2)
    (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) (n : Nat) :
    0 ≤ popIter J p0 n ∧ popIter J p0 n ≤ 1 := by
  induction n with
  | zero => exact ⟨hp0, hp1⟩
  | succ k ih =>
    rw [popIter_succ]
    exact popStep_mem_unit hJ0 hJ1 ih.1 ih.2

/-- At twice the jump fraction, the pooled relaxation acts on the complementary pair. -/
theorem pairPopStep_relax (J p : Rat) :
    pairPopStep J p = PreparedStability.relaxStep (2 * J) p (1 - p) := by
  rw [← popStep_relax, pairPopStep, popStep_complement]

theorem pairPopStep_relax_form (J p : Rat) :
    pairPopStep J p
      = (p - (2 * J) * ((p - (1 - p)) / 2),
          (1 - p) + (2 * J) * ((p - (1 - p)) / 2)) :=
  pairPopStep_relax J p

theorem pairPopStep_sum (J p : Rat) :
    (pairPopStep J p).1 + (pairPopStep J p).2 = 1 := by
  rw [pairPopStep_relax, PreparedStability.relaxStep_sum]
  grind

theorem pairPopStep_diff (J p : Rat) :
    (pairPopStep J p).1 - (pairPopStep J p).2
      = (1 - 2 * J) * (p - (1 - p)) := by
  rw [pairPopStep_relax, PreparedStability.relaxStep_diff]

theorem driven_jump_example :
    (1 - 1 / 4 : Rat) / (1 - 2 * (1 / 4)) = 3 / 2 := by
  grind

theorem driven_jump_admissible_iff {p target : Rat}
    (hp : p < 1 / 2) :
    (0 ≤ (target - p) / (1 - 2 * p)
      ∧ (target - p) / (1 - 2 * p) ≤ 1 / 2)
      ↔ p ≤ target ∧ target ≤ 1 / 2 := by
  have hden : (0 : Rat) < 1 - 2 * p := by grind
  constructor
  · rintro ⟨h0, h1⟩
    rw [le_div_of_pos hden] at h0
    rw [div_le_of_pos hden] at h1
    constructor <;> grind
  · rintro ⟨h0, h1⟩
    constructor
    · rw [le_div_of_pos hden]
      grind
    · rw [div_le_of_pos hden]
      grind

theorem density_recovery_needs_coupling :
    matterPotential 0 1 = matterPotential 0 2
      ∧ (1 : Rat) ≠ 2 := by
  unfold matterPotential
  grind

theorem cosM_negative_gap_flips {D c A gap : Rat}
    (hgap : gap < 0) (h : A < resonancePotential D c) :
    cosM D c A gap < 0 := by
  unfold cosM
  have hdet : 0 < detuning D c A :=
    detuning_pos_iff.mpr h
  have hpos : 0 < detuning D c A / (-gap) :=
    div_pos_of_pos_of_pos hdet (by grind)
  have he : detuning D c A / gap
      = -(detuning D c A / (-gap)) := by grind
  rw [he]
  grind

theorem ramp_bracket_overshoot_negative {A0 d : Rat}
    {n : Nat} (h : rampPotential A0 d n < d) :
    rampPotential A0 d (n + 1) < 0 := by
  rw [rampPotential_succ]
  grind

theorem anti_resonates_of_neg_vacuum {D c A : Rat}
    (hvac : D * c = -A) :
    detuning D c (antiPotential A) = 0 := by
  rw [anti_detuning, hvac]
  grind

/-! ## Main results: width dynamics and scope -/

theorem width_constrained_jump_dynamics {D s sigma delta
    p0 eps : Rat}
    (hD : 0 < D) (hs : 0 < s) (hsig : 0 < sigma)
    (hdel : 0 < delta) (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1)
    (hp : p0 ≠ 1 / 2) (heps : 0 < eps) (n : Nat) :
    0 < widthJump D s sigma delta
      ∧ widthJump D s sigma delta < 1 / 2
      ∧ 1 - 2 * widthJump D s sigma delta
        = adiabaticGamma D s sigma delta
          / (1 + adiabaticGamma D s sigma delta)
      ∧ (widthJump D s sigma delta ≤ 1 / 4
        ↔ sigmaStar D s delta ≤ sigma)
      ∧ popIter (widthJump D s sigma delta) p0 n
        = 1 / 2 + (1 - 2 * widthJump D s sigma delta) ^ n
            * (p0 - 1 / 2)
      ∧ popIter (widthJump D s sigma delta) p0 n
          + popIter (widthJump D s sigma delta)
              (1 - p0) n = 1
      ∧ 0 ≤ popIter (widthJump D s sigma delta) p0 n
      ∧ popIter (widthJump D s sigma delta) p0 n ≤ 1
      ∧ (∃ m : Nat,
          Rat.abs (popIter (widthJump D s sigma delta)
            p0 m - 1 / 2) < eps)
      ∧ (∀ m : Nat, 0 < m
          → popIter (widthJump D s sigma delta) p0 m
            ≠ 1 / 2)
      ∧ Rat.abs (popIter (widthJump D s sigma delta)
            p0 (n + 1) - 1 / 2)
          < Rat.abs (popIter (widthJump D s sigma delta)
            p0 n - 1 / 2) := by
  have hJ0 := widthJump_pos hD hs hsig hdel
  have hJ1 := widthJump_lt_half hD hs hsig hdel
  have hmem := popIter_mem_unit (by grind : (0 : Rat)
    ≤ widthJump D s sigma delta) (by grind) hp0 hp1 n
  refine ⟨hJ0, hJ1,
    widthJump_factor hD hs hsig hdel,
    widthJump_le_quarter_iff hD hs hsig hdel,
    popIter_closed _ p0 n,
    popIter_conservation _ p0 n,
    hmem.1, hmem.2,
    survival_tolerance hJ0 hJ1 heps,
    fun m _ => survival_never_exact (n := m) hp (by grind),
    popIter_offset_strict_shrink hJ0 hJ1 hp n⟩

theorem pair_relaxation_identification {D s sigma1 sigma2
    delta p : Rat}
    (hD : 0 < D) (hs : 0 < s) (h1 : 0 < sigma1)
    (hdel : 0 < delta) (hsigma : sigma1 < sigma2) :
    pairPopStep (widthJump D s sigma1 delta) p
        = (p - (2 * widthJump D s sigma1 delta)
              * ((p - (1 - p)) / 2),
            (1 - p) + (2 * widthJump D s sigma1 delta)
              * ((p - (1 - p)) / 2))
      ∧ (pairPopStep (widthJump D s sigma1 delta) p).1
          + (pairPopStep (widthJump D s sigma1 delta)
              p).2 = 1
      ∧ (pairPopStep (widthJump D s sigma1 delta) p).1
          - (pairPopStep (widthJump D s sigma1 delta)
              p).2
        = (1 - 2 * widthJump D s sigma1 delta)
            * (p - (1 - p))
      ∧ widthJump D s sigma2 delta
          < widthJump D s sigma1 delta
      ∧ 1 - 2 * widthJump D s sigma1 delta
          < 1 - 2 * widthJump D s sigma2 delta := by
  have hanti := widthJump_antitone_sigma hD hs h1 hdel
    hsigma
  refine ⟨pairPopStep_relax_form _ p,
    pairPopStep_sum _ p,
    pairPopStep_diff _ p,
    hanti, by grind⟩

theorem physical_input_scope {D c s k A gap p target A0 d
    rho : Rat} {n : Nat}
    (hs : 0 < s)
    (hgap : 0 < gap)
    (hgapSq : gap * gap = gapSq D c s A)
    (hk : k ≠ 0) (hp : p < 1 / 2) :
    0 < s ∧
    A = resonancePotential D c - cosM D c A gap * gap
      ∧ cosM D c A gap * cosM D c A gap
        = cosSqM D c s A
      ∧ (∀ gap' : Rat, gap' < 0
          → A < resonancePotential D c
          → cosM D c A gap' < 0)
      ∧ (matterPotential k rho
            = resonancePotential D c
          → rho = resonanceDensity D c k)
      ∧ matterPotential 0 1 = matterPotential 0 2
      ∧ (1 : Rat) ≠ 2
      ∧ (1 - 1 / 4 : Rat) / (1 - 2 * (1 / 4)) = 3 / 2
      ∧ ¬ (3 / 2 : Rat) ≤ 1 / 2
      ∧ ((0 ≤ (target - p) / (1 - 2 * p)
            ∧ (target - p) / (1 - 2 * p) ≤ 1 / 2)
          ↔ p ≤ target ∧ target ≤ 1 / 2)
      ∧ (rampPotential A0 d n < d
          → rampPotential A0 d (n + 1) < 0)
      ∧ (∀ A' : Rat, 0 < A' → D * c = -A'
          → detuning D c (antiPotential A') = 0)
      ∧ (∀ A' : Rat, 0 < D * c → 0 < A'
          → detuning D c (antiPotential A') ≠ 0) := by
  refine ⟨hs, potential_from_cosM (by grind),
    cosM_sq hgapSq,
    fun gap' hg' hA => cosM_negative_gap_flips hg' hA,
    (density_at_resonance_iff hk).mp,
    density_recovery_needs_coupling.1,
    density_recovery_needs_coupling.2,
    driven_jump_example,
    by grind,
    driven_jump_admissible_iff hp,
    fun h => ramp_bracket_overshoot_negative h,
    fun A' _ hvac => anti_resonates_of_neg_vacuum hvac,
    fun A' hvac hA' => by rw [anti_detuning]; grind⟩
/-- Apply the width-dependent jump at the current step of the supplied profile. -/
@[expose] def widthPopulation (D s delta : Rat) (width : Nat → Rat) (p0 : Rat) :
    Nat → Rat
  | 0 => p0
  | n + 1 => popStep (widthJump D s (width n) delta) (widthPopulation D s delta width p0 n)

/-- Bounded widths above the threshold give a positive floor and a
no-overshoot upper bound on the actual jump fraction. -/
theorem width_jump_bounds {D s delta sigma ceiling : Rat}
    (splitting : 0 < D) (mixing : 0 < s) (change_pos : 0 < delta)
    (threshold : sigmaStar D s delta ≤ sigma) (bounded : sigma ≤ ceiling) :
    0 < widthJump D s ceiling delta ∧
      widthJump D s ceiling delta ≤ widthJump D s sigma delta ∧
      widthJump D s sigma delta ≤ 1 / 4 := by
  have threshold_pos := sigmaStar_pos splitting mixing change_pos
  have sigma_pos : 0 < sigma := by grind
  have ceiling_pos : 0 < ceiling := by grind
  refine ⟨widthJump_pos splitting mixing ceiling_pos change_pos, ?_,
    (widthJump_le_quarter_iff splitting mixing sigma_pos change_pos).mpr threshold⟩
  by_cases equal : sigma = ceiling
  · rw [equal]
    exact Rat.le_refl
  · exact Rat.le_of_lt
      (widthJump_antitone_sigma splitting mixing sigma_pos change_pos (by grind))

private theorem width_population_offset_step {D s delta ceiling : Rat} {width : Nat → Rat}
    {p0 : Rat} (splitting : 0 < D) (mixing : 0 < s) (change_pos : 0 < delta)
    (lower : ∀ n, sigmaStar D s delta ≤ width n) (upper : ∀ n, width n ≤ ceiling)
    (n : Nat) :
    Rat.abs (widthPopulation D s delta width p0 (n + 1) - 1 / 2) ≤
      (1 - 2 * widthJump D s ceiling delta) *
        Rat.abs (widthPopulation D s delta width p0 n - 1 / 2) := by
  obtain ⟨_, jump_floor, jump_quarter⟩ :=
    width_jump_bounds splitting mixing change_pos (lower n) (upper n)
  rw [widthPopulation, popStep_offset, rat_abs_mul, Rat.abs_of_nonneg (by grind : 0 ≤
    1 - 2 * widthJump D s (width n) delta)]
  exact Rat.mul_le_mul_of_nonneg_right (by grind) Rat.abs_nonneg

/-- At a positive width, a step strictly lowers any nonzero population error. -/
theorem width_population_strict_decay {D s delta p0 : Rat} {width : Nat → Rat}
    (splitting : 0 < D) (mixing : 0 < s) (change_pos : 0 < delta)
    (n : Nat) (width_pos : 0 < width n) (off_split : widthPopulation D s delta width p0 n ≠ 1 / 2) :
    Rat.abs (widthPopulation D s delta width p0 (n + 1) - 1 / 2) <
      Rat.abs (widthPopulation D s delta width p0 n - 1 / 2) := by
  have jump_pos := widthJump_pos splitting mixing width_pos change_pos
  have jump_lt := widthJump_lt_half splitting mixing width_pos change_pos
  have error_pos : 0 < Rat.abs (widthPopulation D s delta width p0 n - 1 / 2) :=
    Rat.abs_pos_iff.mpr (by grind)
  have rate_lt : 1 - 2 * widthJump D s (width n) delta < 1 := by grind
  rw [widthPopulation, popStep_offset, rat_abs_mul, Rat.abs_of_nonneg (by grind : 0 ≤
    1 - 2 * widthJump D s (width n) delta)]
  simpa only [Rat.one_mul] using Rat.mul_lt_mul_of_pos_right rate_lt error_pos

/-- The centered population after a varying-width schedule is the initial
offset multiplied by the exact product of the stepwise factors. -/
theorem width_population_offset_product (D s delta : Rat) (width : Nat → Rat) (p0 : Rat) (n : Nat) :
    widthPopulation D s delta width p0 n - 1 / 2 =
      ((List.range n).foldl
        (fun product i => product * (1 - 2 * widthJump D s (width i) delta)) 1) *
        (p0 - 1 / 2) := by
  induction n with
  | zero => simp [widthPopulation]
  | succ n ih =>
    rw [widthPopulation, popStep_offset, ih, List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    grind

/-- The population's distance to the equal split obeys a uniform geometric
bound determined by the ceiling on the interface width. -/
theorem width_population_geometric_decay {D s delta ceiling : Rat} {width : Nat → Rat} (p0 : Rat)
    (splitting : 0 < D) (mixing : 0 < s) (change_pos : 0 < delta)
    (lower : ∀ n, sigmaStar D s delta ≤ width n) (upper : ∀ n, width n ≤ ceiling) (n : Nat) :
    Rat.abs (widthPopulation D s delta width p0 n - 1 / 2) ≤
      (1 - 2 * widthJump D s ceiling delta) ^ n * Rat.abs (p0 - 1 / 2) := by
  have bounds := width_jump_bounds splitting mixing change_pos (lower 0) (upper 0)
  have rate_nonneg : 0 ≤ 1 - 2 * widthJump D s ceiling delta := by grind
  induction n with
  | zero =>
    rw [widthPopulation, Rat.pow_zero, Rat.one_mul]
    exact Rat.le_refl
  | succ n ih =>
    have step := width_population_offset_step (p0 := p0) splitting mixing change_pos lower upper n
    have prior := Rat.mul_le_mul_of_nonneg_left ih rate_nonneg
    rw [Rat.pow_succ, Rat.mul_comm ((1 - 2 * widthJump D s ceiling delta) ^ n)
      (1 - 2 * widthJump D s ceiling delta), Rat.mul_assoc]
    exact Rat.le_trans step prior

/-- The constant schedule at the ceiling attains the uniform error bound. -/
theorem width_population_ceiling_exact {D s delta ceiling : Rat} (p0 : Rat)
    (splitting : 0 < D) (mixing : 0 < s) (change_pos : 0 < delta)
    (threshold : sigmaStar D s delta ≤ ceiling) (n : Nat) :
    Rat.abs (widthPopulation D s delta (fun _ => ceiling) p0 n - 1 / 2) =
      (1 - 2 * widthJump D s ceiling delta) ^ n * Rat.abs (p0 - 1 / 2) := by
  have step_eq : widthPopulation D s delta (fun _ => ceiling) p0 n =
      popIter (widthJump D s ceiling delta) p0 n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [widthPopulation, popIter_succ, ih]
  have quarter := (width_jump_bounds splitting mixing change_pos threshold (Rat.le_refl)).2.2
  rw [step_eq, popIter_abs_offset, Rat.abs_of_nonneg
    (by grind : 0 ≤ 1 - 2 * widthJump D s ceiling delta)]

/-- The width-dependent trajectory stays in the population interval and
eventually remains within every positive tolerance of the equal split. -/
theorem width_population_physical_convergence {D s delta ceiling p0 : Rat} {width : Nat → Rat}
    (splitting : 0 < D) (mixing : 0 < s) (change_pos : 0 < delta)
    (lower : ∀ n, sigmaStar D s delta ≤ width n) (upper : ∀ n, width n ≤ ceiling)
    (initial_nonneg : 0 ≤ p0) (initial_le_one : p0 ≤ 1) :
    (∀ n, 0 ≤ widthPopulation D s delta width p0 n ∧ widthPopulation D s delta width p0 n ≤ 1) ∧
      (∀ tolerance : Rat, 0 < tolerance → ∃ start : Nat, ∀ n, start ≤ n →
        Rat.abs (widthPopulation D s delta width p0 n - 1 / 2) < tolerance) := by
  constructor
  · intro n
    induction n with
    | zero => exact ⟨initial_nonneg, initial_le_one⟩
    | succ n ih =>
      have bounds := width_jump_bounds splitting mixing change_pos (lower n) (upper n)
      exact popStep_mem_unit (by grind) (by grind) ih.1 ih.2
  · intro tolerance tolerance_pos
    let rate := 1 - 2 * widthJump D s ceiling delta
    have bounds := width_jump_bounds splitting mixing change_pos (lower 0) (upper 0)
    have rate_nonneg : 0 ≤ rate := by dsimp [rate]; grind
    have rate_lt_one : rate < 1 := by dsimp [rate]; grind
    obtain ⟨start, enough⟩ := rat_pow_tendsto_zero rate_nonneg rate_lt_one tolerance_pos
    have initial_error : Rat.abs (p0 - 1 / 2) ≤ 1 := by
      by_cases above : 0 ≤ p0 - 1 / 2
      · rw [Rat.abs_of_nonneg above]
        grind
      · rw [Rat.abs_of_nonpos (by grind)]
        grind
    have first := width_population_geometric_decay p0 splitting mixing change_pos lower upper start
    have first_lt : Rat.abs (widthPopulation D s delta width p0 start - 1 / 2) < tolerance := by
      have product := Rat.mul_le_mul_of_nonneg_left initial_error (Rat.pow_nonneg (n := start) rate_nonneg)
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
        (Rat.abs_nonneg (x := widthPopulation D s delta width p0 (start + extra) - 1 / 2))
      rw [Rat.one_mul] at shrinks
      have bounded := Rat.le_trans next shrinks
      grind

end

end LeanPool.NeutrinoDensityResonance
