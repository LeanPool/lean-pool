/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.CapillaryRiseInterface.Attainment
public import LeanPool.CapillaryRiseInterface.Basic
public import LeanPool.CapillaryRiseInterface.Evolution
public import LeanPool.CapillaryRiseInterface.Interval
public import LeanPool.CapillaryRiseInterface.Regimes

/-! # Capillary rise: degeneracy and kill criteria

No single height, critical-width, or margin
readout across systems returns the width or the
drive, by explicit witness pairs. Kill criteria
are exact: nonpositive rise under positive drive,
demand met past the critical width, recovered
drive mismatch, and disjoint common-width
intervals each kill the candidate with no refit.
Candidate only, declared inputs only, no added
numbers.
-/

namespace LeanPool.CapillaryRiseInterface

public section

theorem height_readout_degeneracy :
    ¬ ∃ f : Rat → Rat, ∀ A sigma : Rat,
      0 < A → 0 < sigma → f (eqHeight A sigma) = sigma := by
  rintro ⟨f, hf⟩
  have h1 := hf 2 2 (by grind) (by grind)
  have h2 := hf 4 4 (by grind) (by grind)
  unfold eqHeight at h1 h2
  grind

theorem crit_readout_degeneracy :
    ¬ ∃ f : Rat → Rat, ∀ A D : Rat,
      0 < A → 0 < D → f (critWidth A D) = A := by
  rintro ⟨f, hf⟩
  have h1 := hf 2 1 (by grind) (by grind)
  have h2 := hf 4 2 (by grind) (by grind)
  unfold critWidth at h1 h2
  grind

theorem margin_readout_degeneracy :
    ¬ ∃ f : Rat → Rat, ∀ A sigma D : Rat,
      0 < A → 0 < sigma → 0 < D →
      f (heightMargin A sigma D) = sigma := by
  rintro ⟨f, hf⟩
  have h1 := hf 2 2 1 (by grind) (by grind) (by grind)
  have h2 := hf 4 4 1 (by grind) (by grind) (by grind)
  unfold heightMargin eqHeight at h1 h2
  grind

theorem height_witness_pair :
    eqHeight 2 2 = eqHeight 4 4 ∧ (2 : Rat) ≠ 4 := by
  unfold eqHeight; constructor <;> grind


theorem crit_witness_pair :
    critWidth 2 1 = critWidth 4 2 ∧ (2 : Rat) ≠ 4 := by
  unfold critWidth; constructor <;> grind

theorem margin_witness_pair :
    heightMargin 2 2 1 = heightMargin 4 4 1 ∧
      (2 : Rat) ≠ 4 := by
  unfold heightMargin eqHeight; constructor <;> grind

theorem no_height_above_demand_past_crit
    {A sigma D : Rat} (_hs : 0 < sigma) (_hD : 0 < D)
    (_h : critWidth A D < sigma) :
    ¬ D < eqHeight A sigma := by
  intro hgt
  have := (demand_lt_height_iff _hs _hD).mp hgt
  grind

/-! ## Main declarations -/

theorem degeneracy_obstruction {A sigma : Rat} (_hA : 0 < A) (_hs : 0 <
sigma) :
    (¬ ∃ f : Rat → Rat, ∀ A' s : Rat, 0 < A' → 0 < s → f (eqHeight A' s)
    = s) ∧ (¬ ∃ f : Rat → Rat, ∀ A' D : Rat, 0 < A' → 0 < D → f
    (critWidth A' D) = A') ∧ (¬ ∃ f : Rat → Rat, ∀ A' s D : Rat, 0 < A'
    → 0 < s → 0 < D → f (heightMargin A' s D) = s) ∧ eqHeight 2 2 =
    eqHeight 4 4 := by
  exact ⟨height_readout_degeneracy, crit_readout_degeneracy, margin_readout_degeneracy,
    height_witness_pair.1⟩

theorem falsification_kill_criteria {A sigma D h lo1 hi1 lo2 hi2 s : Rat}
    (hs : 0 < sigma) (hD : 0 < D) :
    (0 < A → ¬ eqHeight A sigma ≤ 0) ∧
    (critWidth A D < sigma → ¬ D < eqHeight A sigma) ∧
    (sigma < critWidth A D → ¬ eqHeight A sigma < D) ∧
    (recoveredDrive sigma h ≠ A → h ≠ eqHeight A sigma) ∧
    (hi1 < lo2 → ¬ (lo1 ≤ s ∧ s ≤ hi1 ∧ lo2 ≤ s ∧ s ≤ hi2)) ∧
    (A ≤ 0 → ¬ D < eqHeight A sigma) := by
  exact ⟨fun hA h => by have := eqHeight_pos hA hs; grind,
    fun hlt hgt => by have := (demand_lt_height_iff hs hD).mp hgt; grind,
    fun hlt hgt => by have := (height_lt_demand_iff hs hD).mp hgt; grind,
    fun hne heq => hne (by rw [heq]; exact recoveredDrive_eqHeight (ne_zero_of_pos hs)),
    fun hdis => disjoint_no_common_width hdis,
    fun hA h => by have := drive_nonpos_never_meets hA hs hD; grind⟩

theorem capstone_capillary_rise {A sigma D lam h0 : Rat} (_hA : 0 < A)
(_hs : 0 < sigma) (_hD : 0 < D) (_hlt : sigma < critWidth A D) :
    sigma * eqHeight A sigma = A ∧ D < eqHeight A sigma ∧ eqHeight A
    (critWidth A D) = D ∧ (∀ n : Nat, columnAt A sigma lam h0 n -
    eqHeight A sigma = (1 - lam) ^ n * (h0 - eqHeight A sigma)) ∧ (∀ n :
    Nat, 1 ≤ n → columnAt A sigma 1 h0 n = eqHeight A sigma) ∧ eqHeight
    (2 * A) (2 * sigma) = eqHeight A sigma ∧ eqHeight 2 2 = eqHeight 4 4
    := by
  exact ⟨balance_eqHeight (ne_zero_of_pos _hs), (demand_lt_height_iff _hs _hD).mpr _hlt,
    height_at_crit (ne_zero_of_pos _hD) (ne_zero_of_pos _hA),
    fun n => deviation_closed (ne_zero_of_pos _hs) n,
    fun n hn => columnAt_one_lam (ne_zero_of_pos _hs) hn,
    scale_joint_height (by grind) (ne_zero_of_pos _hs), height_witness_pair.1⟩

end

end LeanPool.CapillaryRiseInterface
