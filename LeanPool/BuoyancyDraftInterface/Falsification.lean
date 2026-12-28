/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.BuoyancyDraftInterface.Basic
public import LeanPool.BuoyancyDraftInterface.Interval
public import LeanPool.BuoyancyDraftInterface.Evolution

/-! # Buoyancy draft: degeneracy, kill criteria, capstone

No single draft, mass, or reserve readout across systems returns width,
by explicit witness pairs. Kill criteria are exact, including out-of-
regime readouts; mismatch kills, no refit. The capstone is a
conjunction, stated as such. Candidate only, declared inputs only, no
added numbers.
-/

namespace LeanPool.BuoyancyDraftInterface

public section
theorem witness_mass_eq :
    massPerArea 1 2 2 1 = massPerArea 1 3 2 (1 / 2) := by
  unfold massPerArea; grind

theorem witness_draft_eq :
    draft 1 2 3 2 1 = draft 1 3 3 2 (1 / 2) := by
  unfold draft; rw [witness_mass_eq]

theorem witness_reserve_eq :
    reserve 1 2 3 2 1 = reserve 1 3 3 2 (1 / 2) := by
  unfold reserve; rw [witness_mass_eq]

theorem no_draft_readout :
    ¬ ∃ g : Rat → Rat, ∀ a c f H sigma : Rat,
      0 < a → 0 < c → 0 < f → 0 < H → 0 ≤ sigma →
      sigma ≤ H → g (draft a c f H sigma) = sigma := by
  rintro ⟨g, hg⟩
  have h1 := hg 1 2 3 2 1 (by grind) (by grind) (by grind)
    (by grind) (by grind) (by grind)
  have h2 := hg 1 3 3 2 (1 / 2) (by grind) (by grind)
    (by grind) (by grind) (by grind) (by grind)
  rw [witness_draft_eq] at h1
  grind

theorem no_mass_readout :
    ¬ ∃ g : Rat → Rat, ∀ a c H sigma : Rat,
      0 < a → 0 < c → 0 < H → 0 ≤ sigma → sigma ≤ H →
      g (massPerArea a c H sigma) = sigma := by
  rintro ⟨g, hg⟩
  have h1 := hg 1 2 2 1 (by grind) (by grind) (by grind)
    (by grind) (by grind)
  have h2 := hg 1 3 2 (1 / 2) (by grind) (by grind)
    (by grind) (by grind) (by grind)
  rw [witness_mass_eq] at h1
  grind

theorem no_reserve_readout :
    ¬ ∃ g : Rat → Rat, ∀ a c f H sigma : Rat,
      0 < a → 0 < c → 0 < f → 0 < H → 0 ≤ sigma →
      sigma ≤ H → g (reserve a c f H sigma) = sigma := by
  rintro ⟨g, hg⟩
  have h1 := hg 1 2 3 2 1 (by grind) (by grind) (by grind)
    (by grind) (by grind) (by grind)
  have h2 := hg 1 3 3 2 (1 / 2) (by grind) (by grind)
    (by grind) (by grind) (by grind) (by grind)
  rw [witness_reserve_eq] at h1
  grind

theorem kill_float_past_crit {a c f H sigma : Rat}
    (_hf : 0 < f) (_hca : a < c)
    (_h : critWidth a c f H < sigma) :
    ¬ draft a c f H sigma < H := by
  have := (height_lt_draft_iff _hf _hca).mpr _h
  grind

theorem kill_sink_below_crit {a c f H sigma : Rat}
    (_hf : 0 < f) (_hca : a < c)
    (_h : sigma < critWidth a c f H) :
    ¬ H < draft a c f H sigma := by
  have := (draft_lt_height_iff _hf _hca).mpr _h
  grind

theorem kill_nonpos_draft {a c f H sigma : Rat}
    (_hf : 0 < f) :
    ¬ (0 < massPerArea a c H sigma ∧
      draft a c f H sigma ≤ 0) := by
  rintro ⟨hm, hd⟩
  unfold draft at hd
  have hpos : 0 < massPerArea a c H sigma / f :=
    div_pos_of_pos hm _hf
  grind

theorem kill_disjoint {a c f H sigma lo1 hi1 lo2 hi2 : Rat}
    (_hf : 0 < f) (_hca : a < c) (_hH : 0 < H)
    (_h1 : lo1 ≤ draft a c f H sigma)
    (_h2 : draft a c f H sigma ≤ hi1)
    (_h3 : lo2 ≤ draft a c f H sigma)
    (_h4 : draft a c f H sigma ≤ hi2)
    (_h5 : 0 ≤ sigma) (_h6 : sigma ≤ H) :
    ¬ (widthHi a c f H hi1 < widthLo a c f H lo2) := by
  intro h
  have ha := le_widthHi _hf _hca _h6 _h2
  have hb := widthLo_le _hf _hca _h5 _h3
  grind

theorem kill_reserve_sign {a c f H sigma : Rat}
    (_hf : 0 < f) (_hca : a < c)
    (_h : critWidth a c f H < sigma) :
    ¬ 0 < reserve a c f H sigma := by
  have := reserve_neg_of_crit_lt_sigma _hf _hca _h
  grind

theorem kill_mean_sign {a c f H sigma : Rat}
    (_hf : 0 < f) (_hH : 0 < H) (_hca : a < c)
    (_h : critWidth a c f H < sigma) :
    ¬ meanDensity a c H sigma < f := by
  intro hm
  unfold meanDensity at hm
  rw [Rat.div_lt_iff _hH] at hm
  have hres := reserve_neg_of_crit_lt_sigma _hf _hca _h
  unfold reserve at hres
  grind

/-! ## Main declarations -/

theorem degeneracy_obstruction :
    (¬ ∃ g : Rat → Rat, ∀ a c f H sigma : Rat, 0 < a → 0 < c → 0 < f → 0 < H → 0 ≤ sigma → sigma ≤
      H → g (draft a c f H sigma) = sigma) ∧ (¬ ∃ g : Rat → Rat, ∀ a c H sigma : Rat, 0 < a → 0 <
      c → 0 < H → 0 ≤ sigma → sigma ≤ H → g (massPerArea a c H sigma) = sigma) ∧ (¬ ∃ g : Rat →
      Rat, ∀ a c f H sigma : Rat, 0 < a → 0 < c → 0 < f → 0 < H → 0 ≤ sigma → sigma ≤ H → g
      (reserve a c f H sigma) = sigma) ∧ draft 1 2 3 2 1 = draft 1 3 3 2 (1 / 2) := by
  exact ⟨no_draft_readout, no_mass_readout, no_reserve_readout, witness_draft_eq⟩

theorem falsification_kill_criteria {a c f H sigma : Rat} (_hf : 0 < f) (_hca : a < c) (_hH : 0 <
    H) :
    (critWidth a c f H < sigma → ¬ draft a c f H sigma < H) ∧ (sigma < critWidth a c f H → ¬ H <
      draft a c f H sigma) ∧ ¬ (0 < massPerArea a c H sigma ∧ draft a c f H sigma ≤ 0) ∧
      (widthOfMass a c H (massPerArea a c H sigma) ≠ sigma → False) ∧ (∀ lo1 hi1 lo2 hi2 : Rat,
      lo1 ≤ draft a c f H sigma → draft a c f H sigma ≤ hi1 → lo2 ≤ draft a c f H sigma → draft a
      c f H sigma ≤ hi2 → 0 ≤ sigma → sigma ≤ H → ¬ (widthHi a c f H hi1 < widthLo a c f H lo2))
      := by
  exact ⟨fun h => kill_float_past_crit _hf _hca h, fun h => kill_sink_below_crit _hf _hca h,
    kill_nonpos_draft _hf, fun h => h (widthOfMass_mass (by grind)), fun lo1 hi1 lo2 hi2 h1 h2 h3
    h4 h5 h6 => kill_disjoint _hf _hca _hH h1 h2 h3 h4 h5 h6⟩

theorem capstone_buoyancy_draft {a c f H sigma lam d0 : Rat} (_ha : 0 < a) (_hc : 0 < c) (_hf : 0
    < f) (_hH : 0 < H) (_hs0 : 0 ≤ sigma) (_hsH : sigma ≤ H) (_h1 : a < f) (_h2 : f < c) (_hlt :
    sigma < critWidth a c f H) :
    draft a c f H sigma < H ∧ f * draft a c f H sigma = massPerArea a c H sigma ∧ draft a c f H
      (critWidth a c f H) = H ∧ (∀ n : Nat, draftAt a c f H sigma lam d0 n - draft a c f H sigma =
      (1 - lam) ^ n * (d0 - draft a c f H sigma)) ∧ draftStep a c f H sigma 1 d0 = draft a c f H
      sigma ∧ widthOfMass a c H (massPerArea a c H sigma) = sigma ∧ meanDensity a c H sigma < f ∧
      draft 1 2 3 2 1 = draft 1 3 3 2 (1 / 2) := by
  exact ⟨(draft_lt_height_iff _hf (by grind)).mpr _hlt, balance_draft (ne_zero_of_pos _hf),
    draft_at_crit (ne_zero_of_pos _hf) (by grind), fun n => deviation_closed (ne_zero_of_pos _hf)
    n, draftStep_one (ne_zero_of_pos _hf), widthOfMass_mass (by grind), mean_lt_of_draft_lt _hf
    _hH ((draft_lt_height_iff _hf (by grind)).mpr _hlt), witness_draft_eq⟩
