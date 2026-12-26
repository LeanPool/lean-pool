/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.DensityGradient.Stability
meta import LeanPoolLinters.Challenge

/-! # Density-gradient sector and splitting exercises -/

challenge_pair

open LeanPool.DensityGradient

public theorem sectorA_lab_challenge : sectorA 1 = 511 / 1000 := sectorA_lab

public theorem no_constant_mass_challenge : ∀ (r : Field) (i j : Nat),
    r i ≠ r j → ∀ c : Rat, ¬ (r i = c ∧ r j = c) := no_constant_mass

public theorem gradTerm_const_challenge : ∀ (c : Rat) (psi : Spinor),
    gradTerm (constField c) psi = (constField 0, constField 0) := gradTerm_const

public theorem D_stiffness_challenge : ∀ (rho : Field),
    D (fun n => stiffness (rho n)) = fun n => (12 / 361) * D rho n := D_stiffness

public theorem compensation_nonneg_iff_challenge : ∀ {S0 rho : Rat}, 0 ≤ compensation S0 rho ↔ rho ≤ S0 := compensation_nonneg_iff

public theorem compFpp_pos_low_challenge : ∀ {y : Rat}, y ≤ 177 → 0 < compFpp y := compFpp_pos_low

public theorem splitting_stable_challenge : ∀ {S0 y d : Rat},
    0 ≤ compFpp y → 2 * compF S0 y ≤ compF S0 (y + d) + compF S0 (y - d) := splitting_stable

public theorem no_common_freq_step_challenge : ∀ {y1 y2 : Rat},
    0 < y1 → y1 ≤ 361 → 0 < y2 → y2 ≤ 361 → c19w y1 ≠ y1 ∧ c19w y2 ≠ y2 := no_common_freq_step

public theorem two_boundaries_challenge : ∀ {S0 rho : Rat},
    rho ≤ S0 → rho ≤ 177 → 0 ≤ compensation S0 rho ∧ 0 < compFpp rho := two_boundaries
