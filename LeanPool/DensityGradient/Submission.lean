/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.DensityGradient
meta import LeanPoolLinters.Challenge

/-! # Density-gradient sector and splitting exercises -/

challenge_pair

open LeanPool.DensityGradient

public theorem compFpp_pos_low_challenge : ∀ {y : Rat}, y ≤ 177 → 0 < compFpp y := compFpp_pos_low

public theorem splitting_stable_challenge : ∀ {S0 y d : Rat},
    0 ≤ compFpp y → 2 * compF S0 y ≤ compF S0 (y + d) + compF S0 (y - d) := splitting_stable

public theorem no_common_freq_step_challenge : ∀ {y1 y2 : Rat},
    0 < y1 → y1 ≤ 361 → 0 < y2 → y2 ≤ 361 → c19w y1 ≠ y1 ∧ c19w y2 ≠ y2 := no_common_freq_step

public theorem two_boundaries_challenge : ∀ {S0 rho : Rat},
    rho ≤ S0 → rho ≤ 177 → 0 ≤ compensation S0 rho ∧ 0 < compFpp rho := two_boundaries

public theorem chain_landau_minimizers_challenge :
    ∀ (n : Nat) (rc rho coupling : Rat)
    (field : Fin (n + 1) → Rat), 0 < coupling → (∃ a : Rat, a * a = rho - rc) →
      ((∀ other : Fin (n + 1) → Rat,
          chainLandauEnergy n rc rho coupling field ≤ chainLandauEnergy n rc rho coupling other) ↔
        ∃ a : Rat, a * a = rho - rc ∧ ∀ i, field i = a) :=
  chain_landau_minimizers

public theorem coupled_split_uniform_minimizer_iff_challenge :
    ∀ (S0 y coupling : Rat), 0 < y → y < S0 →
      ((∀ d : Rat, 0 ≤ y + d → y + d ≤ S0 → 0 ≤ y - d → y - d ≤ S0 →
          coupledSplitEnergy S0 y coupling 0 ≤ coupledSplitEnergy S0 y coupling d) ↔
        0 ≤ compFpp y + 4 * coupling) :=
  coupled_split_uniform_minimizer_iff
