/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.DensityGradient.Stability

namespace LeanPool.DensityGradient

challenge_pair

theorem sectorA_lab_challenge : ∀ (u : Unit), sectorA 1 = 511/1000 := sorry

theorem no_constant_mass_challenge : ∀ (r : Field) (i j : Nat), r i ≠ r j → ∀ c : Rat, ¬ (r i = c ∧ r j = c) := sorry

theorem compFpp_pos_low_challenge : ∀ (y : Rat), y ≤ 177 → 0 < compFpp y := sorry

theorem splitting_stable_challenge : ∀ (S0 y d : Rat), 0 ≤ compFpp y → 2 * compF S0 y ≤ compF S0 (y+d) + compF S0 (y-d) := sorry

theorem no_common_freq_step_challenge : ∀ (y1 y2 : Rat), 0 < y1 → y1 ≤ 361 → 0 < y2 → y2 ≤ 361 → c19w y1 ≠ y1 ∧ c19w y2 ≠ y2 := sorry

theorem two_boundaries_challenge : ∀ (S0 rho : Rat), rho ≤ S0 → rho ≤ 177 → 0 ≤ compensation S0 rho ∧ 0 < compFpp rho := sorry

end LeanPool.DensityGradient
