/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.BounceInterface.Predictions

namespace LeanPool.BounceInterface

challenge_pair

theorem matching_unique_challenge : ∀ (z1 z2 : Rat), z1 ≠ 0 → z2 ≠ 0 → z2 + z1 ≠ 0 → ∀ (r t : Rat), Matching z1 z2 r t → r = reflect z1 z2 ∧ t = transmit z1 z2 := matching_unique

theorem energy_conservation_challenge : ∀ (z1 z2 : Rat), z2 ≠ 0 → z2 + z1 ≠ 0 → reflectedEnergy z1 z2 + transmittedEnergy z1 z2 = 1 := energy_conservation

theorem reflect_swap_challenge : ∀ (z1 z2 : Rat), z2 + z1 ≠ 0 → reflect z2 z1 = -reflect z1 z2 := reflect_swap

theorem slab_zero_thickness_challenge : ∀ (z1 z2 z3 r a b t : Rat), z1 ≠ 0 → z2 ≠ 0 → z3 ≠ 0 → z3 + z1 ≠ 0 → SlabMatching z1 z2 z3 r a b t → r = reflect z1 z3 ∧ t = transmit z1 z3 := slab_zero_thickness

theorem series_energy_conservation_challenge : ∀ (e1 e2 : Rat), 1 - e1 * e2 ≠ 0 → seriesReflectedEnergy e1 e2 + seriesTransmittedEnergy e1 e2 = 1 := series_energy_conservation

theorem rFromZRatio_lipschitz_challenge : ∀ (a b m : Rat), 0 < m → m ≤ a → m ≤ b → - (2 * (b - a) / (m + 1) ^ 2) ≤ rFromZRatio b - rFromZRatio a ∧ rFromZRatio b - rFromZRatio a ≤ 2 * (b - a) / (m + 1) ^ 2 := rFromZRatio_lipschitz

theorem telescoping_challenge : ∀ (f : Nat → Rat) (n : Nat), sumDiff f n = f n - f 0 := telescoping

theorem step_bounce_eq_reflect_challenge : ∀ (zLight zDense r t : Rat), zLight ≠ 0 → zDense ≠ 0 → zDense + zLight ≠ 0 → Matching zLight zDense r t → r = bounce zDense zLight ∧ t = transmit zLight zDense := step_bounce_eq_reflect

theorem prediction_contrast_390_challenge : ∀ (s : Rat), 0 < s → s ^ 2 = 39 / 10 → 327 / 1000 < rFromZRatio s ∧ rFromZRatio s < 329 / 1000 := prediction_contrast_390

theorem prediction_a3667_challenge : ∀ (q : Rat), 0 < q → q ^ 2 = 41 / 77 → 479 / 1000 < rFromZRatio (zRatioTemp (39 / 10) q) ∧ rFromZRatio (zRatioTemp (39 / 10) q) < 481 / 1000 := prediction_a3667

end LeanPool.BounceInterface
