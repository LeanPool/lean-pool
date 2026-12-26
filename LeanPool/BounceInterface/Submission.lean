/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.BounceInterface.C19
public import LeanPool.BounceInterface.ColdFront
public import LeanPool.BounceInterface.Lattice
public import LeanPool.BounceInterface.Predictions
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

open LeanPool.BounceInterface

challenge_pair

public theorem matching_unique_challenge :
    ∀ (z1 z2 : Rat), z1 ≠ 0 → z2 ≠ 0 → z2 + z1 ≠ 0 → ∀ (r t : Rat),
      Matching z1 z2 r t → r = reflect z1 z2 ∧ t = transmit z1 z2 :=
  matching_unique

public theorem energy_conservation_challenge :
    ∀ (z1 z2 : Rat), z2 ≠ 0 → z2 + z1 ≠ 0 →
      reflectedEnergy z1 z2 + transmittedEnergy z1 z2 = 1 :=
  energy_conservation

public theorem reflect_swap_challenge :
    ∀ (z1 z2 : Rat), z2 + z1 ≠ 0 → reflect z2 z1 = -reflect z1 z2 :=
  reflect_swap

public theorem slab_zero_thickness_challenge :
    ∀ (z1 z2 z3 r a b t : Rat), z1 ≠ 0 → z2 ≠ 0 → z3 ≠ 0 → z3 + z1 ≠ 0 →
      SlabMatching z1 z2 z3 r a b t → r = reflect z1 z3 ∧ t = transmit z1 z3 :=
  slab_zero_thickness

public theorem series_energy_conservation_challenge :
    ∀ (e1 e2 : Rat), 1 - e1 * e2 ≠ 0 →
      seriesReflectedEnergy e1 e2 + seriesTransmittedEnergy e1 e2 = 1 :=
  series_energy_conservation

public theorem rFromZRatio_lipschitz_challenge :
    ∀ (a b m : Rat), 0 < m → m ≤ a → m ≤ b →
      -(2 * (b - a) / (m + 1) ^ 2) ≤ rFromZRatio b - rFromZRatio a ∧
        rFromZRatio b - rFromZRatio a ≤ 2 * (b - a) / (m + 1) ^ 2 ∨
      -(2 * (a - b) / (m + 1) ^ 2) ≤ rFromZRatio b - rFromZRatio a ∧
        rFromZRatio b - rFromZRatio a ≤ 2 * (a - b) / (m + 1) ^ 2 :=
  rFromZRatio_lipschitz

public theorem telescoping_challenge : ∀ (f : Nat → Rat) (n : Nat), sumDiff f n = f n - f 0 :=
  telescoping

public theorem step_bounce_eq_reflect_challenge :
    ∀ (zLight zDense r t : Rat), zLight ≠ 0 → zDense ≠ 0 → zDense + zLight ≠ 0 →
      Matching zLight zDense r t → r = bounce zDense zLight ∧ t = transmit zLight zDense :=
  step_bounce_eq_reflect

public theorem prediction_contrast_390_challenge :
    327 / 1000 < realRFromZRatio (Real.sqrt (39 / 10)) ∧
      realRFromZRatio (Real.sqrt (39 / 10)) < 329 / 1000 :=
  prediction_contrast_390

public theorem prediction_a3667_challenge :
    479 / 1000 < realRFromZRatio ((39 / 10) * Real.sqrt (41 / 77)) ∧
      realRFromZRatio ((39 / 10) * Real.sqrt (41 / 77)) < 481 / 1000 :=
  prediction_a3667

public theorem preparedStep_board_challenge :
    ∀ (P : PreparedStep) (s : Rat), s ≠ 0 → s + 1 ≠ 0 → s ^ 2 = P.rho2 / P.rho1 →
      ((1 + rFromZRatio s) / (1 - rFromZRatio s)) ^ 2 = P.rho2 / P.rho1 :=
  PreparedStep.board

public theorem a3667_sign_stable_challenge :
    0 < rFromZRatio (351 / 100 * (69 / 100)) :=
  a3667_sign_stable

public theorem rxcj0352_sign_not_determined_challenge :
    rFromZRatio (1233 / 1000 * (724 / 1000)) < 0 ∧
      0 < rFromZRatio (1507 / 1000 * (801 / 1000)) :=
  rxcj0352_sign_not_determined
