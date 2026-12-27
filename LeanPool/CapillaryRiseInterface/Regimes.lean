/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.CapillaryRiseInterface.Basic
public import LeanPool.CapillaryRiseInterface.Evolution

/-! # Capillary rise: admissible regimes and scaling

Sign regimes for drive, demand, and width are
characterized exactly, including the zero-width
degeneracy and the out-of-model negative-width
sign, and scaling laws are exact, including joint
drive-width invariance of height and dynamics.
Candidate only, declared inputs only, no added
numbers.
-/

namespace LeanPool.CapillaryRiseInterface

public section

theorem eqHeight_zero_drive {sigma : Rat} (_hs : sigma ≠ 0) :
    eqHeight 0 sigma = 0 := by unfold eqHeight; grind

theorem eqHeight_neg_drive {A sigma : Rat} (_hA : A < 0)
    (_hs : 0 < sigma) : eqHeight A sigma < 0 := by
  unfold eqHeight
  rw [Rat.div_lt_iff _hs]; grind

theorem eqHeight_nonpos_drive {A sigma : Rat} (_hA : A ≤ 0)
    (_hs : 0 < sigma) : eqHeight A sigma ≤ 0 := by
  by_cases hA0 : A = 0
  · rw [hA0, eqHeight_zero_drive (ne_zero_of_pos _hs)]
  · have := eqHeight_neg_drive (show A < 0 by grind) _hs
    grind

theorem demand_nonpos_no_flip {A sigma D : Rat}
    (_hA : 0 < A) (_hs : 0 < sigma) (_hD : D ≤ 0) :
    D < eqHeight A sigma := by
  have := eqHeight_pos _hA _hs; grind

theorem drive_nonpos_never_meets {A sigma D : Rat}
    (_hA : A ≤ 0) (_hs : 0 < sigma) (_hD : 0 < D) :
    eqHeight A sigma < D := by
  have := eqHeight_nonpos_drive _hA _hs; grind

theorem balance_zero_width_no_solution {A h : Rat}
    (_hA : A ≠ 0) : ¬ (0 : Rat) * h = A := by grind

theorem balance_zero_width_zero_drive (h : Rat) :
    (0 : Rat) * h = 0 := by grind

theorem eqHeight_neg_width {A sigma : Rat} (_hA : 0 < A)
    (_hs : sigma < 0) : eqHeight A sigma < 0 := by
  unfold eqHeight
  have h : A / sigma = -(A / (-sigma)) := by grind
  rw [h]
  have := div_pos_of_pos _hA (show (0:Rat) < -sigma by grind)
  grind

theorem scale_joint_height {c A sigma : Rat} (_hc : c ≠ 0)
    (_hs : sigma ≠ 0) :
    eqHeight (c * A) (c * sigma) = eqHeight A sigma := by
  unfold eqHeight; grind

theorem scale_drive_height {c A sigma : Rat} (_hs : sigma ≠ 0) :
    eqHeight (c * A) sigma = c * eqHeight A sigma := by
  unfold eqHeight; grind

theorem scale_width_height {c A sigma : Rat} (_hc : c ≠ 0)
    (_hs : sigma ≠ 0) :
    eqHeight A (c * sigma) = eqHeight A sigma / c := by
  unfold eqHeight; grind

theorem scale_critWidth {c A D : Rat} (_hc : c ≠ 0)
    (_hD : D ≠ 0) :
    critWidth (c * A) D = c * critWidth A D := by
  unfold critWidth; grind

theorem scale_joint_critWidth {c A D : Rat} (_hc : c ≠ 0)
    (_hD : D ≠ 0) :
    critWidth (c * A) (c * D) = critWidth A D := by
  unfold critWidth; grind

theorem scale_joint_step {c A sigma lam h : Rat}
    (_hc : c ≠ 0) (_hs : sigma ≠ 0) :
    columnStep (c * A) (c * sigma) lam h
      = columnStep A sigma lam h := by
  unfold columnStep imbalance; grind

theorem half_width_height {A sigma : Rat} (_hs : sigma ≠ 0) :
    eqHeight A (sigma / 2) = 2 * eqHeight A sigma := by
  unfold eqHeight; grind

theorem double_width_height {A sigma : Rat} (_hs : sigma ≠ 0) :
    eqHeight A (2 * sigma) = eqHeight A sigma / 2 := by
  unfold eqHeight; grind


theorem scale_margin {c A sigma D : Rat} (_hc : c ≠ 0)
    (_hs : sigma ≠ 0) :
    heightMargin (c * A) (c * sigma) D
      = heightMargin A sigma D := by
  unfold heightMargin
  rw [scale_joint_height _hc _hs]

theorem critWidth_half_demand {A D : Rat} (_hD : D ≠ 0) :
    critWidth A (D / 2) = 2 * critWidth A D := by
  unfold critWidth; grind

theorem critWidth_double_demand {A D : Rat} (_hD : D ≠ 0) :
    critWidth A (2 * D) = critWidth A D / 2 := by
  unfold critWidth; grind

theorem eqHeight_sign_iff {A sigma : Rat} (_hs : 0 < sigma) :
    (0 < eqHeight A sigma ↔ 0 < A) ∧
      (eqHeight A sigma < 0 ↔ A < 0) ∧
      (eqHeight A sigma = 0 ↔ A = 0) := by
  unfold eqHeight
  constructor
  · constructor
    · intro h
      rw [Rat.lt_div_iff _hs] at h; grind
    · intro h; exact div_pos_of_pos h _hs
  · constructor
    · constructor
      · intro h
        rw [Rat.div_lt_iff _hs] at h; grind
      · intro h
        rw [Rat.div_lt_iff _hs]; grind
    · constructor
      · intro h; grind
      · intro h; rw [h]; grind

/-! ## Main declarations -/

theorem admissible_regimes {A sigma D h : Rat} (hs : sigma ≠ 0) :
    (0 < A → 0 < sigma → 0 < eqHeight A sigma) ∧
    (A = 0 → eqHeight A sigma = 0) ∧
    (A < 0 → 0 < sigma → eqHeight A sigma < 0) ∧
    (0 < D → A ≤ 0 → 0 < sigma → eqHeight A sigma < D) ∧
    (0 < A → 0 < sigma → D ≤ 0 → D < eqHeight A sigma) ∧
    (A ≠ 0 → ¬ (0 : Rat) * h = A) ∧ ((0 : Rat) * h = 0) ∧
    (sigma < 0 → 0 < A → eqHeight A sigma < 0) := by
  exact ⟨fun hA hσ => eqHeight_pos hA hσ,
    fun hA => by rw [hA]; exact eqHeight_zero_drive hs,
    fun hA hσ => eqHeight_neg_drive hA hσ,
    fun hD hA hσ => drive_nonpos_never_meets hA hσ hD,
    fun hA hσ hD => demand_nonpos_no_flip hA hσ hD,
    fun hA => balance_zero_width_no_solution hA,
    balance_zero_width_zero_drive h, fun hσ hA => eqHeight_neg_width hA hσ⟩

theorem scaling_regimes {c A sigma D lam h : Rat} (_hc : c ≠ 0) (_hs :
sigma ≠ 0) (_hD : D ≠ 0) :
    eqHeight (c * A) (c * sigma) = eqHeight A sigma ∧ eqHeight (c * A)
    sigma = c * eqHeight A sigma ∧ eqHeight A (c * sigma) = eqHeight A
    sigma / c ∧ critWidth (c * A) D = c * critWidth A D ∧ critWidth (c *
    A) (c * D) = critWidth A D ∧ columnStep (c * A) (c * sigma) lam h =
    columnStep A sigma lam h ∧ eqHeight A (sigma / 2) = 2 * eqHeight A
    sigma ∧ eqHeight A (2 * sigma) = eqHeight A sigma / 2 := by
  exact ⟨scale_joint_height _hc _hs, scale_drive_height _hs, scale_width_height _hc _hs,
    scale_critWidth _hc _hD, scale_joint_critWidth _hc _hD, scale_joint_step _hc _hs,
    half_width_height _hs, double_width_height _hs⟩

end

end LeanPool.CapillaryRiseInterface
