/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DiffusionWidthInterface.Basic
public import LeanPool.DiffusionWidthInterface.Evolution

/-! # Diffusion width interface: regimes

Step regimes exact; joint scaling of coefficient
and time leaves the readout invariant; scaling the
width scales the intercept by the square; fractional
excess falls with time and saturates the readout
above sharp at every positive width.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known diffusion
relation and the specified dynamics.
No values are assigned and no data is invented.
Greg D. Partin's C19 foundation is credited
distinctly in the card and formalization; Partin
is not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Exact `Rat` throughout;
no root or floating point.
-/

namespace LeanPool.DiffusionWidthInterface

public section

theorem msd_scaling_coeff_time {a sigma t lam : Rat}
    (hl : lam ≠ 0) :
    msd (a / lam) sigma (lam * t) = msd a sigma t := by
  unfold msd; grind

theorem msd_scaling_width (a sigma t lam : Rat) :
    msd a (lam * sigma) t
      = lam * lam * (sigma * sigma) + a * t := by
  unfold msd; grind

theorem excess_scaling (sigma lam : Rat) :
    excess (lam * sigma) = lam * lam * excess sigma := by
  unfold excess; grind

theorem fracExcess_scaling_time {a sigma t lam : Rat}
    (hl : 0 < lam) :
    fracExcess a sigma (lam * t)
      = fracExcess a sigma t / lam := by
  have hne : lam ≠ 0 := by grind
  unfold fracExcess; grind

theorem walk_scaling_step {a sigma h lam : Rat}
    (hl : lam ≠ 0) (n : Nat) :
    walk (a / lam) sigma (lam * h) n = walk a sigma h n := by
  rw [walk_closed, walk_closed]; grind

theorem step_sign_regimes {a h : Rat} :
    (0 < a → 0 < h → 0 < a * h)
      ∧ (a = 0 ∨ h = 0 → a * h = 0) := by
  constructor
  · intro ha hh; exact Rat.mul_pos ha hh
  · intro h; cases h with
    | inl h => rw [h]; grind
    | inr h => rw [h]; grind


theorem fracExcess_scaling_width {a sigma t lam : Rat}
    (ha : 0 < a) (ht : 0 < t) :
    fracExcess a (lam * sigma) t
      = lam * lam * fracExcess a sigma t := by
  have hne : a * t ≠ 0 := ne_of_pos (Rat.mul_pos ha ht)
  unfold fracExcess; grind

theorem msd_time_scaling {a sigma t lam : Rat} :
    msd a sigma (lam * t) - sigma * sigma
      = lam * (msd a sigma t - sigma * sigma) := by
  unfold msd; grind

/-- Main: step_regimes. -/
theorem step_regimes {a sigma h : Rat} (ha : 0 < a) (hh : 0 < h) (_hs : 0 < sigma) :
    (∀ n : Nat, walk a 0 h n = (n : Rat) * (a * h)) ∧
      (∀ n : Nat, walk a sigma 0 n = sigma * sigma) ∧
      (∀ n : Nat, walk a sigma h n < walk a sigma h (n + 1)) ∧
      (∀ n : Nat, walk a sigma h (n + 1) - walk a sigma h n = a * h) ∧
      0 < a * h := by
  exact ⟨fun n => walk_zero_width a h n,
    fun n => walk_zero_step a sigma n,
    fun n => walk_mono_step ha hh n,
    fun n => walk_step_diff a sigma h n,
    Rat.mul_pos ha hh⟩

/-- Main: width_scaling_regimes. -/
theorem width_scaling_regimes {a sigma t lam h : Rat} (_ha : 0 < a) (_ht : 0 < t) (hs : 0 < sigma)
    (hl : 0 < lam) :
    msd (a / lam) sigma (lam * t) = msd a sigma t ∧
      excess (lam * sigma) = lam * lam * excess sigma ∧
      fracExcess a sigma (lam * t) = fracExcess a sigma t / lam ∧
      (∀ n : Nat, walk (a / lam) sigma (lam * h) n = walk a sigma h n) ∧
      sharpMsd a t < msd a sigma t := by
  exact ⟨msd_scaling_coeff_time (by grind),
    excess_scaling sigma lam,
    fracExcess_scaling_time hl,
    fun n => walk_scaling_step (by grind) n,
    msd_gt_sharp hs⟩

end

end DiffusionWidthInterface

end LeanPool
