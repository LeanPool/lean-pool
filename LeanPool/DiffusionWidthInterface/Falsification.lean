/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

import LeanPool.ScaleBridge.ThreeFront

public import LeanPool.DiffusionWidthInterface.Basic
public import LeanPool.DiffusionWidthInterface.Evolution
public import LeanPool.DiffusionWidthInterface.Interval

/-! # Diffusion width interface: obstructions and kill criteria

A single readout cannot split coefficient, width,
and time; slope alone cannot return width; signed
width is invisible to the readout; intercept alone
cannot return coefficient. Kill criteria are exact:
excess constant, slope constant across pairs,
three readouts collinear, intercept nonnegative,
ratio softened below the sharp time ratio. Mismatch
kills, no refit. Concrete pairs in the obstruction proofs are algebraic witnesses.
Michalet's zero-exposure two-dimensional Brownian localization model has
mean squared displacement `4 * D * t + 4 * uncertainty * uncertainty`.
The affine curves coincide under a rescaling of coefficient and width.
At independently known localization uncertainty, the known slope and offset
can exclude that particular calibration when its implied intercept differs.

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

theorem collinear_exact {a sigma t1 t2 t3 : Rat} :
    (msd a sigma t3 - msd a sigma t1) * (t2 - t1)
      = (msd a sigma t2 - msd a sigma t1) * (t3 - t1) := by
  by_cases ht : t1 = t2
  · subst t2
    grind
  · have affine (t : Rat) : ScaleBridge.loadModel a (sigma * sigma) t = msd a sigma t := by
      unfold ScaleBridge.loadModel msd
      exact Rat.add_comm _ _
    have det := (ScaleBridge.third_front_consistent_iff ht).1
      ⟨a, sigma * sigma, affine t1, affine t2, affine t3⟩
    grind

theorem single_readout_no_width :
    ¬ ∃ f : Rat → Rat, ∀ a sigma t : Rat,
      0 < a → 0 ≤ sigma → 0 < t → f (msd a sigma t) = sigma := by
  rintro ⟨f, hf⟩
  have h1 := hf 2 0 1 (by grind) (by grind) (by grind)
  have h2 := hf 1 1 1 (by grind) (by grind) (by grind)
  unfold msd at h1 h2
  grind

theorem slope_no_width :
    ¬ ∃ f : Rat → Rat, ∀ a sigma t1 t2 : Rat,
      t1 < t2
        → f (slope (msd a sigma t1) (msd a sigma t2) t1 t2)
          = sigma := by
  rintro ⟨f, hf⟩
  have h1 := hf 1 0 0 1 (by grind)
  have h2 := hf 1 1 0 1 (by grind)
  rw [slope_msd (by grind : (0:Rat) < 1)] at h1 h2
  grind

theorem signed_width_invisible (a sigma t : Rat) :
    msd a (-sigma) t = msd a sigma t := by
  unfold msd; grind

theorem intercept_no_coeff :
    ¬ ∃ f : Rat → Rat, ∀ a sigma t1 t2 : Rat,
      t1 < t2
        → f (intercept (msd a sigma t1) (msd a sigma t2) t1 t2)
          = a := by
  rintro ⟨f, hf⟩
  have h1 := hf 1 1 0 1 (by grind)
  have h2 := hf 2 1 0 1 (by grind)
  rw [intercept_msd (by grind : (0:Rat) < 1)] at h1 h2
  grind


theorem ratio_no_width :
    ¬ ∃ f : Rat → Rat, ∀ a sigma t1 t2 : Rat,
      0 < a → 0 ≤ sigma → 0 < t1 → t1 < t2
        → f (msd a sigma t2 / msd a sigma t1) = sigma := by
  rintro ⟨f, hf⟩
  have h1 := hf 1 0 1 2 (by grind) (by grind) (by grind) (by grind)
  have h2 := hf 1 1 1 3 (by grind) (by grind) (by grind) (by grind)
  unfold msd at h1 h2
  grind

/-- Main: degeneracy_obstruction. -/
theorem degeneracy_obstruction :
    (¬ ∃ f : Rat → Rat, ∀ a sigma t : Rat, 0 < a → 0 ≤ sigma → 0 < t → f (msd a sigma t) = sigma) ∧
      (¬ ∃ f : Rat → Rat, ∀ a sigma t1 t2 : Rat, t1 < t2 → f (slope (msd a sigma t1) (msd a sigma
        t2) t1 t2) = sigma) ∧
      (∀ a sigma t : Rat, msd a (-sigma) t = msd a sigma t) ∧
      (¬ ∃ f : Rat → Rat, ∀ a sigma t1 t2 : Rat, t1 < t2 → f (intercept (msd a sigma t1) (msd a
        sigma t2) t1 t2) = a) ∧
      (¬ ∃ f : Rat → Rat, ∀ a sigma t1 t2 : Rat, 0 < a → 0 ≤ sigma → 0 < t1 → t1 < t2 → f (msd a
        sigma t2 / msd a sigma t1) = sigma) := by
  exact ⟨single_readout_no_width,
    slope_no_width,
    fun a s t => signed_width_invisible a s t,
    intercept_no_coeff,
    ratio_no_width⟩

/-- Main: falsification_kill_criteria. -/
theorem falsification_kill_criteria {a sigma t1 t2 t3 : Rat} (ha : 0 < a) (hs : 0 < sigma) (h1 : 0 <
    t1) (h12 : t1 < t2) (h23 : t2 < t3) :
    (∀ t : Rat, msd a sigma t - sharpMsd a t = excess sigma) ∧
      slope (msd a sigma t1) (msd a sigma t2) t1 t2 = slope (msd a sigma t2) (msd a sigma t3) t2 t3
        ∧
      intercept (msd a sigma t1) (msd a sigma t2) t1 t2 = intercept (msd a sigma t2) (msd a sigma
        t3) t2 t3 ∧
      (msd a sigma t3 - msd a sigma t1) * (t2 - t1) = (msd a sigma t2 - msd a sigma t1) * (t3 - t1)
        ∧
      0 ≤ intercept (msd a sigma t1) (msd a sigma t2) t1 t2 ∧
      msd a sigma t2 / msd a sigma t1 < t2 / t1 ∧
      1 < msd a sigma t2 / msd a sigma t1 := by
  exact ⟨fun t => excess_exact a sigma t,
    slope_const_pair h12 h23,
    intercept_const_pair h12 h23,
    collinear_exact,
    intercept_nonneg h12,
    ratio_lt_sharp_ratio ha hs h1 h12,
    ratio_gt_one ha h1 h12⟩

/-- The rescaling matches the affine extension of Michalet's zero-exposure formula.
Its value at zero lag is an extrapolated intercept. An independently fixed localization
uncertainty agrees with the extension precisely when the two squared offsets match. -/
theorem localization_observation_equivalence (a sigma uncertainty : Rat) :
    (∀ t : Rat, msd a sigma t = 4 * (a / 4) * t + 4 * (sigma / 2) * (sigma / 2)) ∧
    ((∀ t : Rat, msd a sigma t = 4 * (a / 4) * t + 4 * uncertainty * uncertainty) ↔
      sigma * sigma = 4 * uncertainty * uncertainty) := by
  constructor
  · intro t
    unfold msd
    grind
  · constructor
    · intro h
      have hzero := h 0
      unfold msd at hzero
      grind
    · intro h t
      unfold msd
      grind

/-- The capstone identifies the fitted offset and separates the domain of width inversion. -/
theorem capstone_diffusion_width_interface {a sigma t1 t2 Y : Rat}
    (ha : 0 < a) (hs : 0 < sigma) (h1 : 0 < t1) (h12 : t1 < t2) :
    sharpMsd a t1 < msd a sigma t1 ∧
      slope (msd a sigma t1) (msd a sigma t2) t1 t2 = a ∧
      intercept (msd a sigma t1) (msd a sigma t2) t1 t2 = sigma * sigma ∧
      (∃ n : Nat, Y < walk a sigma t1 n) ∧
      (∀ t : Rat, msd a sigma t - sharpMsd a t = excess sigma) ∧
      ((∃! width : Rat, 0 ≤ width ∧ msd a width t1 = Y) ↔ IsSquare (Y - a * t1)) := by
  exact ⟨msd_gt_sharp hs, slope_msd h12, intercept_msd h12, walk_crossing ha h1,
    fun t => excess_exact a sigma t, readout_target_realizable_iff a t1 Y⟩

end

end DiffusionWidthInterface

end LeanPool
