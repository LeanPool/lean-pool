/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanKleinGordonDerivation. -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! Small certificates used by the analytic proof in ROTATING_CORE.md.
These do not certify existence of a minimizing profile or its infinite-volume limit. -/

@[expose] public section

namespace KleinGordonFormal.Localization.RotatingCore

noncomputable section

/-- Trial on a torus with one depressed site and one matter amplitude. -/
def trialEnergy : ℝ :=
  136 ^ 6 / (4 * 19 ^ 8) + 24 * 16 + 225 * 32 / 2 + 24 * 225 * 32 / 361 + 32 ^ 2 / 4

theorem trial_energy_lt : trialEnergy < 4812 := by
  norm_num [trialEnergy]

theorem well_at_nine_exceeds_budget : (280 : ℝ) ^ 6 / (4 * 19 ^ 8) > 4812 := by
  norm_num

theorem multiplier_lt {lam U H Q : ℝ} (hU : U ≤ 4812) (hH : 0 ≤ H)
    (hQ : Q ≤ 32 ^ 2) (h : lam * 32 = 2 * (U - H) + Q / 2) :
    lam < 317 := by
  norm_num at hQ
  linarith

theorem tail_margin : (20 : ℝ) < 361 * (1 - 317 / 336) := by
  norm_num

theorem core_lower_bound_pos : 0 < -(3 * ((317 : ℝ) - 361) ^ 5 / 19 ^ 8) / (1 + 48 / 361) := by
  norm_num

/-- Eliminate the area Laplacian between the two stationary equations.
The output is the χ equation multiplied by the local χ amplitude. -/
theorem eliminate_area {a p lam w lapA lapV : ℝ}
    (hMatter : (a ^ 2 + p ^ 2) * p + a * lapV / 361 = lam * p)
    (hChi : lapA + a * (p ^ 2 + w) + p * lapV / 361 = 0) :
    a * lapA + a ^ 2 * w + p ^ 2 * (lam - p ^ 2) = 0 := by
  linear_combination a * hChi - p * hMatter

/-- A site with nonnegative χ Laplacian cannot attain or exceed the vacuum,
given a positive amplitude, a subtracted matter norm, and the reduced equation. -/
theorem chi_lt_vacuum_at_max {a p lam lapA : ℝ}
    (hLap : 0 ≤ lapA) (hp : 0 < p) (hGap : p ^ 2 < lam)
    (hChi : a * lapA + a ^ 2 * (3 * (a ^ 2 - 361) ^ 5 / 19 ^ 8) +
      p ^ 2 * (lam - p ^ 2) = 0) :
    a < 19 := by
  by_contra hall
  have ha : 19 ≤ a := le_of_not_gt hall
  have ha0 : 0 ≤ a := by linarith
  have hw : 0 ≤ a ^ 2 - 361 := by nlinarith [sq_nonneg (a - 19)]
  have h1 : 0 ≤ a * lapA := mul_nonneg ha0 hLap
  have h2 : 0 ≤ a ^ 2 * (3 * (a ^ 2 - 361) ^ 5 / 19 ^ 8) := by positivity
  have h3 : 0 < p ^ 2 * (lam - p ^ 2) := by positivity
  linarith

end

end KleinGordonFormal.Localization.RotatingCore
