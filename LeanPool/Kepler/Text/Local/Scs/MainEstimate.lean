/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: MainEstimate, LpMainEstimate
module

public import LeanPool.Kepler.Geom.Aff
public import LeanPool.Kepler.Geom.Coplanar
public import LeanPool.Kepler.Geom.LuneVolume
public import LeanPool.Kepler.Statement
public import LeanPool.Kepler.Text.Fan.Fan
public import LeanPool.Kepler.Text.Local.Scs.Defs
public import LeanPool.Kepler.Text.Packing.LeafCell.WedgeSplit
public import LeanPool.Kepler.Text.Packing.PackDefs.Defs
public import LeanPool.Kepler.Text.Trig.SphereKit
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Lattice.Nat

/-!
# Terminal-11 Main Estimate Registry (`main_nonlinear_terminal_v11`)

Retains the live `mainEstimate_*` conjuncts (`OMKYNLT_3336871894`, `6184614449`)
and shared helper definitions (`eulerAX_t11`, `cayleytr_t11`) referenced downstream.
-/

@[expose] public section

/-! ### Section: `MainEstimate` -/
section
namespace Kepler.Text
open Kepler.Geom Kepler.Text.Fan Set
/-- Euler solid-angle denominator evaluated at squared tetrahedral edge lengths. -/
noncomputable def eulerAX_t11 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  Real.sqrt x1 * Real.sqrt x2 * Real.sqrt x3 + Real.sqrt x1 * (x2 + x3 - x4) / 2 + Real.sqrt x2 *
    (x1 + x3 - x5) / 2 + Real.sqrt x3 * (x1 + x2 - x6) / 2
/-- Truncated Cayley determinant polynomial used in the main estimate. -/
noncomputable def cayleytr_t11 (x12 x13 x14 x15 x23 x24 x25 x34 x35 x45 : ℝ) : ℝ :=
  2 * x23 * x25 * x34 + 2 * x23 * x24 * x35 + -1 * x23 ^ 2 * x45 + -2 * x15 * x23 * x34 + -2 * x15 *
    x23 * x24 + 2 * x15 * x23 ^ 2 + -2 * x14 * x23 * x35 + -2 * x14 * x23 * x25 + 2 * x14 * x23 ^ 2
    + 4 * x14 * x15 * x23 + -2 * x13 * x25 * x34 + -2 * x13 * x24 * x35 + 4 * x13 * x24 * x25 + 2 *
    x13 * x23 * x45 + -2 * x13 * x23 * x25 + -2 * x13 * x23 * x24 + 2 * x13 * x15 * x34 + -2 * x13 *
    x15 * x24 + -2 * x13 * x15 * x23 + 2 * x13 * x14 * x35 + -2 * x13 * x14 * x25 + -2 * x13 * x14 *
    x23 + -1 * x13 ^ 2 * x45 + 2 * x13 ^ 2 * x25 + 2 * x13 ^ 2 * x24 + 4 * x12 * x34 * x35 + -2 *
    x12 * x25 * x34 + -2 * x12 * x24 * x35 + 2 * x12 * x23 * x45 + -2 * x12 * x23 * x35 + -2 * x12 *
    x23 * x34 + -2 * x12 * x15 * x34 + 2 * x12 * x15 * x24 + -2 * x12 * x15 * x23 + -2 * x12 * x14 *
    x35 + 2 * x12 * x14 * x25 + -2 * x12 * x14 * x23 + 2 * x12 * x13 * x45 + -2 * x12 * x13 * x35 +
    -2 * x12 * x13 * x34 + -2 * x12 * x13 * x25 + -2 * x12 * x13 * x24 + 4 * x12 * x13 * x23 + -1 *
    x12 ^ 2 * x45 + 2 * x12 ^ 2 * x35 + 2 * x12 ^ 2 * x34
/-- Nonnegativity of the tetrahedral score with three edges fixed at two. -/
noncomputable def mainEstimate_OMKYNLT_3336871894 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, (2.0 : ℝ) ≤ y1 → y1 ≤ (2.52 : ℝ) → (2.0 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) →
    (2.0 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) → (2 : ℝ) ≤ y4 → y4 ≤ (2 : ℝ) → (2 : ℝ) ≤ y5 → y5 ≤ (2 : ℝ) →
    (2 : ℝ) ≤ y6 → y6 ≤ (2 : ℝ) → taum y1 y2 y3 y4 y5 y6 ≥ (0.0 : ℝ)
/-- Negativity of the fourth determinant derivative on the main-estimate box. -/
noncomputable def mainEstimate_6184614449 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 : ℝ) ≤ y1 → y1 ≤ (2 : ℝ) * h0 → (2 : ℝ) ≤ y2 → y2 ≤ (2 : ℝ) * h0 → (2
    : ℝ) ≤ y3 → y3 ≤ (2 : ℝ) * h0 → (3.3 : ℝ) ≤ y4 → y4 ≤ (4 : ℝ) * h0 → (2 : ℝ) ≤ y5 → y5 ≤ (2 : ℝ)
    * h0 → (2 : ℝ) ≤ y6 → y6 ≤ (2 : ℝ) * h0 → (delta4Y y1 y2 y3 y4 y5 y6 < (0 : ℝ))
end Kepler.Text
end

/-! ### Section: `LpMainEstimate` -/
section
/-!
# Kepler.Text.Local.LpMainEstimate

Standalone definition of `lp_main_estimate` (`JEJTVGB_concl`) and its
definitional equivalence with `JEJTVGB_assume_v39`.
-/


namespace Kepler.Text

/-- HOL `lp_main_estimate` (`JEJTVGB.hl:232`, `new_definition` of the
`JEJTVGB_concl` conjunction). -/
def lp_main_estimate : Prop := JEJTVGB_concl

/-- Definitional equivalence between `JEJTVGB_assume_v39` and `lp_main_estimate`. -/
theorem JEJTVGB_assume_v39_iff_lp_main_estimate :
    JEJTVGB_assume_v39 ↔ lp_main_estimate := Iff.rfl

end Kepler.Text
end
