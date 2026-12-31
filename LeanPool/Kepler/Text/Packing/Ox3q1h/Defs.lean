/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: CoreDefs, Defs
module

public import LeanPool.Kepler.Statement
public import LeanPool.Kepler.Text.Fan.Polytope
public import LeanPool.Kepler.Text.Packing.CellCluster.PeriodicModel
public import LeanPool.Kepler.Text.Packing.Grutoti.Capstone
public import LeanPool.Kepler.Text.Packing.LeafCell.EdgeFirst4
public import LeanPool.Kepler.Text.Packing.LeafCell.SumGammaEstimate
public import LeanPool.Kepler.Text.Packing.MarchalCells.Measurability
public import LeanPool.Kepler.Text.Packing.PA21.Tsk034Capstone
public import LeanPool.Kepler.Text.Packing.PackDefs.DuunhorOapvion
public import LeanPool.Kepler.Text.Trig.SphereKit

/-!
# Cell-Cluster Core Definitions and Combinatorial Kit (`Kepler.Text.Packing.Ox3q1h.CoreDefs`)

Defines the `ox3q1hP25` nonlinear inequality bundle, leaf sets (`s_leaf`),
cell-cluster energy and azimuth functions (`gg_mcell`, `azim_mcell`), periodic
cluster data (`cc_data_v8`), and leaf-ranking predicates (`leaf_rank`, `cc_4`)
for the Flyspeck `OXLZLEZ` / 3q1h proof, along with finite-set sorting and
periodic indexing lemmas.
-/

@[expose] public section

/-! ### Section: `CoreDefs` -/
section
namespace Kepler.Text

open Kepler.Geom Set MeasureTheory
open scoped Pointwise

/-- The conjuncts of `ox3q1hP25` for the parameter boxes numbered 42 to 45 (five inequalities per
box). -/
abbrev ox3q1hP25From42 : Prop :=
  (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y12 → y12
    ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
    y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.0469) + (0.051237 + (-0.02241) + (-0.014413) +
    (-0.014413)) * y1 + 2 * ((-0.060747) + 0.060747) * y12 + 2 * (0.060747 + (-0.060747)) * y23 + 2
    * ((-0.060747) + 0.060747) * y34 + 2 * (0.060747 + (-0.060747)) * y41 + (0.44131200000000004 +
    (-0.36344) + 0.594377 + (-0.377571)) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5
    ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
    (y1 / 2) - bump (y4 / 2)) + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + 0.051237 * y1 + (-0.060747) *
    (y2 + y3 + y5 + y6) + 0.44131200000000004 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 / 4) ≤ y4 → y4 ≤ (1 * hminus /
    2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3
    y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.02241) * y1 + 0.060747 * (y2 + y3 + y5
    + y6) + (-0.36344) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤
    y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + (-0.060747) * (y2 + y3 + y5 + y6) +
    0.594377 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤
    y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + 0.060747 * (y2 + y3 + y5 + y6) +
    (-0.377571) > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) →
    (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus)
    → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.036939) + (0.050064 + (-0.016688) +
    (-0.016688) + (-0.016688)) * y1 + 2 * (0.057593 + (-0.057593)) * y12 + 2 * ((-0.057593) +
    0.057593) * y23 + 2 * (0.057593 + (-0.057593)) * y34 + 2 * ((-0.057593) + 0.057593) * y41 +
    ((-0.523604) + 0.559062 + (-0.362427) + 0.559062) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) →
    (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0)
    → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6
    lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.036939) * dihY y1 y2 y3 y4 y5 y6 + 0.050064 *
    y1 + 0.057593 * (y2 + y3 + y5 + y6) + (-0.523604) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) →
    (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 +
    7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
    y6 lmfun + (-0.036939) * dihY y1 y2 y3 y4 y5 y6 + (-0.016688) * y1 + (-0.057593) * (y2 + y3 + y5
    + y6) + 0.559062 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) →
    (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 +
    7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
    y6 lmfun + (-0.036939) * dihY y1 y2 y3 y4 y5 y6 + (-0.016688) * y1 + 0.057593 * (y2 + y3 + y5 +
    y6) + (-0.362427) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) →
    (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 +
    7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
    y6 lmfun + (-0.036939) * dihY y1 y2 y3 y4 y5 y6 + (-0.016688) * y1 + (-0.057593) * (y2 + y3 + y5
    + y6) + 0.559062 > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 * hplus / 4) → (2) ≤ y12 → y12
    ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
    y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.177145) + (0.151334 + 0.041584 + 0.00995 + 0.041584) * y1
    + 2 * ((-0.103308) + 0.103308) * y12 + 2 * (0.103308 + (-0.103308)) * y23 + 2 * ((-0.103308) +
    0.103308) * y34 + 2 * (0.103308 + (-0.103308)) * y41 + (0.774954 + (-0.677721) + 1.057518 +
    (-0.677721)) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 * hplus / 4) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5
    ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
    (y1 / 2) - bump (y4 / 2)) + (-0.177145) * dihY y1 y2 y3 y4 y5 y6 + 0.151334 * y1 + (-0.103308) *
    (y2 + y3 + y5 + y6) + 0.774954 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 * hplus / 4) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤
    y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.177145) * dihY y1 y2 y3 y4 y5 y6 + 0.041584 * y1 + 0.103308 * (y2 + y3 + y5 + y6) +
    (-0.677721) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 * hplus / 4) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤
    y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.177145) * dihY y1 y2 y3 y4 y5 y6 + 0.00995 * y1 + (-0.103308) * (y2 + y3 + y5 + y6) +
    1.057518 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 * hplus / 4) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤
    y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.177145) * dihY y1 y2 y3 y4 y5 y6 + 0.041584 * y1 + 0.103308 * (y2 + y3 + y5 + y6) +
    (-0.677721) > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) →
    (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus)
    → 2 * Real.pi * (-0.121189) + (0.06473 + (-0.016252) + (-0.022099) + (-0.016252)) * y1 + 2 *
    ((-0.084657) + 0.084657) * y12 + 2 * (0.084657 + (-0.084657)) * y23 + 2 * ((-0.084657) +
    0.084657) * y34 + 2 * (0.084657 + (-0.084657)) * y41 + (0.741383 + (-0.45858) + 0.911046 +
    (-0.45858)) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2)
    ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 /
    2)) + (-0.121189) * dihY y1 y2 y3 y4 y5 y6 + 0.06473 * y1 + (-0.084657) * (y2 + y3 + y5 + y6) +
    0.741383 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.121189) * dihY y1 y2 y3 y4 y5 y6
    + (-0.016252) * y1 + 0.084657 * (y2 + y3 + y5 + y6) + (-0.45858) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.121189) * dihY y1 y2 y3 y4 y5 y6
    + (-0.022099) * y1 + (-0.084657) * (y2 + y3 + y5 + y6) + 0.911046 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.121189) * dihY y1 y2 y3 y4 y5 y6
    + (-0.016252) * y1 + 0.084657 * (y2 + y3 + y5 + y6) + (-0.45858) > 0)

/-- The conjuncts of `ox3q1hP25` for the parameter boxes numbered 35 to 45 (five inequalities per
box). -/
abbrev ox3q1hP25From35 : Prop :=
  (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2)
    ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2
    * Real.pi * 0.065103 + ((-0.052337) + (-0.11227) + 0.23854 + (-0.073933)) * y1 + 2 * (0.02292 +
    (-0.02292)) * y12 + 2 * ((-0.02292) + 0.02292) * y23 + 2 * (0.02292 + (-0.02292)) * y34 + 2 *
    ((-0.02292) + 0.02292) * y41 + ((-0.175391) + 0.346743 + (-0.867278) + 0.286871) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2)
    ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 /
    2)) + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.052337) * y1 + 0.02292 * (y2 + y3 + y5 + y6) +
    (-0.175391) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) →
    (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4
    y5 y6 + (-0.11227) * y1 + (-0.02292) * (y2 + y3 + y5 + y6) + 0.346743 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4 y5 y6 +
    0.23854 * y1 + 0.02292 * (y2 + y3 + y5 + y6) + (-0.867278) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4 y5 y6 +
    (-0.073933) * y1 + (-0.02292) * (y2 + y3 + y5 + y6) + 0.286871 > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) →
    (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus)
    → 2 * Real.pi * 0.062681 + ((-0.026929) + (-0.06441) + 0.176245 + (-0.084906)) * y1 + 2 *
    (0.023742 + (-0.023742)) * y12 + 2 * ((-0.023742) + 0.023742) * y23 + 2 * (0.023742 +
    (-0.023742)) * y34 + 2 * ((-0.023742) + 0.023742) * y41 + ((-0.242815) + 0.273568 + (-0.72849) +
    0.3039) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) →
    (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus)
    → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump
    (y4 / 2)) + 0.062681 * dihY y1 y2 y3 y4 y5 y6 + (-0.026929) * y1 + 0.023742 * (y2 + y3 + y5 +
    y6) + (-0.242815) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) →
    (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2)
    ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.062681 * dihY y1 y2 y3 y4 y5
    y6 + (-0.06441) * y1 + (-0.023742) * (y2 + y3 + y5 + y6) + 0.273568 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) →
    (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2)
    ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.062681 * dihY y1 y2 y3 y4 y5
    y6 + 0.176245 * y1 + 0.023742 * (y2 + y3 + y5 + y6) + (-0.72849) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) →
    (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5
    ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.062681 *
    dihY y1 y2 y3 y4 y5 y6 + (-0.084906) * y1 + (-0.023742) * (y2 + y3 + y5 + y6) + 0.3039 > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) →
    (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus)
    → 2 * Real.pi * 0.062681 + ((-0.026929) + 0.176245 + (-0.084906) + (-0.06441)) * y1 + 2 *
    (0.023742 + (-0.023742)) * y12 + 2 * ((-0.023742) + 0.023742) * y23 + 2 * (0.023742 +
    (-0.023742)) * y34 + 2 * ((-0.023742) + 0.023742) * y41 + ((-0.242815) + (-0.348621) +
    (-0.075969) + 0.273568) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) →
    (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus)
    → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump
    (y4 / 2)) + 0.062681 * dihY y1 y2 y3 y4 y5 y6 + (-0.026929) * y1 + 0.023742 * (y2 + y3 + y5 +
    y6) + (-0.242815) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) →
    (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2)
    ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.062681 * dihY y1 y2 y3 y4 y5
    y6 + 0.176245 * y1 + (-0.023742) * (y2 + y3 + y5 + y6) + (-0.348621) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) →
    (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5
    ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.062681 *
    dihY y1 y2 y3 y4 y5 y6 + (-0.084906) * y1 + 0.023742 * (y2 + y3 + y5 + y6) + (-0.075969) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) →
    (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 *
    hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.062681 * dihY y1
    y2 y3 y4 y5 y6 + (-0.06441) * y1 + (-0.023742) * (y2 + y3 + y5 + y6) + 0.273568 > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) →
    (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus)
    → 2 * Real.pi * 0.062681 + ((-0.026929) + (-0.084906) + 0.176245 + (-0.06441)) * y1 + 2 *
    (0.023742 + (-0.023742)) * y12 + 2 * ((-0.023742) + 0.023742) * y23 + 2 * (0.023742 +
    (-0.023742)) * y34 + 2 * ((-0.023742) + 0.023742) * y41 + ((-0.242815) + 0.3039 + (-0.72849) +
    0.273568) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) →
    (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus)
    → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump
    (y4 / 2)) + 0.062681 * dihY y1 y2 y3 y4 y5 y6 + (-0.026929) * y1 + 0.023742 * (y2 + y3 + y5 +
    y6) + (-0.242815) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) →
    (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5
    ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.062681 *
    dihY y1 y2 y3 y4 y5 y6 + (-0.084906) * y1 + (-0.023742) * (y2 + y3 + y5 + y6) + 0.3039 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) →
    (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 *
    hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.062681 * dihY y1
    y2 y3 y4 y5 y6 + 0.176245 * y1 + 0.023742 * (y2 + y3 + y5 + y6) + (-0.72849) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) →
    (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 *
    hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.062681 * dihY y1
    y2 y3 y4 y5 y6 + (-0.06441) * y1 + (-0.023742) * (y2 + y3 + y5 + y6) + 0.273568 > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 → y12
    ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
    y41 ≤ (2 * hminus) → 2 * Real.pi * 0.061714 + ((-0.014502) + 0.134266 + (-0.059882) +
    (-0.059882)) * y1 + 2 * ((-0.02407) + 0.02407) * y12 + 2 * (0.02407 + (-0.02407)) * y23 + 2 *
    ((-0.02407) + (-0.02407)) * y34 + 2 * ((-0.02407) + (-0.02407)) * y41 + (0.104941 + (-0.631477)
    + 0.261947 + 0.261947) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5
    ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
    (y1 / 2) - bump (y4 / 2)) + 0.061714 * dihY y1 y2 y3 y4 y5 y6 + (-0.014502) * y1 + (-0.02407) *
    (y2 + y3 + y5 + y6) + 0.104941 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤
    y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    0.061714 * dihY y1 y2 y3 y4 y5 y6 + 0.134266 * y1 + 0.02407 * (y2 + y3 + y5 + y6) + (-0.631477)
    > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤
    y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    0.061714 * dihY y1 y2 y3 y4 y5 y6 + (-0.059882) * y1 + (-0.02407) * (y2 + y3 + y5 + y6) +
    0.261947 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤
    y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    0.061714 * dihY y1 y2 y3 y4 y5 y6 + (-0.059882) * y1 + (-0.02407) * (y2 + y3 + y5 + y6) +
    0.261947 > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y12 → y12
    ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
    y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.0469) + (0.051237 + (-0.014413) + (-0.014413) +
    (-0.02241)) * y1 + 2 * (0.060747 + (-0.060747)) * y12 + 2 * ((-0.060747) + 0.060747) * y23 + 2 *
    (0.060747 + (-0.060747)) * y34 + 2 * ((-0.060747) + 0.060747) * y41 + ((-0.530637) + 0.594377 +
    (-0.377571) + 0.608509) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5
    ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
    (y1 / 2) - bump (y4 / 2)) + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + 0.051237 * y1 + 0.060747 * (y2
    + y3 + y5 + y6) + (-0.530637) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤
    y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + (-0.060747) * (y2 + y3 + y5 + y6) +
    0.594377 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤
    y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + 0.060747 * (y2 + y3 + y5 + y6) +
    (-0.377571) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 / 4) ≤ y4 → y4 ≤ (1 * hminus /
    2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3
    y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.02241) * y1 + (-0.060747) * (y2 + y3 +
    y5 + y6) + 0.608509 > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y12 → y12
    ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
    y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.0469) + (0.051237 + (-0.014413) + (-0.02241) +
    (-0.014413)) * y1 + 2 * ((-0.073427) + 0.073427) * y12 + 2 * (0.073427 + (-0.073427)) * y23 + 2
    * ((-0.073427) + 0.073427) * y34 + 2 * (0.073427 + (-0.073427)) * y41 + (0.542756 + (-0.479016)
    + 0.709954 + (-0.479016)) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5
    ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
    (y1 / 2) - bump (y4 / 2)) + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + 0.051237 * y1 + (-0.073427) *
    (y2 + y3 + y5 + y6) + 0.542756 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤
    y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + 0.073427 * (y2 + y3 + y5 + y6) +
    (-0.479016) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 / 4) ≤ y4 → y4 ≤ (1 * hminus /
    2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3
    y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.02241) * y1 + (-0.073427) * (y2 + y3 +
    y5 + y6) + 0.709954 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤
    y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + 0.073427 * (y2 + y3 + y5 + y6) +
    (-0.479016) > 0) ∧
  ox3q1hP25From42

/-- The conjuncts of `ox3q1hP25` for the parameter boxes numbered 28 to 45 (five inequalities per
box). -/
abbrev ox3q1hP25From28 : Prop :=
  (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y12 → y12 ≤
    (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41
    ≤ (2 * hminus) → 2 * Real.pi * (-0.074623) + (0.019702 + (-0.031932) + (-0.023711) + 0.035942) *
    y1 + 2 * ((-0.068595) + 0.068595) * y12 + 2 * (0.068595 + (-0.068595)) * y23 + 2 * ((-0.068595)
    + 0.068595) * y34 + 2 * (0.068595 + (-0.068595)) * y41 + (0.639237 + (-0.361784) + 0.719631 +
    (-0.528217)) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 *
    hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (h0 + hplus) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤
    (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1
    / 2) - bump (y4 / 2)) + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + 0.019702 * y1 + (-0.068595) * (y2
    + y3 + y5 + y6) + 0.639237 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 *
    hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 / 4) ≤ y4 → y4 ≤ (1 * hminus / 2 +
    3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
    y6 lmfun + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + (-0.031932) * y1 + 0.068595 * (y2 + y3 + y5 +
    y6) + (-0.361784) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 *
    hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 →
    y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + (-0.023711) * y1 + (-0.068595) * (y2 + y3 + y5 + y6) +
    0.719631 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 *
    hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 →
    y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + 0.035942 * y1 + 0.068595 * (y2 + y3 + y5 + y6) +
    (-0.528217) > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (7 * h0 / 4 + 1 * hplus / 4) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) →
    (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus)
    → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.090009) + (0.04151 + (-0.013837) +
    (-0.013837) + (-0.013837)) * y1 + 2 * (0.073665 + (-0.073665)) * y12 + 2 * ((-0.073665) +
    0.073665) * y23 + 2 * (0.073665 + (-0.073665)) * y34 + 2 * ((-0.073665) + 0.073665) * y41 +
    ((-0.523458) + 0.755879 + (-0.422755) + 0.755879) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (7 * h0 / 4 + 1 * hplus / 4) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) →
    (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * h0 / 2 + 3 * hplus / 2) ≤ y4
    → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1
    y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.090009) * dihY y1 y2 y3 y4 y5
    y6 + 0.04151 * y1 + 0.073665 * (y2 + y3 + y5 + y6) + (-0.523458) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (7 * h0 / 4 + 1 * hplus / 4) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) →
    (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 +
    7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
    y6 lmfun + (-0.090009) * dihY y1 y2 y3 y4 y5 y6 + (-0.013837) * y1 + (-0.073665) * (y2 + y3 + y5
    + y6) + 0.755879 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (7 * h0 / 4 + 1 * hplus / 4) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) →
    (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 +
    7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
    y6 lmfun + (-0.090009) * dihY y1 y2 y3 y4 y5 y6 + (-0.013837) * y1 + 0.073665 * (y2 + y3 + y5 +
    y6) + (-0.422755) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (7 * h0 / 4 + 1 * hplus / 4) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) →
    (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 +
    7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
    y6 lmfun + (-0.090009) * dihY y1 y2 y3 y4 y5 y6 + (-0.013837) * y1 + (-0.073665) * (y2 + y3 + y5
    + y6) + 0.755879 > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (7 * h0 / 4 + 1 * hplus / 4) → (2) ≤ y12 → y12 ≤
    (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41
    ≤ (2 * hminus) → 2 * Real.pi * (-0.17025) + (0.094709 + (-0.021455) + 0.009749 + (-0.021455)) *
    y1 + 2 * (0.098535 + (-0.098535)) * y12 + 2 * ((-0.098535) + 0.098535) * y23 + 2 * (0.098535 +
    (-0.098535)) * y34 + 2 * ((-0.098535) + 0.098535) * y41 + ((-0.692034) + 1.087114 + (-0.568591)
    + 1.087114) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (7 * h0 / 4 + 1 * hplus / 4) → (2) ≤ y2 → y2 ≤ (2 *
    hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * h0 / 2 + 3 * hplus / 2) ≤ y4 → y4 ≤ (2 * hplus) →
    (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun
    / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.17025) * dihY y1 y2 y3 y4 y5 y6 + 0.094709 * y1 +
    0.098535 * (y2 + y3 + y5 + y6) + (-0.692034) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (7 * h0 / 4 + 1 * hplus / 4) → (2) ≤ y2 → y2 ≤ (2 *
    hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 →
    y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.17025) * dihY y1 y2 y3 y4 y5 y6 + (-0.021455) * y1 + (-0.098535) * (y2 + y3 + y5 + y6) +
    1.087114 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (7 * h0 / 4 + 1 * hplus / 4) → (2) ≤ y2 → y2 ≤ (2 *
    hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 →
    y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.17025) * dihY y1 y2 y3 y4 y5 y6 + 0.009749 * y1 + 0.098535 * (y2 + y3 + y5 + y6) +
    (-0.568591) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (7 * h0 / 4 + 1 * hplus / 4) → (2) ≤ y2 → y2 ≤ (2 *
    hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 →
    y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.17025) * dihY y1 y2 y3 y4 y5 y6 + (-0.021455) * y1 + (-0.098535) * (y2 + y3 + y5 + y6) +
    1.087114 > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y12 → y12 ≤
    (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41
    ≤ (2 * hminus) → 2 * Real.pi * (-0.172166) + (0.09973 + 0.014169 + (-0.017353) + 0.014169) * y1
    + 2 * ((-0.099785) + 0.099785) * y12 + 2 * (0.099785 + (-0.099785)) * y23 + 2 * ((-0.099785) +
    0.099785) * y34 + 2 * (0.099785 + (-0.099785)) * y41 + (0.882284 + (-0.586728) + 1.0903 +
    (-0.586728)) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 *
    hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (h0 + hplus) ≤ y4 → y4 ≤ (1 * h0 / 2 + 3 * hplus / 2) →
    (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun
    / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.172166) * dihY y1 y2 y3 y4 y5 y6 + 0.09973 * y1 +
    (-0.099785) * (y2 + y3 + y5 + y6) + 0.882284 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 *
    hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 →
    y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.172166) * dihY y1 y2 y3 y4 y5 y6 + 0.014169 * y1 + 0.099785 * (y2 + y3 + y5 + y6) +
    (-0.586728) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 *
    hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 →
    y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.172166) * dihY y1 y2 y3 y4 y5 y6 + (-0.017353) * y1 + (-0.099785) * (y2 + y3 + y5 + y6) +
    1.0903 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 *
    hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 →
    y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.172166) * dihY y1 y2 y3 y4 y5 y6 + 0.014169 * y1 + 0.099785 * (y2 + y3 + y5 + y6) +
    (-0.586728) > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) →
    (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus)
    → 2 * Real.pi * (-0.084789) + (0.039845 + (-0.013282) + (-0.013282) + (-0.013282)) * y1 + 2 *
    ((-0.071708) + (-0.071708)) * y12 + 2 * ((-0.071708) + (-0.071708)) * y23 + 2 * ((-0.071708) +
    0.071708) * y34 + 2 * (0.071708 + (-0.071708)) * y41 + (0.632521 + 0.731624 + 0.731624 +
    (-0.415701)) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (h0 + hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2)
    ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 /
    2)) + (-0.084789) * dihY y1 y2 y3 y4 y5 y6 + 0.039845 * y1 + (-0.071708) * (y2 + y3 + y5 + y6) +
    0.632521 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus)
    → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.084789) * dihY y1 y2
    y3 y4 y5 y6 + (-0.013282) * y1 + (-0.071708) * (y2 + y3 + y5 + y6) + 0.731624 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus)
    → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.084789) * dihY y1 y2
    y3 y4 y5 y6 + (-0.013282) * y1 + (-0.071708) * (y2 + y3 + y5 + y6) + 0.731624 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus)
    → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.084789) * dihY y1 y2
    y3 y4 y5 y6 + (-0.013282) * y1 + 0.071708 * (y2 + y3 + y5 + y6) + (-0.415701) > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2)
    ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2
    * Real.pi * 0.065103 + ((-0.052337) + 0.23854 + (-0.073933) + (-0.11227)) * y1 + 2 * ((-0.02292)
    + 0.02292) * y12 + 2 * (0.02292 + (-0.02292)) * y23 + 2 * ((-0.02292) + 0.02292) * y34 + 2 *
    (0.02292 + (-0.02292)) * y41 + (0.191326 + (-0.867278) + 0.286871 + (-0.019974)) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2)
    ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 /
    2)) + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.052337) * y1 + (-0.02292) * (y2 + y3 + y5 + y6) +
    0.191326 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4 y5 y6 +
    0.23854 * y1 + 0.02292 * (y2 + y3 + y5 + y6) + (-0.867278) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4 y5 y6 +
    (-0.073933) * y1 + (-0.02292) * (y2 + y3 + y5 + y6) + 0.286871 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) →
    (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4
    y5 y6 + (-0.11227) * y1 + 0.02292 * (y2 + y3 + y5 + y6) + (-0.019974) > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2)
    ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2
    * Real.pi * 0.065103 + ((-0.052337) + 0.23854 + (-0.11227) + (-0.073933)) * y1 + 2 * (0.02292 +
    (-0.02292)) * y12 + 2 * ((-0.02292) + 0.02292) * y23 + 2 * (0.02292 + (-0.02292)) * y34 + 2 *
    ((-0.02292) + 0.02292) * y41 + ((-0.17539) + (-0.500562) + (-0.019974) + 0.286871) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2)
    ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 /
    2)) + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.052337) * y1 + 0.02292 * (y2 + y3 + y5 + y6) +
    (-0.17539) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4 y5 y6 +
    0.23854 * y1 + (-0.02292) * (y2 + y3 + y5 + y6) + (-0.500562) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) →
    (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4
    y5 y6 + (-0.11227) * y1 + 0.02292 * (y2 + y3 + y5 + y6) + (-0.019974) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4 y5 y6 +
    (-0.073933) * y1 + (-0.02292) * (y2 + y3 + y5 + y6) + 0.286871 > 0) ∧
  ox3q1hP25From35

/-- The conjuncts of `ox3q1hP25` for the parameter boxes numbered 21 to 45 (five inequalities per
box). -/
abbrev ox3q1hP25From21 : Prop :=
  (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 * hplus / 4) → (2) ≤ y12 → y12
    ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
    y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.053582) + (0.049452 + (-0.013853) + (-0.020791) +
    (-0.013853)) * y1 + 2 * ((-0.06302) + 0.06302) * y12 + 2 * (0.06302 + (-0.06302)) * y23 + 2 *
    ((-0.06302) + (-0.062897)) * y34 + 2 * ((-0.062897) + (-0.06302)) * y41 + (0.475514 +
    (-0.389234) + 0.637132 + 0.618101) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 * hplus / 4) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (3 * h0 / 2 + 1 * hplus / 2)
    → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6
    lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.053582) * dihY y1 y2 y3 y4 y5 y6 + 0.049452 *
    y1 + (-0.06302) * (y2 + y3 + y5 + y6) + 0.475514 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 * hplus / 4) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤
    y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.053582) * dihY y1 y2 y3 y4 y5 y6 + (-0.013853) * y1 + 0.06302 * (y2 + y3 + y5 + y6) +
    (-0.389234) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 * hplus / 4) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤
    y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.053582) * dihY y1 y2 y3 y4 y5 y6 + (-0.020791) * y1 + (-0.06302) * (y2 + y3 + y5 + y6) +
    0.637132 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 * hplus / 4) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤
    y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.053582) * dihY y1 y2 y3 y4 y5 y6 + (-0.013853) * y1 + (-0.062897) * (y2 + y3 + y5 + y6) +
    0.618101 > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) →
    (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus)
    → 2 * Real.pi * (-0.066935) + (0.079693 + (-0.021495) + (-0.021495) + (-0.036704)) * y1 + 2 *
    (0.066241 + (-0.066241)) * y12 + 2 * ((-0.066241) + 0.066241) * y23 + 2 * (0.066241 +
    (-0.066241)) * y34 + 2 * ((-0.066241) + 0.066241) * y41 + ((-0.605497) + 0.685308 + (-0.374549)
    + 0.715304) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤
    y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 /
    2)) + (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + 0.079693 * y1 + 0.066241 * (y2 + y3 + y5 + y6) +
    (-0.605497) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.066935) * dihY y1 y2 y3 y4 y5 y6
    + (-0.021495) * y1 + (-0.066241) * (y2 + y3 + y5 + y6) + 0.685308 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.066935) * dihY y1 y2 y3 y4 y5 y6
    + (-0.021495) * y1 + 0.066241 * (y2 + y3 + y5 + y6) + (-0.374549) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2
    * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.066935) *
    dihY y1 y2 y3 y4 y5 y6 + (-0.036704) * y1 + (-0.066241) * (y2 + y3 + y5 + y6) + 0.715304 > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) →
    (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus)
    → 2 * Real.pi * (-0.066935) + (0.028887 + (-0.021495) + 0.014102 + (-0.021495)) * y1 + 2 *
    (0.066241 + (-0.066241)) * y12 + 2 * ((-0.066241) + 0.066241) * y23 + 2 * (0.066241 +
    (-0.066241)) * y34 + 2 * ((-0.066241) + 0.066241) * y41 + ((-0.477466) + 0.685308 + (-0.472584)
    + 0.685308) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤
    y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 /
    2)) + (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + 0.028887 * y1 + 0.066241 * (y2 + y3 + y5 + y6) +
    (-0.477466) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.066935) * dihY y1 y2 y3 y4 y5 y6
    + (-0.021495) * y1 + (-0.066241) * (y2 + y3 + y5 + y6) + 0.685308 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2
    * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.066935) *
    dihY y1 y2 y3 y4 y5 y6 + 0.014102 * y1 + 0.066241 * (y2 + y3 + y5 + y6) + (-0.472584) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus)
    → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.066935) * dihY y1 y2
    y3 y4 y5 y6 + (-0.021495) * y1 + (-0.066241) * (y2 + y3 + y5 + y6) + 0.685308 > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) →
    (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus)
    → 2 * Real.pi * (-0.066935) + (0.028887 + 0.014102 + (-0.021495) + (-0.021495)) * y1 + 2 *
    ((-0.066241) + 0.066241) * y12 + 2 * (0.066241 + (-0.066241)) * y23 + 2 * ((-0.066241) +
    0.066241) * y34 + 2 * (0.066241 + (-0.066241)) * y41 + (0.582391 + (-0.472584) + 0.685308 +
    (-0.374549)) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤
    y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 /
    2)) + (-0.066935) * dihY y1 y2 y3 y4 y5 y6 + 0.028887 * y1 + (-0.066241) * (y2 + y3 + y5 + y6) +
    0.582391 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2
    * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.066935) *
    dihY y1 y2 y3 y4 y5 y6 + 0.014102 * y1 + 0.066241 * (y2 + y3 + y5 + y6) + (-0.472584) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus)
    → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.066935) * dihY y1 y2
    y3 y4 y5 y6 + (-0.021495) * y1 + (-0.066241) * (y2 + y3 + y5 + y6) + 0.685308 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus)
    → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.066935) * dihY y1 y2
    y3 y4 y5 y6 + (-0.021495) * y1 + 0.066241 * (y2 + y3 + y5 + y6) + (-0.374549) > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (3 * h0 / 2 + 1 * hplus / 2) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y12 → y12
    ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
    y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.070081) + (0.043025 + (-0.014342) + (-0.014342) +
    (-0.014342)) * y1 + 2 * (0.06775 + (-0.06775)) * y12 + 2 * ((-0.06775) + 0.06775) * y23 + 2 *
    (0.06775 + (-0.06775)) * y34 + 2 * ((-0.06775) + 0.06775) * y41 + ((-0.520998) + 0.681778 +
    (-0.402228) + 0.681778) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 2 + 1 * hplus / 2) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (h0 + hplus) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 →
    y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 +
    (bump (y1 / 2) - bump (y4 / 2)) + (-0.070081) * dihY y1 y2 y3 y4 y5 y6 + 0.043025 * y1 + 0.06775
    * (y2 + y3 + y5 + y6) + (-0.520998) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 2 + 1 * hplus / 2) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤
    y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.070081) * dihY y1 y2 y3 y4 y5 y6 + (-0.014342) * y1 + (-0.06775) * (y2 + y3 + y5 + y6) +
    0.681778 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 2 + 1 * hplus / 2) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤
    y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.070081) * dihY y1 y2 y3 y4 y5 y6 + (-0.014342) * y1 + 0.06775 * (y2 + y3 + y5 + y6) +
    (-0.402228) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 2 + 1 * hplus / 2) ≤ y1 → y1 ≤ (h0 + hplus) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤
    y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.070081) * dihY y1 y2 y3 y4 y5 y6 + (-0.014342) * y1 + (-0.06775) * (y2 + y3 + y5 + y6) +
    0.681778 > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y12 → y12 ≤
    (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41
    ≤ (2 * hminus) → 2 * Real.pi * (-0.074623) + (0.079355 + (-0.023711) + (-0.023711) +
    (-0.031932)) * y1 + 2 * (0.068595 + (-0.068595)) * y12 + 2 * ((-0.068595) + 0.068595) * y23 + 2
    * (0.068595 + (-0.068595)) * y34 + 2 * ((-0.068595) + 0.068595) * y41 + ((-0.608613) + 0.719631
    + (-0.37789) + 0.735738) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 *
    hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (h0 + hplus) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤
    (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1
    / 2) - bump (y4 / 2)) + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + 0.079355 * y1 + 0.068595 * (y2 +
    y3 + y5 + y6) + (-0.608613) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 *
    hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 →
    y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + (-0.023711) * y1 + (-0.068595) * (y2 + y3 + y5 + y6) +
    0.719631 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 *
    hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 →
    y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + (-0.023711) * y1 + 0.068595 * (y2 + y3 + y5 + y6) +
    (-0.37789) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 *
    hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 / 4) ≤ y4 → y4 ≤ (1 * hminus / 2 +
    3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
    y6 lmfun + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + (-0.031932) * y1 + (-0.068595) * (y2 + y3 + y5
    + y6) + 0.735738 > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y12 → y12 ≤
    (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41
    ≤ (2 * hminus) → 2 * Real.pi * (-0.074623) + (0.019702 + (-0.023711) + (-0.031932) + 0.035942) *
    y1 + 2 * ((-0.081204) + 0.081204) * y12 + 2 * (0.081204 + (-0.081204)) * y23 + 2 * ((-0.081204)
    + 0.081204) * y34 + 2 * (0.081204 + (-0.081204)) * y41 + (0.740105 + (-0.47876) + 0.836608 +
    (-0.629086)) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 *
    hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (h0 + hplus) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤
    (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1
    / 2) - bump (y4 / 2)) + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + 0.019702 * y1 + (-0.081204) * (y2
    + y3 + y5 + y6) + 0.740105 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 *
    hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 →
    y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + (-0.023711) * y1 + 0.081204 * (y2 + y3 + y5 + y6) +
    (-0.47876) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 *
    hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 / 4) ≤ y4 → y4 ≤ (1 * hminus / 2 +
    3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
    y6 lmfun + (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + (-0.031932) * y1 + (-0.081204) * (y2 + y3 + y5
    + y6) + 0.836608 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (3 * h0 / 2 + 1 * hplus / 2) → (2) ≤ y2 → y2 ≤ (2 *
    hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤ y5 →
    y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.074623) * dihY y1 y2 y3 y4 y5 y6 + 0.035942 * y1 + 0.081204 * (y2 + y3 + y5 + y6) +
    (-0.629086) > 0) ∧
  ox3q1hP25From28

/-- The conjuncts of `ox3q1hP25` for the parameter boxes numbered 14 to 45 (five inequalities per
box). -/
abbrev ox3q1hP25From14 : Prop :=
  (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) →
    (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus)
    → 2 * Real.pi * 0.127166 + ((-0.07331) + 0.23984 + (-0.096981) + (-0.069548)) * y1 + 2 *
    (0.003788 + (-0.003788)) * y12 + 2 * ((-0.003788) + 0.003788) * y23 + 2 * (0.003788 +
    (-0.003788)) * y34 + 2 * ((-0.003788) + 0.003788) * y41 + ((-0.105909) + (-0.767737) + 0.04248 +
    0.032155) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) →
    (2) ≤ y3 → y3 ≤ (2 * hminus) → (h0 + hplus) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 *
    hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2)
    - bump (y4 / 2)) + 0.127166 * dihY y1 y2 y3 y4 y5 y6 + (-0.07331) * y1 + 0.003788 * (y2 + y3 +
    y5 + y6) + (-0.105909) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) →
    (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 *
    hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.127166 * dihY y1
    y2 y3 y4 y5 y6 + 0.23984 * y1 + (-0.003788) * (y2 + y3 + y5 + y6) + (-0.767737) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) →
    (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 *
    hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.127166 * dihY y1
    y2 y3 y4 y5 y6 + (-0.096981) * y1 + 0.003788 * (y2 + y3 + y5 + y6) + 0.04248 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) →
    (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 *
    hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.127166 * dihY y1
    y2 y3 y4 y5 y6 + (-0.069548) * y1 + (-0.003788) * (y2 + y3 + y5 + y6) + 0.032155 > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 → y12
    ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
    y41 ≤ (2 * hminus) → 2 * Real.pi * 0.126777 + ((-0.053069) + 0.196466 + (-0.093532) +
    (-0.049865)) * y1 + 2 * (0.003525 + (-0.003525)) * y12 + 2 * ((-0.003525) + 0.003525) * y23 + 2
    * (0.003525 + (-0.003525)) * y34 + 2 * ((-0.003525) + 0.003525) * y41 + ((-0.142652) +
    (-0.667227) + 0.035622 + (-0.022307)) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (h0 + hplus) → (2) ≤ y5 → y5
    ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
    (y1 / 2) - bump (y4 / 2)) + 0.126777 * dihY y1 y2 y3 y4 y5 y6 + (-0.053069) * y1 + 0.003525 *
    (y2 + y3 + y5 + y6) + (-0.142652) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤
    y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    0.126777 * dihY y1 y2 y3 y4 y5 y6 + 0.196466 * y1 + (-0.003525) * (y2 + y3 + y5 + y6) +
    (-0.667227) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤
    y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    0.126777 * dihY y1 y2 y3 y4 y5 y6 + (-0.093532) * y1 + 0.003525 * (y2 + y3 + y5 + y6) + 0.035622
    > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (1 * h0 / 2 + 3 * hplus / 2) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤
    y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    0.126777 * dihY y1 y2 y3 y4 y5 y6 + (-0.049865) * y1 + (-0.003525) * (y2 + y3 + y5 + y6) +
    (-0.022307) > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y12 → y12
    ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
    y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.0469) + (0.051237 + (-0.014413) + (-0.014413) +
    (-0.02241)) * y1 + 2 * (0.060747 + (-0.060747)) * y12 + 2 * ((-0.060747) + 0.060747) * y23 + 2 *
    (0.060747 + (-0.060747)) * y34 + 2 * ((-0.060747) + 0.060747) * y41 + ((-0.530637) + 0.594377 +
    (-0.377571) + 0.608509) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (h0 + hplus) → (2) ≤ y5 → y5
    ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
    (y1 / 2) - bump (y4 / 2)) + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + 0.051237 * y1 + 0.060747 * (y2
    + y3 + y5 + y6) + (-0.530637) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤
    y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + (-0.060747) * (y2 + y3 + y5 + y6) +
    0.594377 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤
    y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + 0.060747 * (y2 + y3 + y5 + y6) +
    (-0.377571) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 / 4) ≤ y4 → y4 ≤ (1 * hminus /
    2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3
    y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.02241) * y1 + (-0.060747) * (y2 + y3 +
    y5 + y6) + 0.608509 > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y12 → y12
    ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
    y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.0469) + (0.051237 + (-0.014413) + (-0.02241) +
    (-0.014413)) * y1 + 2 * (0.060747 + (-0.060747)) * y12 + 2 * ((-0.060747) + 0.060747) * y23 + 2
    * (0.060747 + (-0.060747)) * y34 + 2 * ((-0.060747) + 0.060747) * y41 + ((-0.530636) + 0.594377
    + (-0.36344) + 0.594377) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (h0 + hplus) → (2) ≤ y5 → y5
    ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
    (y1 / 2) - bump (y4 / 2)) + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + 0.051237 * y1 + 0.060747 * (y2
    + y3 + y5 + y6) + (-0.530636) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤
    y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + (-0.060747) * (y2 + y3 + y5 + y6) +
    0.594377 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 / 4) ≤ y4 → y4 ≤ (1 * hminus /
    2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3
    y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.02241) * y1 + 0.060747 * (y2 + y3 + y5
    + y6) + (-0.36344) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤
    y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + (-0.060747) * (y2 + y3 + y5 + y6) +
    0.594377 > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y12 → y12
    ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
    y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.0469) + (0.051237 + (-0.02241) + (-0.014413) +
    (-0.014413)) * y1 + 2 * (0.060747 + (-0.060747)) * y12 + 2 * ((-0.060747) + 0.060747) * y23 + 2
    * (0.060747 + (-0.060747)) * y34 + 2 * ((-0.060747) + 0.060747) * y41 + ((-0.530637) + 0.608509
    + (-0.377571) + 0.594377) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (h0 + hplus) → (2) ≤ y5 → y5
    ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump
    (y1 / 2) - bump (y4 / 2)) + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + 0.051237 * y1 + 0.060747 * (y2
    + y3 + y5 + y6) + (-0.530637) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 4 + 7 / 4) ≤ y4 → y4 ≤ (1 * hminus /
    2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3
    y4 y5 y6 lmfun + (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.02241) * y1 + (-0.060747) * (y2 + y3 +
    y5 + y6) + 0.608509 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤
    y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + 0.060747 * (y2 + y3 + y5 + y6) +
    (-0.377571) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤
    y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.0469) * dihY y1 y2 y3 y4 y5 y6 + (-0.014413) * y1 + (-0.060747) * (y2 + y3 + y5 + y6) +
    0.594377 > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) →
    (2) ≤ y12 → y12 ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus)
    → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.036939) + (0.050064 + (-0.016688) +
    (-0.016688) + (-0.016688)) * y1 + 2 * ((-0.057593) + 0.057593) * y12 + 2 * (0.057593 +
    (-0.057593)) * y23 + 2 * ((-0.057593) + (-0.057593)) * y34 + 2 * ((-0.057593) + (-0.057593)) *
    y41 + (0.397884 + (-0.362427) + 0.559062 + 0.559062) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) →
    (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (h0 + hplus)
    → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6
    lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.036939) * dihY y1 y2 y3 y4 y5 y6 + 0.050064 *
    y1 + (-0.057593) * (y2 + y3 + y5 + y6) + 0.397884 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) →
    (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 +
    7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
    y6 lmfun + (-0.036939) * dihY y1 y2 y3 y4 y5 y6 + (-0.016688) * y1 + 0.057593 * (y2 + y3 + y5 +
    y6) + (-0.362427) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) →
    (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 +
    7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
    y6 lmfun + (-0.036939) * dihY y1 y2 y3 y4 y5 y6 + (-0.016688) * y1 + (-0.057593) * (y2 + y3 + y5
    + y6) + 0.559062 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (3 * h0 / 4 + 5 * hplus / 4) ≤ y1 → y1 ≤ (1 * h0 / 2 + 3 * hplus / 2) →
    (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 +
    7 / 4) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
    y6 lmfun + (-0.036939) * dihY y1 y2 y3 y4 y5 y6 + (-0.016688) * y1 + (-0.057593) * (y2 + y3 + y5
    + y6) + 0.559062 > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 * hplus / 4) → (2) ≤ y12 → y12
    ≤ (2 * hminus) → (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 →
    y41 ≤ (2 * hminus) → 2 * Real.pi * (-0.049823) + (0.047052 + (-0.015684) + (-0.015684) +
    (-0.015684)) * y1 + 2 * ((-0.061687) + 0.061687) * y12 + 2 * (0.061687 + (-0.061687)) * y23 + 2
    * ((-0.061687) + 0.061687) * y34 + 2 * (0.061687 + (-0.061687)) * y41 + (0.463622 + (-0.379191)
    + 0.607807 + (-0.379191)) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 * hplus / 4) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (3 * h0 / 2 + 1 * hplus / 2) ≤ y4 → y4 ≤ (h0 +
    hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5
    y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2)) + (-0.049823) * dihY y1 y2 y3 y4 y5 y6 + 0.047052
    * y1 + (-0.061687) * (y2 + y3 + y5 + y6) + 0.463622 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 * hplus / 4) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤
    y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.049823) * dihY y1 y2 y3 y4 y5 y6 + (-0.015684) * y1 + 0.061687 * (y2 + y3 + y5 + y6) +
    (-0.379191) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 * hplus / 4) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤
    y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.049823) * dihY y1 y2 y3 y4 y5 y6 + (-0.015684) * y1 + (-0.061687) * (y2 + y3 + y5 + y6) +
    0.607807 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (3 * h0 / 4 + 5 * hplus / 4) → (2) ≤ y2 → y2 ≤
    (2 * hminus) → (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 4 + 7 / 4) → (2) ≤
    y5 → y5 ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
    (-0.049823) * dihY y1 y2 y3 y4 y5 y6 + (-0.015684) * y1 + 0.061687 * (y2 + y3 + y5 + y6) +
    (-0.379191) > 0) ∧
  ox3q1hP25From21

/-- The conjuncts of `ox3q1hP25` for the parameter boxes numbered 7 to 45 (five inequalities per
box). -/
abbrev ox3q1hP25From7 : Prop :=
  (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 → y12 ≤ (2 * hminus) →
    (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus)
    → 2 * Real.pi * (-0.114872) + (0.116669 + 0.08743 + 0.148605 + 0.08743) * y1 + 2 * (0.080919 +
    (-0.080919)) * y12 + 2 * ((-0.080919) + 0.080919) * y23 + 2 * (0.080919 + (-0.080919)) * y34 + 2
    * ((-0.080919) + 0.080919) * y41 + ((-0.7251449999999999) + 0.595546 + (-0.853324) + 0.595546) <
    0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2)
    ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 /
    2)) + (-0.114872) * dihY y1 y2 y3 y4 y5 y6 + 0.116669 * y1 + 0.080919 * (y2 + y3 + y5 + y6) +
    (-0.7251449999999999) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.114872) * dihY y1 y2 y3 y4 y5 y6
    + 0.08743 * y1 + (-0.080919) * (y2 + y3 + y5 + y6) + 0.595546 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.114872) * dihY y1 y2 y3 y4 y5 y6
    + 0.148605 * y1 + 0.080919 * (y2 + y3 + y5 + y6) + (-0.853324) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.114872) * dihY y1 y2 y3 y4 y5 y6
    + 0.08743 * y1 + (-0.080919) * (y2 + y3 + y5 + y6) + 0.595546 > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2)
    ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2
    * Real.pi * 0.129913 + ((-0.09152) + 0.347659 + (-0.105208) + (-0.150931)) * y1 + 2 * (0.002372
    + (-0.002372)) * y12 + 2 * ((-0.002372) + 0.002372) * y23 + 2 * (0.002372 + (-0.002372)) * y34 +
    2 * ((-0.002372) + 0.002372) * y41 + ((-0.034749) + (-1.030425) + 0.072849 + 0.176057) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤
    y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 /
    2)) + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + (-0.09152) * y1 + 0.002372 * (y2 + y3 + y5 + y6) +
    (-0.034749) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1 y2 y3 y4 y5 y6 +
    0.347659 * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + (-1.030425) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1 y2 y3 y4 y5 y6 +
    (-0.105208) * y1 + 0.002372 * (y2 + y3 + y5 + y6) + 0.072849 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) →
    (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1 y2 y3 y4
    y5 y6 + (-0.150931) * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + 0.176057 > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2)
    ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2
    * Real.pi * 0.129913 + (0.340765 + (-0.094917) + (-0.150931) + (-0.094917)) * y1 + 2 * (0.002372
    + (-0.002372)) * y12 + 2 * ((-0.002372) + 0.002372) * y23 + 2 * (0.002372 + (-0.002372)) * y34 +
    2 * ((-0.002372) + 0.002372) * y41 + ((-1.124108) + 0.084866 + 0.138108 + 0.084866) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤
    y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 /
    2)) + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + 0.340765 * y1 + 0.002372 * (y2 + y3 + y5 + y6) +
    (-1.124108) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1 y2 y3 y4 y5 y6 +
    (-0.094917) * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + 0.084866 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) →
    (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1 y2 y3 y4
    y5 y6 + (-0.150931) * y1 + 0.002372 * (y2 + y3 + y5 + y6) + 0.138108 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1 y2 y3 y4 y5 y6 +
    (-0.094917) * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + 0.084866 > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) → (2)
    ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus) → 2
    * Real.pi * 0.129913 + ((-0.09152) + 0.291645 + (-0.105208) + (-0.094917)) * y1 + 2 * (0.002372
    + (-0.002372)) * y12 + 2 * ((-0.002372) + 0.002372) * y23 + 2 * (0.002372 + (-0.002372)) * y34 +
    2 * ((-0.002372) + 0.002372) * y41 + ((-0.034749) + (-0.939234) + 0.072849 + 0.084866) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤
    y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 /
    2)) + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + (-0.09152) * y1 + 0.002372 * (y2 + y3 + y5 + y6) +
    (-0.034749) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) →
    (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1 y2 y3 y4
    y5 y6 + 0.291645 * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + (-0.939234) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1 y2 y3 y4 y5 y6 +
    (-0.105208) * y1 + 0.002372 * (y2 + y3 + y5 + y6) + 0.072849 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * h0) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1 y2 y3 y4 y5 y6 +
    (-0.094917) * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + 0.084866 > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) →
    (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus)
    → 2 * Real.pi * 0.128506 + (0.290371 + (-0.070878) + (-0.097658) + (-0.121835)) * y1 + 2 *
    (0.003287 + (-0.003287)) * y12 + 2 * ((-0.003287) + 0.003287) * y23 + 2 * (0.003287 +
    (-0.003287)) * y34 + 2 * ((-0.003287) + 0.003287) * y41 + ((-1.026581) + 0.033394 + 0.050047 +
    0.13571) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) →
    (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) →
    (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump
    (y4 / 2)) + 0.128506 * dihY y1 y2 y3 y4 y5 y6 + 0.290371 * y1 + 0.003287 * (y2 + y3 + y5 + y6) +
    (-1.026581) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) →
    (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2)
    ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.128506 * dihY y1 y2 y3 y4 y5
    y6 + (-0.070878) * y1 + (-0.003287) * (y2 + y3 + y5 + y6) + 0.033394 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) →
    (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2)
    ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.128506 * dihY y1 y2 y3 y4 y5
    y6 + (-0.097658) * y1 + 0.003287 * (y2 + y3 + y5 + y6) + 0.050047 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) →
    (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5
    ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.128506 *
    dihY y1 y2 y3 y4 y5 y6 + (-0.121835) * y1 + (-0.003287) * (y2 + y3 + y5 + y6) + 0.13571 > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) →
    (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus)
    → 2 * Real.pi * 0.128506 + (0.263591 + (-0.070878) + (-0.121835) + (-0.070878)) * y1 + 2 *
    (0.003287 + (-0.003287)) * y12 + 2 * ((-0.003287) + 0.003287) * y23 + 2 * (0.003287 +
    (-0.003287)) * y34 + 2 * ((-0.003287) + 0.003287) * y41 + ((-0.957343) + 0.033394 + 0.083125 +
    0.033394) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) →
    (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) →
    (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump
    (y4 / 2)) + 0.128506 * dihY y1 y2 y3 y4 y5 y6 + 0.263591 * y1 + 0.003287 * (y2 + y3 + y5 + y6) +
    (-0.957343) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) →
    (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2)
    ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.128506 * dihY y1 y2 y3 y4 y5
    y6 + (-0.070878) * y1 + (-0.003287) * (y2 + y3 + y5 + y6) + 0.033394 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) →
    (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5
    ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.128506 *
    dihY y1 y2 y3 y4 y5 y6 + (-0.121835) * y1 + 0.003287 * (y2 + y3 + y5 + y6) + 0.083125 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) →
    (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 *
    hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.128506 * dihY y1
    y2 y3 y4 y5 y6 + (-0.070878) * y1 + (-0.003287) * (y2 + y3 + y5 + y6) + 0.033394 > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y12 → y12 ≤ (2 * hminus) →
    (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus)
    → 2 * Real.pi * 0.128506 + ((-0.066254) + 0.234791 + (-0.097658) + (-0.070878)) * y1 + 2 *
    (0.003287 + (-0.003287)) * y12 + 2 * ((-0.003287) + 0.003287) * y23 + 2 * (0.003287 +
    (-0.003287)) * y34 + 2 * ((-0.003287) + 0.003287) * y41 + ((-0.104563) + (-0.786309) + 0.050047
    + 0.033394) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) →
    (2) ≤ y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) →
    (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump
    (y4 / 2)) + 0.128506 * dihY y1 y2 y3 y4 y5 y6 + (-0.066254) * y1 + 0.003287 * (y2 + y3 + y5 +
    y6) + (-0.104563) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) →
    (2) ≤ y3 → y3 ≤ (2 * hminus) → (1 * hminus / 2 + 3 / 2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5
    ≤ (2 * hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.128506 *
    dihY y1 y2 y3 y4 y5 y6 + 0.234791 * y1 + (-0.003287) * (y2 + y3 + y5 + y6) + (-0.786309) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) →
    (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 *
    hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.128506 * dihY y1
    y2 y3 y4 y5 y6 + (-0.097658) * y1 + 0.003287 * (y2 + y3 + y5 + y6) + 0.050047 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (h0 + hplus) ≤ y1 → y1 ≤ (2 * hplus) → (2) ≤ y2 → y2 ≤ (2 * hminus) →
    (2) ≤ y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (1 * hminus / 2 + 3 / 2) → (2) ≤ y5 → y5 ≤ (2 *
    hminus) → (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.128506 * dihY y1
    y2 y3 y4 y5 y6 + (-0.070878) * y1 + (-0.003287) * (y2 + y3 + y5 + y6) + 0.033394 > 0) ∧
  ox3q1hP25From14

/-- Linear and nonlinear inequalities used in the page-25 case with three quarter cells and one
half-weight cell. -/
def ox3q1hP25 : Prop :=
  (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 → y12 ≤ (2 * hminus) →
    (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus)
    → 2 * Real.pi * 0.129913 + ((-0.060416) + 0.01764 + 0.045166 + 0.021777) * y1 + 2 * (0.002372 +
    (-0.002372)) * y12 + 2 * ((-0.002372) + 0.002372) * y23 + 2 * (0.002372 + (-0.002372)) * y34 + 2
    * ((-0.002372) + 0.002372) * y41 + ((-0.113134) + (-0.198777) + (-0.306092) + (-0.259166)) < 0)
    ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤
    y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 /
    2)) + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + (-0.060416) * y1 + 0.002372 * (y2 + y3 + y5 + y6) +
    (-0.113134) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1 y2 y3 y4 y5 y6 +
    0.01764 * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + (-0.198777) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1 y2 y3 y4 y5 y6 +
    0.045166 * y1 + 0.002372 * (y2 + y3 + y5 + y6) + (-0.306092) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) →
    (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1 y2 y3 y4
    y5 y6 + 0.021777 * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + (-0.259166) > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 → y12 ≤ (2 * hminus) →
    (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus)
    → 2 * Real.pi * 0.129699 + ((-0.060316) + 0.019214 + 0.021887 + 0.019214) * y1 + 2 * (0.002264 +
    (-0.002264)) * y12 + 2 * ((-0.002264) + 0.002264) * y23 + 2 * (0.002264 + (-0.002264)) * y34 + 2
    * ((-0.002264) + 0.002264) * y41 + ((-0.112116) + (-0.203309) + (-0.29619) + (-0.203309)) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤
    y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 /
    2)) + 0.129699 * dihY y1 y2 y3 y4 y5 y6 + (-0.060316) * y1 + 0.002264 * (y2 + y3 + y5 + y6) +
    (-0.112116) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129699 * dihY y1 y2 y3 y4 y5 y6 +
    0.019214 * y1 + (-0.002264) * (y2 + y3 + y5 + y6) + (-0.203309) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) →
    (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129699 * dihY y1 y2 y3 y4
    y5 y6 + 0.021887 * y1 + 0.002264 * (y2 + y3 + y5 + y6) + (-0.29619) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129699 * dihY y1 y2 y3 y4 y5 y6 +
    0.019214 * y1 + (-0.002264) * (y2 + y3 + y5 + y6) + (-0.203309) > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 → y12 ≤ (2 * hminus) →
    (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus)
    → 2 * Real.pi * 0.129913 + ((-0.060416) + 0.021777 + 0.045166 + 0.01764) * y1 + 2 * (0.002372 +
    (-0.002372)) * y12 + 2 * ((-0.002372) + 0.002372) * y23 + 2 * (0.002372 + (-0.002372)) * y34 + 2
    * ((-0.002372) + 0.002372) * y41 + ((-0.113134) + (-0.259166) + (-0.306092) + (-0.198777)) < 0)
    ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤
    y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 /
    2)) + 0.129913 * dihY y1 y2 y3 y4 y5 y6 + (-0.060416) * y1 + 0.002372 * (y2 + y3 + y5 + y6) +
    (-0.113134) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) →
    (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1 y2 y3 y4
    y5 y6 + 0.021777 * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + (-0.259166) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1 y2 y3 y4 y5 y6 +
    0.045166 * y1 + 0.002372 * (y2 + y3 + y5 + y6) + (-0.306092) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.129913 * dihY y1 y2 y3 y4 y5 y6 +
    0.01764 * y1 + (-0.002372) * (y2 + y3 + y5 + y6) + (-0.198777) > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 → y12 ≤ (2 * hminus) →
    (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus)
    → 2 * Real.pi * (-0.114872) + (0.133539 + 0.148605 + 0.08743 + 0.148605) * y1 + 2 * ((-0.080919)
    + 0.080919) * y12 + 2 * (0.080919 + (-0.080919)) * y23 + 2 * ((-0.080919) + 0.080919) * y34 + 2
    * (0.080919 + (-0.080919)) * y41 + (0.532524 + (-0.855148) + 0.593722 + (-0.855148)) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2 * h0) ≤ y4 → y4 ≤ (2 * hplus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤
    y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 /
    2)) + (-0.114872) * dihY y1 y2 y3 y4 y5 y6 + 0.133539 * y1 + (-0.080919) * (y2 + y3 + y5 + y6) +
    0.532524 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.114872) * dihY y1 y2 y3 y4 y5 y6
    + 0.148605 * y1 + 0.080919 * (y2 + y3 + y5 + y6) + (-0.855148) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.114872) * dihY y1 y2 y3 y4 y5 y6
    + 0.08743 * y1 + (-0.080919) * (y2 + y3 + y5 + y6) + 0.593722 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + (-0.114872) * dihY y1 y2 y3 y4 y5 y6
    + 0.148605 * y1 + 0.080919 * (y2 + y3 + y5 + y6) + (-0.855148) > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 → y12 ≤ (2 * hminus) →
    (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus)
    → 2 * Real.pi * 0.065103 + ((-0.008732) + 0.072591 + 0.042651 + 0.055356) * y1 + 2 *
    ((-0.024884) + 0.024884) * y12 + 2 * (0.024884 + (-0.024884)) * y23 + 2 * ((-0.024884) +
    0.024884) * y34 + 2 * (0.024884 + (-0.024884)) * y41 + (0.097156 + (-0.464803) + 0.008797 +
    (-0.458108)) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2)
    ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 /
    2)) + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.008732) * y1 + (-0.024884) * (y2 + y3 + y5 + y6) +
    0.097156 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4 y5 y6 +
    0.072591 * y1 + 0.024884 * (y2 + y3 + y5 + y6) + (-0.464803) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4 y5 y6 +
    0.042651 * y1 + (-0.024884) * (y2 + y3 + y5 + y6) + 0.008797 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) →
    (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4
    y5 y6 + 0.055356 * y1 + 0.024884 * (y2 + y3 + y5 + y6) + (-0.458108) > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 → y12 ≤ (2 * hminus) →
    (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus)
    → 2 * Real.pi * 0.065103 + ((-0.029778) + 0.072591 + 0.055356 + 0.072591) * y1 + 2 *
    ((-0.027449) + 0.027449) * y12 + 2 * (0.027449 + (-0.027449)) * y23 + 2 * ((-0.027449) +
    0.027449) * y34 + 2 * (0.027449 + (-0.027449)) * y41 + (0.170713 + (-0.485323) + (-0.039438) +
    (-0.485323)) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2)
    ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 /
    2)) + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.029778) * y1 + (-0.027449) * (y2 + y3 + y5 + y6) +
    0.170713 > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4 y5 y6 +
    0.072591 * y1 + 0.027449 * (y2 + y3 + y5 + y6) + (-0.485323) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) →
    (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4
    y5 y6 + 0.055356 * y1 + (-0.027449) * (y2 + y3 + y5 + y6) + (-0.039438) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4 y5 y6 +
    0.072591 * y1 + 0.027449 * (y2 + y3 + y5 + y6) + (-0.485323) > 0) ∧
  (∀ y1 y12 y23 y34 y41 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y12 → y12 ≤ (2 * hminus) →
    (2) ≤ y23 → y23 ≤ (2 * hminus) → (2) ≤ y34 → y34 ≤ (2 * hminus) → (2) ≤ y41 → y41 ≤ (2 * hminus)
    → 2 * Real.pi * 0.065103 + ((-0.008732) + 0.055356 + 0.072591 + 0.037947) * y1 + 2 * (0.025458 +
    (-0.025458)) * y12 + 2 * ((-0.025458) + 0.025458) * y23 + 2 * (0.025458 + (-0.025458)) * y34 + 2
    * ((-0.025458) + 0.025458) * y41 + ((-0.30558) + (-0.055371) + (-0.469389) + 0.025236) < 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2 * hminus) ≤ y4 → y4 ≤ (2 * h0) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2)
    ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 /
    2)) + 0.065103 * dihY y1 y2 y3 y4 y5 y6 + (-0.008732) * y1 + 0.025458 * (y2 + y3 + y5 + y6) +
    (-0.30558) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (hminus + 1) ≤ y4 → y4 ≤ (2 * hminus) → (2) ≤ y5 → y5 ≤ (2 * hminus) →
    (2) ≤ y6 → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4
    y5 y6 + 0.055356 * y1 + (-0.025458) * (y2 + y3 + y5 + y6) + (-0.055371) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4 y5 y6 +
    0.072591 * y1 + 0.025458 * (y2 + y3 + y5 + y6) + (-0.469389) > 0) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, (2 * hminus) ≤ y1 → y1 ≤ (2 * h0) → (2) ≤ y2 → y2 ≤ (2 * hminus) → (2) ≤
    y3 → y3 ≤ (2 * hminus) → (2) ≤ y4 → y4 ≤ (hminus + 1) → (2) ≤ y5 → y5 ≤ (2 * hminus) → (2) ≤ y6
    → y6 ≤ (2 * hminus) → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.065103 * dihY y1 y2 y3 y4 y5 y6 +
    0.037947 * y1 + (-0.025458) * (y2 + y3 + y5 + y6) + 0.025236 > 0) ∧
  ox3q1hP25From7

/-- Squared circumradius in the squared-edge coordinates used for the page-25 formulas. -/
noncomputable def rad2XP25 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := rad2X x1 x2 x3 x4 x5 x6

/-- Squared circumradius evaluated from the six ordinary edge lengths. -/
noncomputable def rad2YP25 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  rad2XP25 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)

open Classical in
/-- Difference of the bump weights at the first and opposite half-edge lengths. -/
noncomputable def betaBumpAYP25 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  (if criticalEdgeY y1 then (1:ℝ) else 0) * (if y2 < 2 * hminus then (1:ℝ) else 0) *
  (if y3 < 2 * hminus then (1:ℝ) else 0) * (if criticalEdgeY y4 then (1:ℝ) else 0) *
  (if y5 < 2 * hminus then (1:ℝ) else 0) * (if y6 < 2 * hminus then (1:ℝ) else 0) *
  (bump (y1 / 2) - bump (y4 / 2))

/-- Weighted solid-angle and edge terms subtracted from tetrahedral volume in the score. -/
noncomputable def vol4fP25 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) : ℝ :=
  (2 * mm1 / Real.pi) * (solY y1 y2 y3 y4 y5 y6 + solY y1 y5 y6 y4 y2 y3 +
      solY y4 y5 y3 y1 y2 y6 + solY y4 y2 y6 y1 y5 y3) -
    (8 * mm2 / Real.pi) * (f (y1 / 2) * dihY y1 y2 y3 y4 y5 y6 +
      f (y2 / 2) * dihY y2 y3 y1 y5 y6 y4 + f (y3 / 2) * dihY y3 y1 y2 y6 y4 y5 +
      f (y4 / 2) * dihY y4 y3 y5 y1 y6 y2 + f (y5 / 2) * dihY y5 y1 y6 y2 y4 y3 +
      f (y6 / 2) * dihY y6 y1 y5 y3 y4 y2)

/-- Tetrahedral volume minus the page-25 weighted score terms. -/
noncomputable def gamma4fgcyP25 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) : ℝ :=
  volY y1 y2 y3 y4 y5 y6 - vol4fP25 y1 y2 y3 y4 y5 y6 f

/-- Finiteness and exact cardinality of a set of vertices. -/
def HasSizeP25 (s : Set V3) (n : ℕ) : Prop := s.Finite ∧ s.ncard = n

/-- Leaf vertices adjacent to the first two vertices that give a four-cell in one orientation. -/
def sLeaf (V : Set V3) (ul : List V3) : Set V3 :=
  {u | leaf V [elV ul 0, elV ul 1, u] ∧
    (ccKe V [elV ul 0, elV ul 1, u] = 4 ∨ ccKe V [elV ul 1, elV ul 0, u] = 4)}

/-- Sum of the weighted scores and bump contributions for Marchal cells in the given wedge. -/
noncomputable def ggMcell (V : Set V3) (f : ℕ → V3) (u0 u1 : V3) (i : ℕ) : ℝ :=
  setSum {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
    X ⊆ wedgeGe u0 u1 (f i) (f (i + 1))} fun X =>
      gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X

/-- Sum of dihedral angles of Marchal cells in the given wedge, measured about its spine. -/
noncomputable def azimMcell (V : Set V3) (f : ℕ → V3) (u0 u1 : V3) (i : ℕ) : ℝ :=
  setSum {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
    X ⊆ wedgeGe u0 u1 (f i) (f (i + 1))} fun X => dihX V X (u0, u1)

/-- Collect the azimuth and score sums for the cyclic wedges into the real entries of the
cluster data. -/
noncomputable def ccDataV8 (V : Set V3) (f : ℕ → V3) (u0 u1 : V3) : CcV11 where
  ccReals :=
    [azimMcell V f u0 u1, ggMcell V f u0 u1,
     fun i => gammaX V (ccCell V [u0, u1, f i]) lmfun * criticalWeight V (ccCell V [u0, u1, f i]),
     fun i => gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
       criticalWeight V (ccCell V [u1, u0, f (i + 1)])]
  ccBools :=
    [fun i => dist (f i) (f (i + 1)) < 2 * hminus,
     fun i => 2 * hminus ≤ dist (f i) (f (i + 1)) ∧ dist (f i) (f (i + 1)) ≤ 2 * hplus,
     fun i => 2 * hplus < dist (f i) (f (i + 1)),
     fun i => dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus,
     fun i => hl [u0, u1, f i] < 1.34,
     fun i => ∃ ul, barV V 3 ul ∧ {u0, u1} ∈ edgeX V (mcell4 V ul) ∧
       mcell4 V ul ⊆ wedgeGe u0 u1 (f i) (f (i + 1))]
  ccCard := (sLeaf V [u0, u1]).ncard

/-- Cyclic enumeration of the leaf set ordered by azimuth from the starting direction. -/
def leafRank (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3) : Prop :=
  f '' (univ : Set ℕ) = sLeaf V ul ∧ (∀ i, f (i + n) = f i) ∧
    ∀ i j, i < n → j < n → i < j →
      azim (elV ul 0) (elV ul 1) w0 (f i) < azim (elV ul 0) (elV ul 1) w0 (f j)

/-- Some Marchal four-cell with the prescribed spine lies inside the indexed wedge. -/
def cc4 (V : Set V3) (u0 u1 : V3) (f : ℕ → V3) (i : ℕ) : Prop :=
  ∃ ul, barV V 3 ul ∧ {u0, u1} ∈ edgeX V (mcell4 V ul) ∧
    mcell4 V ul ⊆ wedgeGe u0 u1 (f i) (f (i + 1))

open Classical in
theorem CARD_INSERT_INTER {α : Type*} (a : α) (A B : Set α) (hB : B.Finite) :
    Set.ncard ((insert a A) ∩ B) =
      if a ∈ B ∧ a ∉ A then Set.ncard (A ∩ B) + 1 else Set.ncard (A ∩ B) := by
  by_cases h1 : a ∈ B ∧ a ∉ A
  · have hset : (insert a A) ∩ B = insert a (A ∩ B) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff]; constructor
      · rintro ⟨rfl | hx, hxB⟩; exacts [Or.inl rfl, Or.inr ⟨hx, hxB⟩]
      · rintro (rfl | ⟨hxA, hxB⟩); exacts [⟨Or.inl rfl, h1.1⟩, ⟨Or.inr hxA, hxB⟩]
    rw [hset, Set.ncard_insert_of_notMem (fun (hm : a ∈ A ∩ B) => h1.2 hm.1)
      (hB.subset Set.inter_subset_right), ite_eq_left h1]
  · have hset : (insert a A) ∩ B = A ∩ B := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff]; constructor
      · rintro ⟨rfl | hx, hxB⟩
        · exact ⟨Classical.byContradiction fun hc => h1 ⟨hxB, hc⟩, hxB⟩
        · exact ⟨hx, hxB⟩
      · rintro ⟨hx, hxB⟩; exact ⟨Or.inr hx, hxB⟩
    rw [hset, ite_eq_right h1]

theorem CARD4_IN_PAIRS {α : Type*} (a b c d e f : α)
    (h4 : Nat.card ({a, b, c, d} : Set α) = 4) (heq : ({a, b, c, d} : Set α) = {a, b, e, f}) :
    ({c, d} : Set α) = {e, f} := by
  have hne : ∀ x y z w : α, ({x, y, z, w} : Set α).ncard = 4 → w ≠ x ∧ w ≠ y := fun x y z w h => by
    have h3 : ({x, y, z} : Set α).ncard ≤ 3 :=
      (Set.ncard_insert_le x _).trans (Nat.add_le_add_right
        ((Set.ncard_insert_le y _).trans (by simp)) 1)
    refine ⟨fun hwx => ?_, fun hwy => ?_⟩
    · rw [show ({x, y, z, w} : Set α) = {x, y, z} by subst hwx; ext q; simp; grind] at h; omega
    · rw [show ({x, y, z, w} : Set α) = {x, y, z} by subst hwy; ext q; simp; grind] at h; omega
  have h4' : ({a, b, e, f} : Set α).ncard = 4 := heq ▸ h4
  have hswap1 : ({a, b, d, c} : Set α).ncard = 4 := by
    rwa [show ({a, b, d, c} : Set α) = {a, b, c, d} by ext q; simp; grind]
  have hswap2 : ({a, b, f, e} : Set α).ncard = 4 := by
    rwa [show ({a, b, f, e} : Set α) = {a, b, e, f} by ext q; simp; grind]
  obtain ⟨hca, hcb⟩ := hne a b d c hswap1
  obtain ⟨hda, hdb⟩ := hne a b c d h4
  obtain ⟨hea, heb⟩ := hne a b f e hswap2
  obtain ⟨hfa, hfb⟩ := hne a b e f h4'
  ext q
  have hq : q ∈ ({a, b, c, d} : Set α) ↔ q ∈ ({a, b, e, f} : Set α) := by rw [heq]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
  grind

theorem BARV3_SET_OF_LIST4 (V : Set V3) (ul : List V3) (_hp : Packing V) (hb : barV V 3 ul) :
    (ul.toFinset : Set V3) = {elV ul 0, elV ul 1, elV ul 2, elV ul 3} := by
  rcases ul with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨e, t⟩⟩⟩⟩⟩
  · exact absurd hb.1 (by simp)
  · exact absurd hb.1 (by simp)
  · exact absurd hb.1 (by simp)
  · exact absurd hb.1 (by simp)
  · ext x; simp [elV]
  · exact absurd hb.1 (by simp)

theorem STRICT_SORT_FINITE {α : Type*} [Nonempty α] {lt : α → α → Prop} (s : Set α) (n : ℕ)
    (hirr : ∀ x y, x ∈ s → y ∈ s → lt x y → lt y x → x = y)
    (htr : ∀ x y z, x ∈ s → y ∈ s → z ∈ s → lt x y → lt y z → lt x z)
    (hs : s.Finite ∧ s.ncard = n) :
    ∃ f : ℕ → α, s = f '' Set.Icc 1 n ∧
      ∀ j k, j ∈ Set.Icc 1 n → k ∈ Set.Icc 1 n → j < k → ¬lt (f k) (f j) := by
  let mu : α → ℕ := fun x => Set.ncard {z : α | z ∈ s ∧ lt z x ∧ z ≠ x}
  have key : ∀ x y : α, x ∈ s → y ∈ s → lt x y → x ≠ y → mu x < mu y := fun x y hx hy hxy hne =>
    Set.ncard_lt_ncard ⟨fun z hz => ⟨hz.1, htr z x y hz.1 hx hy hz.2.1 hxy,
      fun hzy => hz.2.2 (hzy.trans (hirr x y hx hy hxy (hzy ▸ hz.2.1)).symm)⟩,
      fun hcon => (hcon ⟨hx, hxy, hne⟩).2.2 rfl⟩ (hs.1.subset fun z hz => hz.1)
  have : Std.Total (fun a b => mu a ≤ mu b) := ⟨fun a b => Nat.le_total (mu a) (mu b)⟩
  have : IsTrans α (fun a b => mu a ≤ mu b) := ⟨fun _ _ _ => le_trans⟩
  let l0 : List α := hs.1.toFinset.toList
  let l : List α := l0.insertionSort (fun a b => mu a ≤ mu b)
  have hperm := List.perm_insertionSort (fun a b => mu a ≤ mu b) l0
  have hlen : l.length = n := by
    rw [hperm.length_eq, Finset.length_toList, ← Set.ncard_eq_toFinset_card s hs.1, hs.2]
  have hmem : ∀ a, a ∈ l ↔ a ∈ s := fun a => by
    rw [List.mem_insertionSort, Finset.mem_toList, hs.1.mem_toFinset]
  have hlnd : l.Nodup := hperm.nodup_iff.mpr hs.1.toFinset.nodup_toList
  have hpair : l.Pairwise (fun a b => mu a ≤ mu b) := List.pairwise_insertionSort _ l0
  refine ⟨fun i => l.getD (i - 1) (Classical.choice inferInstance), ?_, ?_⟩
  · ext x; constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hmem x).mpr hx)
      exact ⟨i + 1, ⟨by omega, by omega⟩, by
        dsimp only; rw [Nat.add_sub_cancel, List.getD_eq_getElem l _ hi]⟩
    · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
      have hilt : i - 1 < l.length := by omega
      dsimp only; rw [List.getD_eq_getElem l _ hilt]
      exact (hmem _).mp (List.getElem_mem hilt)
  · rintro j k ⟨hj1, hjn⟩ ⟨hk1, hkn⟩ hjk hlt
    have hjlt : j - 1 < l.length := by omega
    have hklt : k - 1 < l.length := by omega
    dsimp only at hlt
    rw [List.getD_eq_getElem l _ hklt, List.getD_eq_getElem l _ hjlt] at hlt
    have hne' : l[k - 1] ≠ l[j - 1] := fun hc => by
      have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hlnd
        (show l[(⟨k - 1, hklt⟩ : Fin l.length).val] = l[(⟨j - 1, hjlt⟩ : Fin l.length).val] from
          hc))
      dsimp only at this; omega
    have hge := List.pairwise_iff_getElem.mp hpair (j - 1) (k - 1) hjlt hklt (by omega)
    have hmut := key _ _ ((hmem _).mp (List.getElem_mem hklt)) ((hmem _).mp (List.getElem_mem hjlt))
      hlt hne'
    omega

theorem MOD_INJ1_ALT_p25 {k n : ℕ} (_hn : n ≠ 0) (hk : k < n) (hk0 : k ≠ 0) (x : ℕ) :
    x % n ≠ (x + k) % n := fun h => by
  have hdvd : n ∣ x + k - x := (Nat.modEq_iff_dvd' (Nat.le_add_right x k)).mp h
  rw [Nat.add_sub_cancel_left] at hdvd
  have := Nat.le_of_dvd (by omega) hdvd; omega

private theorem p25_periodic_mul {α : Type*} {f : ℕ → α} {n : ℕ} (h : periodic f n)
    (k i : ℕ) : f (i + n * k) = f i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, h, ih]

theorem p25_f_mod {α : Type*} {f : ℕ → α} {n : ℕ} (h : periodic f n) (i : ℕ) : f (i % n) = f i := by
  rw [← p25_periodic_mul h (i / n) (i % n), Nat.mod_add_div]

/-- Image of `{i | i < n}` under an `n`-periodic sequence equals its full range. -/
theorem PERIODIC_IMAGE {α : Type*} {f : ℕ → α} {n : ℕ} (hn : n ≠ 0) (h : periodic f n) :
    f '' {i | i < n} = f '' (univ : Set ℕ) := by
  ext y; constructor
  · rintro ⟨i, _, rfl⟩; exact ⟨i, Set.mem_univ _, rfl⟩
  · rintro ⟨i, _, rfl⟩; exact ⟨i % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn), p25_f_mod h i⟩

/-- Reduces an index `i` modulo period `n ≥ 1` while preserving `f i` and `f (i + 1)`. -/
theorem PERIODIC_REDUCE_MOD {α : Type*} {f : ℕ → α} {n : ℕ} (hn : 1 ≤ n)
    (h : periodic f n) (i : ℕ) : ∃ j, j < n ∧ f i = f j ∧ f (i + 1) = f (j + 1) := by
  have h1 := Nat.mod_add_div i n
  refine ⟨i % n, Nat.mod_lt i (by omega), (p25_f_mod h i).symm, ?_⟩
  rw [show i + 1 = i % n + 1 + n * (i / n) by omega, p25_periodic_mul h]

/-- Equal residues modulo period `n` give equal values under an `n`-periodic map `f`. -/
theorem PERIODIC_EQ_IMAGE {α : Type*} {f : ℕ → α} {n : ℕ} (_hn : n ≠ 0)
    (h : periodic f n) {i j : ℕ} (hm : i % n = j % n) : f i = f j := by
  rw [← p25_f_mod h i, hm, p25_f_mod h j]

theorem F_SUC_PRE {α : Type*} {f : ℕ → α} {n : ℕ} (hn : n ≠ 0) (h : periodic f n) (i : ℕ) :
    f (i + n - 1 + 1) = f i := by
  rw [show i + n - 1 + 1 = i + n by omega, h]

theorem F_DEMOD {α : Type*} {f : ℕ → α} {n : ℕ} (h : periodic f n) (_hn : 1 < n) (i : ℕ) :
    f (i % n) = f i ∧ f (i % n + 1) = f (i + 1) := by
  have h1 := Nat.mod_add_div i n
  exact ⟨p25_f_mod h i, by rw [show i + 1 = i % n + 1 + n * (i / n) by omega, p25_periodic_mul h]⟩

theorem p25_affineSpan_three_ne_top (x v u : V3) : (affineSpan ℝ ({x, v, u} : Set V3)) ≠ ⊤ := by
  intro h
  have hvs : vectorSpan ℝ ({x, v, u} : Set V3) = Submodule.span ℝ ({v - x, u - x} : Set V3) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (show x ∈ ({x, v, u} : Set V3) by simp)]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro p ⟨q, rfl | rfl | rfl, rfl⟩
      · simp
      · exact Submodule.subset_span (Or.inl rfl)
      · exact Submodule.subset_span (Or.inr rfl)
    · rintro p (rfl | rfl)
      · exact Submodule.subset_span ⟨v, by simp, rfl⟩
      · exact Submodule.subset_span ⟨u, by simp, rfl⟩
  have hle : Module.finrank ℝ (Submodule.span ℝ ({v - x, u - x} : Set V3)) ≤ 2 := by
    have h2 := finrank_span_finset_le_card (R := ℝ) ({v - x, u - x} : Finset V3)
    unfold Set.finrank at h2
    rw [show (({v - x, u - x} : Finset V3) : Set V3) = {v - x, u - x} by simp] at h2
    exact h2.trans ((Finset.card_insert_le _ _).trans (by simp))
  have hdir : (affineSpan ℝ ({x, v, u} : Set V3)).direction = ⊤ :=
    h ▸ AffineSubspace.direction_top ℝ V3 V3
  rw [← hvs, ← direction_affineSpan, hdir, finrank_top] at hle
  norm_num at hle

/-- HOL `NULLSET_AFF_2_1`: any 2-dimensional cone `affGe {x, y} {z}` in `ℝ³` has Lebesgue measure
zero. -/
theorem NULLSET_AFF_2_1 (x y z : V3) : nullSet (affGe {x, y} {z}) := by
  have hsub : affGe ({x, y} : Set V3) {z} ⊆ (affineSpan ℝ ({x, y, z} : Set V3) : Set V3) := by
    rintro v ⟨f, hfin, rfl, -, hone⟩
    have hmem : ∀ w ∈ hfin.toFinset, w ∈ (affineSpan ℝ ({x, y, z} : Set V3) : Set V3) :=
      fun w hw => subset_affineSpan ℝ _ (by
        have := hfin.mem_toFinset.mp hw; simp only [Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff] at this ⊢; tauto)
    obtain ⟨b, hb⟩ := Finset.nonempty_of_sum_ne_zero (by rw [hone]; exact one_ne_zero)
    have hdir : ∑ w ∈ hfin.toFinset, f w • (w - b) ∈ (affineSpan ℝ ({x, y, z} : Set V3)).direction
      :=
      Submodule.sum_mem _ fun w hw => Submodule.smul_mem _ _
        (AffineSubspace.vsub_mem_direction (hmem w hw) (hmem b hb))
    have hrew : ∑ w ∈ hfin.toFinset, f w • w = (∑ w ∈ hfin.toFinset, f w • (w - b)) +ᵥ b := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hone, one_smul, vadd_eq_add]
      abel
    rw [hrew]; exact AffineSubspace.vadd_mem_of_mem_direction hdir (hmem b hb)
  exact measure_mono_null hsub
    (MeasureTheory.Measure.addHaar_affineSubspace volume _ (p25_affineSpan_three_ne_top x y z))

theorem coplanar_delta_y (u0 u1 u2 u3 : V3) :
    ¬ Coplanar ({u0, u1, u2, u3} : Set V3) ↔
      0 < deltaY (dist u0 u1) (dist u0 u2) (dist u0 u3) (dist u2 u3)
        (dist u1 u3) (dist u1 u2) := by
  rw [show deltaY (dist u0 u1) (dist u0 u2) (dist u0 u3) (dist u2 u3) (dist u1 u3) (dist u1 u2) =
      deltaP (dist u0 u1 ^ 2) (dist u0 u2 ^ 2) (dist u0 u3 ^ 2)
        (dist u1 u2 ^ 2) (dist u1 u3 ^ 2) (dist u2 u3 ^ 2) by
    simp only [deltaY, pow_two, delta_delta_x], POS_EQ_NOT_COPLANANR, coplanar_eq_coplanar_alt]

private theorem p25_radv_etay_core (u0 u1 u2 : V3) (hnc : ¬ Collinear3 u0 u1 u2)
    (haff : ¬ affineDependent ({u0, u1, u2} : Set V3)) (h01 : u0 ≠ u1) :
    radV ({u0, u1, u2} : Set V3) =
      Real.sqrt ((dist u0 u1 * dist u0 u1) * (dist u0 u2 * dist u0 u2)
          * (dist u1 u2 * dist u1 u2)
        / upsX (dist u0 u1 * dist u0 u1) (dist u0 u2 * dist u0 u2)
          (dist u1 u2 * dist u1 u2)) := by
  have hexp : ∀ (r s : ℝ) (x y : V3), inner ℝ (r • x + s • y) (r • x + s • y) =
      r * r * inner ℝ x x + 2 * r * s * inner ℝ x y + s * s * inner ℝ y y := fun r s x y => by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm y x]; ring
  obtain ⟨gaa, hga⟩ : ∃ x, x = inner ℝ (u1 - u0) (u1 - u0) := ⟨_, rfl⟩
  obtain ⟨gbb, hgb⟩ : ∃ x, x = inner ℝ (u2 - u0) (u2 - u0) := ⟨_, rfl⟩
  obtain ⟨gab, hgc⟩ : ∃ x, x = inner ℝ (u1 - u0) (u2 - u0) := ⟨_, rfl⟩
  obtain ⟨gde, hgd⟩ : ∃ x, x = gaa * gbb - gab * gab := ⟨_, rfl⟩
  have dA : gaa = dist u0 u1 * dist u0 u1 := by
    rw [hga, real_inner_self_eq_norm_sq, dist_eq_norm, show (u0 : V3) - u1 = -(u1 - u0) by abel,
      norm_neg, pow_two]
  have dB : gbb = dist u0 u2 * dist u0 u2 := by
    rw [hgb, real_inner_self_eq_norm_sq, dist_eq_norm, show (u0 : V3) - u2 = -(u2 - u0) by abel,
      norm_neg, pow_two]
  have hCc : dist u1 u2 * dist u1 u2 = gaa + gbb - 2 * gab := by
    rw [dist_eq_norm, ← pow_two, ← real_inner_self_eq_norm_sq,
      show (u1 : V3) - u2 = (1 : ℝ) • (u1 - u0) + (-1 : ℝ) • (u2 - u0) by
        rw [one_smul, neg_one_smul]; abel, hexp, ← hga, ← hgb, ← hgc]; ring
  have hApos : 0 < gaa := dA.symm ▸ mul_pos (dist_pos.2 h01) (dist_pos.2 h01)
  have hDpos : 0 < gde := by
    have hbna : (1 : ℝ) • (u2 - u0) + (-(gab / gaa)) • (u1 - u0) ≠ 0 := fun hz => by
      have hbpara : u2 - u0 = (gab / gaa) • (u1 - u0) := by
        have := congrArg (· + (gab / gaa) • (u1 - u0)) hz; simpa [one_smul, neg_smul] using this
      refine hnc (show Collinear ℝ ({u0, u1, u2} : Set V3) from ?_)
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨u0, u1 - u0, fun x hx => ?_⟩
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨gab / gaa, by rw [← hbpara, vadd_eq_add]; abel⟩
    have hpos : 0 < gbb - gab * gab / gaa := by
      have hp : 0 < inner ℝ ((1 : ℝ) • (u2 - u0) + (-(gab / gaa)) • (u1 - u0))
          ((1 : ℝ) • (u2 - u0) + (-(gab / gaa)) • (u1 - u0)) := by
        rw [real_inner_self_eq_norm_sq]; exact sq_pos_iff.2 (norm_ne_zero_iff.mpr hbna)
      rw [hexp, real_inner_comm (u1 - u0) (u2 - u0), ← hgb, ← hgc, ← hga] at hp
      have heq : 1 * 1 * gbb + 2 * 1 * -(gab / gaa) * gab + -(gab / gaa) * -(gab / gaa) * gaa =
          gbb - gab * gab / gaa := by field_simp; ring
      linarith
    have : gab * gab < gaa * gbb := by
      have := (div_lt_iff₀ hApos).mp (show gab * gab / gaa < gbb by linarith); linarith
    rw [hgd]; linarith
  have hDne : gde ≠ 0 := hDpos.ne'
  obtain ⟨al, hal⟩ : ∃ x, x = gbb * (gaa - gab) / (2 * gde) := ⟨_, rfl⟩
  obtain ⟨be, hbe⟩ : ∃ x, x = gaa * (gbb - gab) / (2 * gde) := ⟨_, rfl⟩
  have k1 : 2 * (gaa * al + gab * be) = gaa := by rw [hal, hbe]; field_simp; rw [hgd]; ring
  have k2 : 2 * (gab * al + gbb * be) = gbb := by rw [hal, hbe]; field_simp; rw [hgd]; ring
  set q : V3 := (al • (u1 - u0) + be • (u2 - u0)) +ᵥ u0
  have hqmem : q ∈ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) := by
    refine AffineSubspace.vadd_mem_of_mem_direction ?_ (subset_affineSpan ℝ _ (by simp))
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (show u0 ∈ ({u0, u1, u2} : Set V3)
      by simp)]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u1, by simp, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u2, by simp, rfl⟩))
  have n0 : ‖q - u0‖ ^ 2 = al * (gaa * al + gab * be) + be * (gab * al + gbb * be) := by
    rw [show q - u0 = al • (u1 - u0) + be • (u2 - u0) by simp only [q, vadd_eq_add]; abel,
      ← real_inner_self_eq_norm_sq, hexp, ← hga, ← hgb, ← hgc]; ring
  have n1 : ‖q - u1‖ ^ 2 = al * (gaa * al + gab * be) + be * (gab * al + gbb * be) := by
    rw [show q - u1 = (al - 1) • (u1 - u0) + be • (u2 - u0) by
        rw [sub_smul, one_smul]; simp only [q, vadd_eq_add]; abel,
      ← real_inner_self_eq_norm_sq, hexp, ← hga, ← hgb, ← hgc]
    calc _ = al * (gaa * al + gab * be) + be * (gab * al + gbb * be) - (2 * (gaa * al + gab * be) -
      gaa) := by ring
      _ = _ := by rw [k1]; ring
  have n2 : ‖q - u2‖ ^ 2 = al * (gaa * al + gab * be) + be * (gab * al + gbb * be) := by
    rw [show q - u2 = al • (u1 - u0) + (be - 1) • (u2 - u0) by
        rw [sub_smul, one_smul]; simp only [q, vadd_eq_add]; abel,
      ← real_inner_self_eq_norm_sq, hexp, ← hga, ← hgb, ← hgc]
    calc _ = al * (gaa * al + gab * be) + be * (gab * al + gbb * be) - (2 * (gab * al + gbb * be) -
      gbb) := by ring
      _ = _ := by rw [k2]; ring
  have heqd : ∀ w ∈ ({u0, u1, u2} : Set V3), dist q w = dist q u0 := fun w hw => by
    rw [dist_eq_norm, dist_eq_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rcases hw with rfl | rfl | rfl <;> [rfl; rw [n1, n0]; rw [n2, n0]])
  have hR := OAPVION2_concl ({u0, u1, u2} : Set V3) haff u0 (by simp)
  rw [← OAPVION3_concl _ haff q hqmem ⟨dist q u0, heqd⟩, dist_eq_norm,
    ← Real.sqrt_sq (norm_nonneg _)] at hR
  rw [hR]; congr 1
  rw [← dA, ← dB, hCc, show upsX gaa gbb (gaa + gbb - 2 * gab) = 4 * gde by
    simp only [upsX]; rw [hgd]; ring, n0, hal, hbe]
  field_simp; rw [hgd]; ring

theorem RADV_ETAY (u0 u1 u2 : V3) (hnc : ¬ Collinear3 u0 u1 u2) :
    radV {u0, u1, u2} = etaAtEdgeLengths (dist u0 u1) (dist u0 u2) (dist u1 u2) := by
  have h01 : u0 ≠ u1 := fun he => hnc (by
    change Collinear ℝ ({u0, u1, u2} : Set V3)
    rw [show ({u0, u1, u2} : Set V3) = {u0, u2} by rw [he]; ext q; simp]
    exact collinear_pair ℝ u0 u2)
  have h02 : u0 ≠ u2 := fun he => hnc (by
    change Collinear ℝ ({u0, u1, u2} : Set V3)
    rw [show ({u0, u1, u2} : Set V3) = {u0, u1} by rw [he]; ext q; simp [or_comm]]
    exact collinear_pair ℝ u0 u1)
  have haff : ¬ affineDependent ({u0, u1, u2} : Set V3) := fun haff => by
    refine haff ((affineIndependent_set_iff_linearIndependent_vsub (k := ℝ)
      (show u0 ∈ ({u0, u1, u2} : Set V3) by simp)).mpr ?_)
    have hdiff : (({u0, u1, u2} : Set V3) \ {u0}) = {u1, u2} := by
      ext z
      by_cases hz : z = u0
      · subst hz; simp [h01, h02]
      · simp [hz]
    rw [hdiff, Set.image_insert_eq, Set.image_singleton]
    refine linearIndependent_subtype_iff.mpr (LinearIndepOn.id_insert
      (LinearIndepOn.singleton (sub_ne_zero.mpr h02.symm)) fun hm => ?_)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    change c • (u2 - u0) = u1 - u0 at hc
    rcases eq_or_ne c 0 with rfl | hc0
    · exact h01 (sub_eq_zero.mp (by simpa using hc.symm)).symm
    · exact hnc ((collinear3_iff_smul (hw := h01.symm)).mpr ⟨c⁻¹, by
        rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩)
  exact p25_radv_etay_core u0 u1 u2 hnc haff h01

theorem RADV2 (u v : V3) : radV {u, v} = (1 / 2 : ℝ) * dist u v := by
  have h := HL_2 u v
  rw [hl, show ([u, v].toFinset : Set V3) = {u, v} by ext x; simp] at h
  linarith

private theorem p25g_mem_affSpan3 {a u v p : V3}
    (hp : (p - a : V3) ∈ Submodule.span ℝ ({u - a, v - a} : Set V3)) :
    p ∈ (affineSpan ℝ ({a, u, v} : Set V3) : Set V3) := by
  rw [show p = (p -ᵥ a) +ᵥ a from (vsub_vadd p a).symm]
  refine AffineSubspace.vadd_mem_of_mem_direction ?_ (mem_affineSpan ℝ (by simp))
  rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (show a ∈ ({a, u, v} : Set V3) by
    simp)]
  refine Submodule.span_mono (fun z hz => ?_) hp
  rcases Set.mem_insert_iff.mp hz with h | h
  · rw [h]; exact ⟨u, by simp, rfl⟩
  · rw [Set.mem_singleton_iff.mp h]; exact ⟨v, by simp, rfl⟩

theorem p25g_affdep4_coplanar {a b c d : V3} (h : affineDependent ({a, b, c, d} : Set V3)) :
    Coplanar ({a, b, c, d} : Set V3) := by
  rcases eq_or_ne a b with rfl | hab
  · rw [show ({a, a, c, d} : Set V3) = {a, c, d} by ext q; simp]; exact coplanar_triple a c d
  rcases eq_or_ne a c with rfl | hac
  · rw [show ({a, b, a, d} : Set V3) = {b, a, d} by ext q; simp [or_left_comm]]; exact
    coplanar_triple b a d
  rcases eq_or_ne a d with rfl | had
  · rw [show ({a, b, c, a} : Set V3) = {b, c, a} by ext q; simp [or_comm, or_left_comm]]; exact
    coplanar_triple b c a
  have hdiff : (({a, b, c, d} : Set V3) \ {a}) = {b, c, d} := by
    ext z
    by_cases hz : z = a
    · subst hz; simp [hab, hac, had]
    · simp [hz]
  rw [affineDependent, affineIndependent_set_iff_linearIndependent_vsub (k := ℝ)
    (show a ∈ ({a, b, c, d} : Set V3) by simp), hdiff, Set.image_insert_eq, Set.image_insert_eq,
    Set.image_singleton] at h
  have hcop : ∀ u v w : V3, ({a, b, c, d} : Set V3) = {a, u, v, w} →
      (w - a : V3) ∈ Submodule.span ℝ ({u - a, v - a} : Set V3) →
      Coplanar ({a, b, c, d} : Set V3) := fun u v w heq hw => by
    rw [heq]; refine ⟨a, u, v, fun p hp => ?_⟩
    rcases hp with rfl | rfl | rfl | rfl
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · exact p25g_mem_affSpan3 hw
  by_cases hbb : (b - a : V3) ∈ Submodule.span ℝ ({c - a, d - a} : Set V3)
  · exact hcop c d b (by ext q; simp; tauto) hbb
  by_cases hcc : (c - a : V3) ∈ Submodule.span ℝ ({b - a, d - a} : Set V3)
  · exact hcop b d c (by ext q; simp; tauto) hcc
  by_cases hdd : (d - a : V3) ∈ Submodule.span ℝ ({b - a, c - a} : Set V3)
  · exact hcop b c d rfl hdd
  exfalso
  have s1 : LinearIndepOn ℝ id ({d - a} : Set V3) :=
    LinearIndepOn.singleton (sub_ne_zero.mpr had.symm)
  have s2 : LinearIndepOn ℝ id ({c - a, d - a} : Set V3) :=
    LinearIndepOn.id_insert s1 fun hm => hcc (Submodule.span_mono (Set.subset_insert _ _) hm)
  exact h (LinearIndepOn.id_insert s2 hbb)

end Kepler.Text
end

/-! ### Section: `Defs` -/
section
/-!
# Kepler.Text.Packing.Ox3q1h.Defs

Circumradius formula `GDRQXLGv3`, critical-weight bounds, and the wedge
dihedral-sum theorem `REUHADY` for the `OXLZLEZ` / 3q1h cell-cluster proof;
re-exports `Ox3q1h.CoreDefs`.
-/

namespace Kepler.Text

open Kepler.Geom Set MeasureTheory
open scoped Pointwise

private lemma gdrq_cramer (ga gb gc gab gac gbc : ℝ) :
    let n1 := ga * gb * gc - ga * (gbc * gbc) - gb * (gab * gc) +
      gb * (gac * gbc) + gc * (gab * gbc) - gc * (gac * gb)
    let n2 := ga * gb * gc - ga * (gbc * gc) - ga * (gab * gc) +
      ga * (gbc * gac) + gc * (gab * gac) - gb * (gac * gac)
    let n3 := ga * gb * gc - ga * (gb * gbc) - ga * (gb * gac) +
      ga * (gab * gbc) + gb * (gab * gac) - gc * (gab * gab)
    let dda := ga * gb * gc + 2 * (gbc * gac * gab) -
      ga * (gbc * gbc) - gb * (gac * gac) - gc * (gab * gab)
    (ga * n1 + gab * n2 + gac * n3 = ga * dda) ∧
    (gab * n1 + gb * n2 + gbc * n3 = gb * dda) ∧
    (gac * n1 + gbc * n2 + gc * n3 = gc * dda) ∧
    (deltaX ga gb gc (gb + gc - 2 * gbc) (ga + gc - 2 * gac) (ga + gb - 2 * gab) = 4 * dda) ∧
    (rhoX ga gb gc (gb + gc - 2 * gbc) (ga + gc - 2 * gac) (ga + gb - 2 * gab) =
      4 * (ga * n1 + gb * n2 + gc * n3)) := by
  dsimp only
  refine ⟨by ring, by ring, by ring, ?_, ?_⟩ <;> simp only [deltaX, rhoX] <;> ring

private lemma gdrq_dist_eq (q v0 vi : V3) (gi : ℝ)
    (hgi : ‖vi - v0‖ ^ 2 = gi) (hmi : inner ℝ (q - v0) (vi - v0) = gi / 2) :
    dist q vi = dist q v0 := by
  have hsq : ‖q - vi‖ ^ 2 = ‖q - v0‖ ^ 2 := by
    rw [show q - vi = (q - v0) - (vi - v0) from by abel, norm_sub_sq_real, hgi, hmi]
    ring
  rw [dist_eq_norm, dist_eq_norm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- HOL `GDRQXLG`: squared circumradius of a non-coplanar tetrahedron equals `rad2XP25` of its
squared edge lengths. -/
theorem GDRQXLGv3 (v0 v1 v2 v3 : V3) (hnc : ¬ Coplanar ({v0, v1, v2, v3} : Set V3)) :
    radV {v0, v1, v2, v3} ^ 2 =
      rad2XP25 (dist v0 v1 ^ 2) (dist v0 v2 ^ 2) (dist v0 v3 ^ 2)
        (dist v2 v3 ^ 2) (dist v1 v3 ^ 2) (dist v1 v2 ^ 2) := by
  have haff : ¬ affineDependent ({v0, v1, v2, v3} : Set V3) :=
    fun hd => hnc (p25g_affdep4_coplanar hd)
  let ga := inner ℝ (v1 - v0) (v1 - v0)
  let gb := inner ℝ (v2 - v0) (v2 - v0)
  let gc := inner ℝ (v3 - v0) (v3 - v0)
  let gab := inner ℝ (v1 - v0) (v2 - v0)
  let gac := inner ℝ (v1 - v0) (v3 - v0)
  let gbc := inner ℝ (v2 - v0) (v3 - v0)
  let n1 := ga * gb * gc - ga * (gbc * gbc) - gb * (gab * gc) +
    gb * (gac * gbc) + gc * (gab * gbc) - gc * (gac * gb)
  let n2 := ga * gb * gc - ga * (gbc * gc) - ga * (gab * gc) +
    ga * (gbc * gac) + gc * (gab * gac) - gb * (gac * gac)
  let n3 := ga * gb * gc - ga * (gb * gbc) - ga * (gb * gac) +
    ga * (gab * gbc) + gb * (gab * gac) - gc * (gab * gab)
  let dda := ga * gb * gc + 2 * (gbc * gac * gab) -
    ga * (gbc * gbc) - gb * (gac * gac) - gc * (gab * gab)
  obtain ⟨hc1, hc2, hc3, hdelt, hrho⟩ := gdrq_cramer ga gb gc gab gac gbc
  have nA : ‖v1 - v0‖ ^ 2 = ga := real_inner_self_eq_norm_sq _ |>.symm
  have nB : ‖v2 - v0‖ ^ 2 = gb := real_inner_self_eq_norm_sq _ |>.symm
  have nC : ‖v3 - v0‖ ^ 2 = gc := real_inner_self_eq_norm_sq _ |>.symm
  have dA : dist v0 v1 ^ 2 = ga := by rw [dist_comm, dist_eq_norm, nA]
  have dB : dist v0 v2 ^ 2 = gb := by rw [dist_comm, dist_eq_norm, nB]
  have dC : dist v0 v3 ^ 2 = gc := by rw [dist_comm, dist_eq_norm, nC]
  have d12 : dist v1 v2 ^ 2 = ga + gb - 2 * gab := by
    rw [dist_eq_norm, show v1 - v2 = (v1 - v0) - (v2 - v0) from by abel, norm_sub_sq_real, nA, nB]
    dsimp only [gab]; ring
  have d13 : dist v1 v3 ^ 2 = ga + gc - 2 * gac := by
    rw [dist_eq_norm, show v1 - v3 = (v1 - v0) - (v3 - v0) from by abel, norm_sub_sq_real, nA, nC]
    dsimp only [gac]; ring
  have d23 : dist v2 v3 ^ 2 = gb + gc - 2 * gbc := by
    rw [dist_eq_norm, show v2 - v3 = (v2 - v0) - (v3 - v0) from by abel, norm_sub_sq_real, nB, nC]
    dsimp only [gbc]; ring
  have hDpos : 0 < dda := by
    have hd : 0 < deltaX (dist v0 v1 ^ 2) (dist v0 v2 ^ 2) (dist v0 v3 ^ 2)
        (dist v2 v3 ^ 2) (dist v1 v3 ^ 2) (dist v1 v2 ^ 2) := by
      rw [← delta_delta_x]
      exact (POS_EQ_NOT_COPLANANR v0 v1 v2 v3).mpr
        (fun hca => hnc (coplanar_eq_coplanar_alt.mpr hca))
    rw [dA, dB, dC, d23, d13, d12, hdelt] at hd
    linarith
  let t1 := n1 / (2 * dda)
  let t2 := n2 / (2 * dda)
  let t3 := n3 / (2 * dda)
  have hdda0 : dda ≠ 0 := hDpos.ne'
  have col1 : t1 * ga + t2 * gab + t3 * gac = ga / 2 := by
    dsimp only [t1, t2, t3]; field_simp; linear_combination hc1
  have col2 : t1 * gab + t2 * gb + t3 * gbc = gb / 2 := by
    dsimp only [t1, t2, t3]; field_simp; linear_combination hc2
  have col3 : t1 * gac + t2 * gbc + t3 * gc = gc / 2 := by
    dsimp only [t1, t2, t3]; field_simp; linear_combination hc3
  let q : V3 := (t1 • (v1 - v0) + t2 • (v2 - v0) + t3 • (v3 - v0)) +ᵥ v0
  have hx0 : q - v0 = t1 • (v1 - v0) + t2 • (v2 - v0) + t3 • (v3 - v0) := by
    dsimp only [q]; rw [vadd_eq_add]; abel
  have M1 : inner ℝ (q - v0) (v1 - v0) = ga / 2 := by
    rw [hx0]; simp only [inner_add_left, real_inner_smul_left]
    rw [real_inner_comm (v1 - v0) (v2 - v0), real_inner_comm (v1 - v0) (v3 - v0)]
    exact col1
  have M2 : inner ℝ (q - v0) (v2 - v0) = gb / 2 := by
    rw [hx0]; simp only [inner_add_left, real_inner_smul_left]
    rw [real_inner_comm (v2 - v0) (v3 - v0)]
    exact col2
  have M3 : inner ℝ (q - v0) (v3 - v0) = gc / 2 := by
    rw [hx0]; simp only [inner_add_left, real_inner_smul_left]
    exact col3
  have hcd : ∃ c : ℝ, ∀ w ∈ ({v0, v1, v2, v3} : Set V3), dist q w = c := by
    refine ⟨dist q v0, fun w hw => ?_⟩
    rcases hw with hw | hw | hw | hw <;> rw [hw]
    · exact gdrq_dist_eq q v0 v1 ga nA M1
    · exact gdrq_dist_eq q v0 v2 gb nB M2
    · exact gdrq_dist_eq q v0 v3 gc nC M3
  have hdir : (affineSpan ℝ ({v0, v1, v2, v3} : Set V3)).direction
      = Submodule.span ℝ ({v1 - v0, v2 - v0, v3 - v0} : Set V3) := by
    rw [direction_affineSpan,
      vectorSpan_eq_span_vsub_set_right ℝ (show v0 ∈ ({v0, v1, v2, v3} : Set V3) from by simp)]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro p ⟨z, hz, rfl⟩
      rcases hz with rfl | rfl | rfl | rfl
      · simp
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
    · rw [Submodule.span_le]
      rintro p (rfl | rfl | rfl)
      · exact Submodule.subset_span ⟨v1, by simp, rfl⟩
      · exact Submodule.subset_span ⟨v2, by simp, rfl⟩
      · exact Submodule.subset_span ⟨v3, by simp, rfl⟩
  have hxmem : t1 • (v1 - v0) + t2 • (v2 - v0) + t3 • (v3 - v0)
      ∈ (affineSpan ℝ ({v0, v1, v2, v3} : Set V3)).direction := by
    rw [hdir]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hqmem : q ∈ (affineSpan ℝ ({v0, v1, v2, v3} : Set V3) : Set V3) :=
    AffineSubspace.vadd_mem_of_mem_direction hxmem
      (subset_affineSpan ℝ ({v0, v1, v2, v3} : Set V3) (by simp))
  have hqcc : q = circumcenter ({v0, v1, v2, v3} : Set V3) :=
    OAPVION3_concl _ haff q hqmem hcd
  have hR := OAPVION2_concl ({v0, v1, v2, v3} : Set V3) haff v0 (by simp)
  rw [← hqcc] at hR
  have Xinner : ∀ y : V3, inner ℝ (q - v0) y
      = t1 * inner ℝ (v1 - v0) y + t2 * inner ℝ (v2 - v0) y + t3 * inner ℝ (v3 - v0) y := fun y =>
        by
    rw [hx0]; simp only [inner_add_left, real_inner_smul_left]
  have nfin : ‖q - v0‖ ^ 2 = (ga * n1 + gb * n2 + gc * n3) / (4 * dda) := by
    rw [real_inner_comm] at M1 M2 M3
    rw [← real_inner_self_eq_norm_sq, Xinner, M1, M2, M3]
    dsimp only [t1, t2, t3]
    ring_nf
  rw [hR, dist_eq_norm, nfin]
  have hdelt' : deltaX ga gb gc (gb + gc - 2 * gbc) (ga + gc - 2 * gac) (ga + gb - 2 * gab) = 4 *
    dda := hdelt
  have hrho' : rhoX ga gb gc (gb + gc - 2 * gbc) (ga + gc - 2 * gac) (ga + gb - 2 * gab) =
      4 * (ga * n1 + gb * n2 + gc * n3) := hrho
  simp only [rad2XP25, rad2X, dA, dB, dC, d23, d13, d12, hdelt', hrho']
  field_simp

theorem UPS_X8_POS {y5 y6 : ℝ} (h5 : 2 ≤ y5) (h5' : y5 < 4) (h6 : 2 ≤ y6)
    (h6' : y6 < 4) : 0 < upsX 8 (y5 * y5) (y6 * y6) := by
  have ha : 4 ≤ y5 * y5 := by nlinarith
  have hb : y5 * y5 < 16 := by nlinarith
  have hc : 4 ≤ y6 * y6 := by nlinarith
  have hd : y6 * y6 < 16 := by nlinarith
  have key : upsX 8 (y5 * y5) (y6 * y6) =
      64 + 16 * (y5 * y5 - 4) + 16 * (y6 * y6 - 4) +
        2 * (y5 * y5 - 4) * (y6 * y6 - 4) -
        (y5 * y5 - 4) ^ 2 - (y6 * y6 - 4) ^ 2 := by
    unfold upsX
    ring
  have p1 : 0 ≤ (y5 * y5 - 4) * (y6 * y6 - 4) :=
    mul_nonneg (by linarith) (by linarith)
  have p2 : (y5 * y5 - 4) ^ 2 ≤ 12 * (y5 * y5 - 4) :=
    by have t2 : 0 ≤ (y5 * y5 - 4) * (12 - (y5 * y5 - 4)) :=
         mul_nonneg (by linarith) (by linarith)
       linarith
  have p3 : (y6 * y6 - 4) ^ 2 ≤ 12 * (y6 * y6 - 4) :=
    by have t2 : 0 ≤ (y6 * y6 - 4) * (12 - (y6 * y6 - 4)) :=
         mul_nonneg (by linarith) (by linarith)
       linarith
  rw [key]
  nlinarith

theorem DIH_X_LT_PI {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) :
    dihXf x1 x2 x3 x4 x5 x6 < Real.pi := by
  unfold dihXf
  have hx : 0 < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) :=
    Real.sqrt_pos.mpr (mul_pos (by linarith) hd)
  have harg : atn2 (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))
      (-(deltaX4 x1 x2 x3 x4 x5 x6)) < Real.pi / 2 := by
    unfold atn2
    split_ifs with hb hb2 hb3
    · have hfrac : -(deltaX4 x1 x2 x3 x4 x5 x6) /
          Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) < 1 := by
        rw [div_lt_one hx]
        have habs := abs_lt.mp hb
        linarith
      exact Real.arctan_lt_pi_div_two _
    · have hpos : 0 < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) /
            -(deltaX4 x1 x2 x3 x4 x5 x6) := div_pos hx hb2
      have hap := Real.arctan_pos.mpr hpos
      linarith
    · exact by
        have hge := Real.neg_pi_div_two_lt_arctan
          (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) /
            -(deltaX4 x1 x2 x3 x4 x5 x6))
        have hpi : 0 < Real.pi := Real.pi_pos
        linarith
    · exact absurd hx (by
        have hy : -(deltaX4 x1 x2 x3 x4 x5 x6) = 0 := by linarith
        rw [hy, abs_zero] at hb
        have hle : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) = 0 :=
          le_antisymm (not_lt.mp hb) (Real.sqrt_nonneg _)
        linarith)
  linarith

theorem DIH_Y_LT_PI {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 0 < y1)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    dihY y1 y2 y3 y4 y5 y6 < Real.pi := by
  refine DIH_X_LT_PI (by positivity) hd

/-- Nonnegativity `0 ≤ criticalWeight V X`. -/
theorem CRITICAL_WEIGHT_POS_LE (V X : Set V3) : 0 ≤ criticalWeight V X :=
  div_nonneg zero_le_one (Nat.cast_nonneg _)

theorem GAMMAX_NO_BETA (V : Set V3) (ul : List V3) (X : Set V3) (e : Set V3) (k : ℕ)
    (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul) (hX : X = mcell k V ul)
    (hn : ¬ nullSet X) (hk : k < 4) (_he : e ∈ criticalEdgeX V X)
    (hg : gammaX V X lmfun ≥ 0) :
    gammaX V X lmfun * criticalWeight V X + betaBumpV1 V e X ≥ 0 := by
  have hbb : betaBumpV1 V e X = 0 :=
    hX ▸ BumpP4.MCELL_BUMP_0 V ul e k hk hp hs hb (hX ▸ hn)
  rw [hbb]
  exact add_nonneg (mul_nonneg hg (CRITICAL_WEIGHT_POS_LE V X)) le_rfl

private theorem p25w_dist_lt_sqrt8 {V : Set V3} {u0 u1 v : V3} (hp : Packing V)
    (hbar : barV V 2 [u0, u1, v]) (hlt : hl [u0, u1, v] < Real.sqrt 2) :
    dist u0 u1 < Real.sqrt 8 := by
  have hdec := HL_DECREASE V [u0, u1, v] 2 1 hp hbar (by omega)
  have htrL : truncateSimplex 1 [u0, u1, v] = [u0, u1] := by
    rw [truncateSimplex1_pair [u0, u1, v] (by simp)]; rfl
  rw [htrL, HL_2] at hdec
  have h82 : (Real.sqrt 8 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 4 * 2 from by norm_num, Real.sqrt_mul (by norm_num)]; norm_num
  linarith

private theorem p25_affGt_eq_of_mem {v0 v1 z a : V3}
    (hv0v1 : v0 ≠ v1) (hz0 : z ≠ v0) (hz1 : z ≠ v1) (ha0 : a ≠ v0) (ha1 : a ≠ v1)
    (ha : a ∈ affGt {v0, v1} {z}) :
    affGt {v0, v1} {z} = affGt {v0, v1} {a} := by
  obtain ⟨c, hc, h, hray⟩ := (affGt_pair_iff hv0v1 hz0 hz1).mp ha
  have hray' : c • (z - v0) = (a - v0) - h • (v1 - v0) := by rw [hray]; module
  have key : (z - v0 : V3) = (1 / c) • ((a - v0) - h • (v1 - v0)) := by
    rw [← hray', smul_smul, one_div_mul_cancel hc.ne', one_smul]
  ext q
  rw [affGt_pair_iff hv0v1 hz0 hz1, affGt_pair_iff hv0v1 ha0 ha1]
  constructor
  · rintro ⟨c2, hc2, h2, hq2⟩
    refine ⟨c2 / c, by positivity, h2 - c2 * h / c, ?_⟩
    rw [hq2, key]; module
  · rintro ⟨c3, hc3, h3, hq3⟩
    refine ⟨c3 * c, by positivity, c3 * h + h3, ?_⟩
    rw [hq3, hray]; module

private theorem p25w_azim_ne_of_leaves {V : Set V3} {u0 u1 v1 v2 : V3}
    (hp : Packing V) (hs : saturated V)
    (hl1 : leaf V [u0, u1, v1]) (hl2 : leaf V [u0, u1, v2]) (hv : v1 ≠ v2) :
    azim u0 u1 v1 v2 ≠ 0 := by
  intro h0
  have hnc1 := GBEWYFX (V := V) (ul := [u0, u1, v1]) hp hs hl1
  have hnc2 := GBEWYFX (V := V) (ul := [u0, u1, v2]) hp hs hl2
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at hnc1 hnc2
  have hmem := (azim_eq_zero_iff_alt hnc1 hnc2).mp h0
  have hcone := p25_affGt_eq_of_mem
    (fun he => hnc1 (collinear3_of_eq he.symm))
    (fun he => hnc1 (collinear3_pair_left he)) (fun he => hnc1 (collinear3_pair_right he))
    (fun he => hnc2 (collinear3_pair_left he)) (fun he => hnc2 (collinear3_pair_right he)) hmem
  exact hv (FCHKUGT hs hp (show ccA0 [u0, u1, v1] = ccA0 [u0, u1, v2] from hcone) hl1 hl2)

/-- HOL `REUHADY`: sum of `dihX` over Marchal cells around edge `{u0, u1}` inside `wedgeGe u0 u1 v1
v2` equals `azim u0 u1 v1 v2`. -/
theorem REUHADY (V : Set V3) (u0 u1 v1 v2 : V3) (hs : saturated V) (hp : Packing V)
    (hl1 : leaf V [u0, u1, v1]) (hl2 : leaf V [u0, u1, v2]) (hv : v1 ≠ v2) :
    setSum {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧ X ⊆ wedgeGe u0 u1 v1 v2}
        (fun t => dihX V t (u0, u1)) =
      azim u0 u1 v1 v2 := by
  have hbar1 : barV V 2 [u0, u1, v1] := hl1.1
  have hlt1 : hl [u0, u1, v1] < Real.sqrt 2 := hl1.2
  have hbar2 : barV V 2 [u0, u1, v2] := hl2.1
  have hlt2 : hl [u0, u1, v2] < Real.sqrt 2 := hl2.2
  have hd8 : dist u0 u1 < Real.sqrt 8 := p25w_dist_lt_sqrt8 hp hbar1 hlt1
  have hnz : azim u0 u1 v1 v2 ≠ 0 := p25w_azim_ne_of_leaves hp hs hl1 hl2 hv
  have htrL1 : truncateSimplex 1 [u0, u1, v1] = [u0, u1] := by
    rw [truncateSimplex1_pair [u0, u1, v1] (by simp)]
    rfl
  have htr1 : ((truncateSimplex 1 [u0, u1, v1]).toFinset : Set V3) = ({u0, u1} : Set V3) := by
    rw [htrL1]
    ext q
    simp
  have htrL2 : truncateSimplex 1 [u0, u1, v2] = [u0, u1] := by
    rw [truncateSimplex1_pair [u0, u1, v2] (by simp)]
    rfl
  have htr2 : ((truncateSimplex 1 [u0, u1, v2]).toFinset : Set V3) = ({u0, u1} : Set V3) := by
    rw [htrL2]
    ext q
    simp
  refine REUHADY_p24 V u0 u1 [u0, u1, v1] [u0, u1, v2] v1 v2 {u0, u1} v1 v2 hs hp
    hd8 rfl hnz ⟨hlt1, hlt2⟩ ⟨hbar1, hbar2⟩ ⟨htr1, htr2, rfl, rfl,
    fun X hX => EWYBJUA hs hp hl1 hl2 hX.1 hX.2 hnz⟩

theorem s_leaf_leaf (V : Set V3) (ul : List V3) (x : V3) (hx : x ∈ sLeaf V ul) :
    leaf V [elV ul 0, elV ul 1, x] := hx.1

private theorem p25_collinear3_eq_dist {a b x p : V3} (hcol : Collinear3 a b x)
    (hab : a ≠ b) (h1 : dist p a = dist p b) (h2 : dist p a = dist p x) :
    x = a ∨ x = b := by
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := a) (w := b) (w1 := x) (Ne.symm hab)).mp hcol
  have hd : (b - a : V3) ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    exact hab h.symm
  have heq1 : ‖p - b‖ ^ 2 = ‖p - a‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm, h1]
  have e1 : 2 * (inner ℝ (p - a) (b - a)) = ‖(b - a : V3)‖ ^ 2 := by
    have hsq : ‖p - b‖ ^ 2 =
        ‖p - a‖ ^ 2 - 2 * inner ℝ (p - a) (b - a) + ‖(b - a : V3)‖ ^ 2 := by
      rw [show (p - b : V3) = (p - a) - (b - a) from by abel, norm_sub_sq_real]
    linarith
  have heq2 : ‖p - x‖ ^ 2 = ‖p - a‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm, h2]
  have e2 : 2 * (c * inner ℝ (p - a) (b - a)) = c ^ 2 * ‖(b - a : V3)‖ ^ 2 := by
    have hx' : x = c • (b - a) + a := sub_eq_iff_eq_add.mp hc
    have hpx : (p - x : V3) = (p - a) - c • (b - a) := by
      rw [hx']; abel
    have hsq : ‖p - x‖ ^ 2 =
        ‖p - a‖ ^ 2 - 2 * inner ℝ (p - a) (c • (b - a : V3)) +
          ‖c • (b - a : V3)‖ ^ 2 := by
      rw [hpx, norm_sub_sq_real]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right] at hsq
    linarith
  by_cases hc0 : c = 0
  · left
    rw [hc0] at hc
    have hza : x - a = 0 := by simpa using hc
    exact sub_eq_zero.mp hza
  · right
    have hY : ‖(b - a : V3)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
    have hz : c * (1 - c) * ‖(b - a : V3)‖ ^ 2 = 0 := by
      linear_combination (norm := ring_nf) (e2 - c * e1)
    rcases mul_eq_zero.mp hz with hz1 | hz1
    · rcases mul_eq_zero.mp hz1 with hz2 | hz2
      · exact absurd hz2 hc0
      · have hc1 : c = 1 := by linarith
        have hcs : x - a = b - a := by rw [hc1] at hc; simpa using hc
        calc x = x - a + a := by abel
          _ = b - a + a := by rw [hcs]
          _ = b := by abel
    · exact absurd hz1 hY

theorem s_leaf_collinear (V : Set V3) (ul : List V3) (x : V3) (_hp : Packing V)
    (_hs : saturated V) (hx : x ∈ sLeaf V ul) : ¬ Collinear3 (elV ul 0) (elV ul 1) x := by
  have hleaf : leaf V [elV ul 0, elV ul 1, x] := hx.1
  have hfull := hleaf.1.2 [elV ul 0, elV ul 1, x] ⟨⟨[], rfl⟩, by simp⟩
  have hpair := hleaf.1.2 [elV ul 0, elV ul 1] ⟨⟨[x], rfl⟩, by simp⟩
  have hsingle := hleaf.1.2 [elV ul 0] ⟨⟨[elV ul 1, x], rfl⟩, by simp⟩
  have hdim1 : affDim (voronoiList V [elV ul 0, elV ul 1, x]) = 1 := by
    have h := hfull.2.2
    rw [show ((([elV ul 0, elV ul 1, x] : List V3).length : ℤ)) = 3 from by simp] at h; omega
  have hdim2 : affDim (voronoiList V [elV ul 0, elV ul 1]) = 2 := by
    have h := hpair.2.2
    rw [show ((([elV ul 0, elV ul 1] : List V3).length : ℤ)) = 2 from by simp] at h; omega
  have hdim3 : affDim (voronoiList V [elV ul 0]) = 3 := by
    have h := hsingle.2.2
    rw [show ((([elV ul 0] : List V3).length : ℤ)) = 1 from by simp] at h; omega
  intro hcol
  have vlist_eq : ∀ l1 l2 : List V3, (l1.toFinset : Set V3) = (l2.toFinset : Set V3) →
      voronoiList V l1 = voronoiList V l2 := fun l1 l2 h => by
    change voronoiSet V (l1.toFinset : Set V3) = voronoiSet V (l2.toFinset : Set V3)
    rw [h]
  by_cases hab : elV ul 0 = elV ul 1
  · rw [hab] at hdim2 hdim3
    rw [vlist_eq [elV ul 1, elV ul 1] [elV ul 1] (by ext q; simp)] at hdim2; omega
  by_cases hax : elV ul 0 = x
  · rw [← hax] at hdim1
    rw [vlist_eq [elV ul 0, elV ul 1, elV ul 0] [elV ul 0, elV ul 1]
      (by ext q; simp; tauto)] at hdim1; omega
  by_cases hbx : elV ul 1 = x
  · rw [← hbx] at hdim1
    rw [vlist_eq [elV ul 0, elV ul 1, elV ul 1] [elV ul 0, elV ul 1]
      (by ext q; simp)] at hdim1; omega
  · obtain ⟨p, hpmem⟩ : (voronoiList V [elV ul 0, elV ul 1, x] : Set V3).Nonempty := by
      by_contra hcon; push Not at hcon
      rw [hcon, affDim_empty] at hdim1; omega
    simp only [voronoiList, voronoiSet, Set.mem_sInter] at hpmem
    have hmem : ∀ w ∈ (([elV ul 0, elV ul 1, x] : List V3).toFinset : Set V3),
        ∀ z ∈ (([elV ul 0, elV ul 1, x] : List V3).toFinset : Set V3), dist p w ≤ dist p z :=
      fun w hw z hz => hpmem (voronoiClosed V w) ⟨w, hw, rfl⟩ z (hfull.2.1 hz)
    have hab' : dist p (elV ul 0) = dist p (elV ul 1) :=
      le_antisymm (hmem _ (by simp) _ (by simp)) (hmem _ (by simp) _ (by simp))
    have hax' : dist p (elV ul 0) = dist p x :=
      le_antisymm (hmem _ (by simp) _ (by simp)) (hmem _ (by simp) _ (by simp))
    rcases p25_collinear3_eq_dist hcol hab hab' hax' with he | he
    · exact hax he.symm
    · exact hbx he.symm

theorem p25_leaf_azim_inj (V : Set V3) (ul : List V3) (w0 x y : V3)
    (hp : Packing V) (hs : saturated V) (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0)
    (hx : x ∈ sLeaf V ul) (hy : y ∈ sLeaf V ul)
    (haz : azim (elV ul 0) (elV ul 1) w0 x = azim (elV ul 0) (elV ul 1) w0 y) :
    x = y := by
  have hcolx := s_leaf_collinear V ul x hp hs hx
  have hcoly := s_leaf_collinear V ul y hp hs hy
  have hxy := (azim_eq_azim_iff_alt hnc hcolx hcoly).mp haz
  have hcone := p25_affGt_eq_of_mem
    (fun he => hcoly (collinear3_of_eq he.symm))
    (fun he => hcoly (collinear3_pair_left he)) (fun he => hcoly (collinear3_pair_right he))
    (fun he => hcolx (collinear3_pair_left he)) (fun he => hcolx (collinear3_pair_right he)) hxy
  exact FCHKUGT hs hp (show ccA0 [elV ul 0, elV ul 1, x] = ccA0 [elV ul 0, elV ul 1, y] from
    hcone.symm) hx.1 hy.1

end Kepler.Text
end
