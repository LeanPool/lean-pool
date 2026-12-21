/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Pack.Reconstruction
public import LeanPool.KPZDirectedLandscape.TASEP.Config.Coordinates
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Probability.Notation

/-!
# Lattice observations and rescaled heights

The observation is rounded down in the frame of the rightmost peak.
The height and its label threshold use the scaling of MQR (3.1).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- The lattice observation coordinate after shifting by the first wedge time. -/
noncomputable def latticeObservation {k : ℕ} (h : PackedWedge k) (ε : Positive) (x : ℝ) : ℤ :=
  ⌊2 * (x + h.time 0) / ε.val⌋

open Classical in
/-- The ceiling of the number of particles required at or to the right of the
observation point. It is an integer before the small-mesh restriction. -/
noncomputable def observationLabel {k : ℕ} (h : PackedWedge k) (ε t : Positive)
    (x a : ℝ) : ℤ :=
  ⌈((packedHeightOffset h ε : ℝ) + 2 * ((packedSites h ε).card : ℝ) -
    latticeObservation h ε x + t.val / (ε.val * Real.sqrt ε.val) -
    a / Real.sqrt ε.val) / 2⌉

open Classical in
/-- MQR (3.1), at the integer lattice point below the rescaled abscissa.
The real-space frame is shifted back by the location of the rightmost peak. -/
noncomputable def packedHeight {k : ℕ} (h : PackedWedge k) (ε t : Positive)
    (y : Config (packedSites h ε).card) (x : ℝ) : ℝ := by
  classical
  let z := latticeObservation h ε x
  let c := packedHeightOffset h ε
  let count := (Finset.univ.filter (fun i => y.val i < z)).card
  exact Real.sqrt ε.val * ((c : ℝ) - z + 2 * count + t.val / (ε.val * Real.sqrt ε.val))

end KPZDirectedLandscape.TASEP
