/-
Copyright (c) 2026 Greg D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg D. Partin
-/
module

public import LeanPool.C19Pulse.Comparison
meta import LeanPoolLinters.Challenge

/-! # Finite phase comparisons -/

challenge_pair

open C19Pulse.Station.CircularSector.Pulse
open C19Pulse.Station.CircularSector.Pulse.VersionOne

public theorem problem_observedFamily :
    ∀ {p : ℝ}, p ∈ domain → Observations p :=
  C19Pulse.Station.CircularSector.Pulse.VersionOne.observedFamily

public theorem problem_fixedExample :
    let P := world (1 / 16)
    Observations (1 / 16) ∧ 0 < earlier P ∧
    20 * earlier P ≤ 19 * recent P ∧ earlier P < recent P :=
  C19Pulse.Station.CircularSector.Pulse.VersionOne.fixedExample

public theorem problem_control :
    Observations (1 / 3) ∧ recent (world (1 / 3)) ≤ earlier (world (1 / 3)) :=
  C19Pulse.Station.CircularSector.Pulse.VersionOne.control

public theorem problem_selectedFit :
    ∃ p ∈ domain, Observations p ∧ inference (world p) :=
  C19Pulse.Station.CircularSector.Pulse.VersionOne.selectedFit
