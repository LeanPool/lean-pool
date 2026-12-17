/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.C19Maxwell.Maxwell
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_vacuum_maxwell :
    ∀ (p : LeanEinstein.ApprovedLight.Probe),
      LeanEinstein.Stage2.CorkscrewMaxwell.LatticeMaxwell p :=
  _root_.LeanEinstein.Stage2.CorkscrewMaxwell.vacuum_maxwell

public theorem problem_measured_fields :
    ∀ (p : LeanEinstein.ApprovedLight.Probe) (k t z : ℝ) (j : Fin 3),
      LeanEinstein.Stage2.CorkscrewMaxwell.MeasuredFields p k t z j :=
  _root_.LeanEinstein.Stage2.CorkscrewMaxwell.measured_fields
