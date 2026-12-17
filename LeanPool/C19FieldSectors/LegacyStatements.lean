/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.C19Maxwell.Submission
public import LeanPool.C19FieldSectors.Stage2.ThreeSectors

/-! # Compatibility names for earlier challenge solutions -/

public section

namespace LeanPool.C19FieldSectors.Submission

alias problem_vacuum_maxwell :=
  _root_.LeanPool.C19Maxwell.Submission.problem_vacuum_maxwell

alias problem_measured_fields :=
  _root_.LeanPool.C19Maxwell.Submission.problem_measured_fields

alias problem_three_sectors :=
  _root_.LeanEinstein.Stage2.three_sectors

end LeanPool.C19FieldSectors.Submission
