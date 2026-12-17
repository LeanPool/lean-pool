/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.C19Core.Submission
public import LeanPool.C19Gauge.Submission
public import LeanPool.C19OpticalMetric.Submission

/-! # Compatibility names for earlier challenge solutions -/

public section

namespace LeanPool.LatticeDiracDerivation.Submission

alias problem_substrate_action :=
  _root_.LeanPool.C19Core.Submission.problem_substrate_action

alias problem_substrate_action_variation :=
  _root_.LeanPool.C19Core.Submission.problem_substrate_action_variation

alias problem_no_section :=
  _root_.LeanPool.C19Gauge.Submission.problem_no_section

alias problem_curved_square :=
  _root_.LeanPool.C19Gauge.Submission.problem_curved_square

alias problem_native_overlap :=
  _root_.LeanPool.C19Gauge.Submission.problem_native_overlap

alias problem_cut_gap :=
  _root_.LeanPool.C19Gauge.Submission.problem_cut_gap

alias problem_identity_variation :=
  _root_.LeanPool.C19Gauge.Submission.problem_identity_variation

alias problem_local_symmetry :=
  _root_.LeanPool.C19Gauge.Submission.problem_local_symmetry

alias problem_discrete_continuity :=
  _root_.LeanPool.C19Gauge.Submission.problem_discrete_continuity

alias problem_smooth_maxwell :=
  _root_.LeanPool.C19Gauge.Submission.problem_smooth_maxwell

alias problem_plane_preserved :=
  _root_.LeanPool.C19Gauge.Submission.problem_plane_preserved

alias problem_rank_bound :=
  _root_.LeanPool.C19Gauge.Submission.problem_rank_bound

alias problem_Axial_native_density_limit :=
  _root_.LeanPool.C19Gauge.Submission.problem_Axial_native_density_limit

alias problem_Face_ampere :=
  _root_.LeanPool.C19Gauge.Submission.problem_Face_ampere

alias problem_Face_source_without_matter :=
  _root_.LeanPool.C19Gauge.Submission.problem_Face_source_without_matter

alias problem_Matter_continuity :=
  _root_.LeanPool.C19Gauge.Submission.problem_Matter_continuity

alias problem_Matter_neutral_mismatch :=
  _root_.LeanPool.C19Gauge.Submission.problem_Matter_neutral_mismatch

alias problem_Matter_mismatch_exists :=
  _root_.LeanPool.C19Gauge.Submission.problem_Matter_mismatch_exists

alias problem_Matter_paired_obstruction :=
  _root_.LeanPool.C19Gauge.Submission.problem_Matter_paired_obstruction

alias problem_LocalTensor_opticalMetric :=
  _root_.LeanPool.C19OpticalMetric.Submission.problem_LocalTensor_opticalMetric

alias problem_LocalTensor_rotatingBackground :=
  _root_.LeanPool.C19OpticalMetric.Submission.problem_LocalTensor_rotatingBackground

alias problem_LocalTensor_realized :=
  _root_.LeanPool.C19OpticalMetric.Submission.problem_LocalTensor_realized

alias problem_LocalTensor_speedLimit :=
  _root_.LeanPool.C19OpticalMetric.Submission.problem_LocalTensor_speedLimit

alias problem_LocalTensor_vacuumLimit :=
  _root_.LeanPool.C19OpticalMetric.Submission.problem_LocalTensor_vacuumLimit

end LeanPool.LatticeDiracDerivation.Submission
