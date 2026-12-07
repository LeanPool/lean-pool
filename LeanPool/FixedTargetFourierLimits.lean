/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

/-!
# Fixed-target Fourier limits and exact noisy-shift bounds

Source: url:https://github.com/VanGogh7777/c153-lean/tree/7526e538bd74c11aa4c991ec3e4daf1c625628f8
Authors: Mark Gladden
Status: verified
Main declarations: `CXS61Lean3.BitReset.twoMass_explicit`,
  `CXS61Lean3.BitReset.iidTwoMass_actual_product`, `CXS61Lean3.BitReset.adjacent_jump_covariance`,
  `CXS61Lean3.BitReset.two_reset_total_variation`,
  `C153.BoundedStatesTV.noisy_shift_bounded_states_tv_floor`,
  `C153VenueSmoothing.binMass_second_score_identity`, `C153VenueSmoothing.secondDiffL1_bound`,
  `C153.GeneralAlgebraicity.probability_target_local_algebraicity`,
  `C153.GeneralFullFloor.positive_fourier_floor_of_circle_winding`,
  `C153.GeneralTV.positive_tv_floor_of_circle_winding`,
  `C153.PreparedRing.prepared_autonomous_ring_endpoint`,
  `C153.Memory.noisy_shift_explicit_finite_floor`,
  `C153.Memory.noisy_shift_certificate_asymptotics`, `C153.Memory.minimum_phases_memory_lower_bound`
Tags: fourier-analysis, probability, matrix-analysis
MSC: 60E05, 60J27, 60E15, 60E10
-/

module

public import LeanPool.FixedTargetFourierLimits.C153GeneralTV
public import LeanPool.FixedTargetFourierLimits.C153QuantitativeEndpoints
public import LeanPool.FixedTargetFourierLimits.SolutionBitreset
public import LeanPool.FixedTargetFourierLimits.SolutionNoisyshift
public import LeanPool.FixedTargetFourierLimits.SolutionSmoothing
public import LeanPool.FixedTargetFourierLimits.SolutionTargets

/-
Upstream NOTICE (https://github.com/VanGogh7777/c153-lean/blob/7a195afa1fa9840493b433cc5f1a84776993ab9d/targets/NOTICE)
C153 v0.11 manuscript and Lean formalization
Copyright 2026 Mark Gladden

The included manuscript and Lean code are distributed under the Apache License,
Version 2.0. Mark Gladden is the author and responsible maintainer. AI assisted
the manuscript and produced the Lean proofs under his direction.
-/
