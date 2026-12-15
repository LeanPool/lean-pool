/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113IsingTheoremOne
public import LeanPool.FiniteStrictKMSLocality.C113PhysicalWidthInjectivity
public import LeanPool.FiniteStrictKMSLocality.C113PhysicalIsingUpper
public import LeanPool.FiniteStrictKMSLocality.C113PhysicalIsingRightUpper
public import LeanPool.FiniteStrictKMSLocality.SolutionAppendixF
public import LeanPool.FiniteStrictKMSLocality.SolutionBR12

/-!
# Sharp jump support for strict-KMS Ising thermalization

Source: url:https://github.com/VanGogh7777/c113-lean/tree/cde9dc18e7e75488195db907f95e9fde6ce7be2a/headline
Authors: Mark Gladden
Status: verified
Main declarations: `C113.physical_ising_sharp_jump_width_minima`,
  `C113.physical_forward_tail_injective`, `C113.JW.exists_physical_ising_primitive_boundary`,
  `C113.JW.exists_physical_ising_primitive_right_boundary`,
  `C113AppendixF.physical_restriction_bound`, `C113AppendixF.single_jump_common_time_lower_bound`,
  `C113Pilot.exists_base_bridge_scalar_kernel_and_gap_of_sector_i16`
Tags: quantum-channels, matrix-analysis, mathematical-physics
MSC: 81S22, 47D06, 81Q10
-/
