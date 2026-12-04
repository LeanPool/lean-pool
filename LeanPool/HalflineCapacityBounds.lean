/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.C112Headline
public import LeanPool.HalflineCapacityBounds.C112BandProposition
public import LeanPool.HalflineCapacityBounds.SolutionDomain
public import LeanPool.HalflineCapacityBounds.SolutionFeasibility
public import LeanPool.HalflineCapacityBounds.SolutionGap

/-!
# Continuum capacity and bounded-band spectrum for fermionic backflow

Source: url:https://github.com/VanGogh7777/c112-lean/tree/81c21310b23b52b3f4a05489ff29a821690d97ef
Authors: Mark Gladden
Status: verified
Main declarations: `C112.continuumTheoremOne_verified`, `C112.ordinaryBandCompression_injective`,
  `C112.ordinaryBandCompression_nuclear`, `C112.ordinaryBandCompression_modes`,
  `C112PhysicalDomain.physical_form_domain`, `C112Pilot.Feasibility.normalized_orbital_uncertainty`,
  `C112Pilot.Feasibility.normalized_orbital_attains`,
  `C112Pilot.Feasibility.positive_density_budget_iff`, `C112DRE11.uniform_exact_lower_sub_upper`,
  `C112DRE11.endpoint_30_exact_gap`, `C112DRE11.uniform_lower_sub_upper`,
  `C112DRE11.exact_capacity_gap_from_native_bounds`
Tags: functional-analysis, fourier-analysis, variational-bounds
MSC: 46E35, 46N50, 81S07, 26D07, 81V74
-/
