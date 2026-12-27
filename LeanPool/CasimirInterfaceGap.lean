/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CasimirInterfaceGap.Attainment
public import LeanPool.CasimirInterfaceGap.Basic
public import LeanPool.CasimirInterfaceGap.Consistency
public import LeanPool.CasimirInterfaceGap.Evolution
public import LeanPool.CasimirInterfaceGap.Falsification
public import LeanPool.CasimirInterfaceGap.Regimes
public import LeanPool.CasimirInterfaceGap.Spring

/-!
# Casimir interface gap: spring equilibrium and physical width readouts

Source: url:https://github.com/malahydeal/lean-pool/tree/eae239765c26ddcb4341bdae77f12eb4d7859e4a/LeanPool/CasimirInterfaceGap
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.CasimirInterfaceGap.spring_equilibrium_exists_iff`,
  `LeanPool.CasimirInterfaceGap.spring_maximum_equilibrium_unique`,
  `LeanPool.CasimirInterfaceGap.three_gap_physical_affine_iff`,
  `LeanPool.CasimirInterfaceGap.pressure_falloff_suppression`,
  `LeanPool.CasimirInterfaceGap.gap_ratio_softening`,
  `LeanPool.CasimirInterfaceGap.two_gap_identification`,
  `LeanPool.CasimirInterfaceGap.three_gap_consistency`,
  `LeanPool.CasimirInterfaceGap.pressure_tolerance_threshold`,
  `LeanPool.CasimirInterfaceGap.energy_work_bounds`,
  `LeanPool.CasimirInterfaceGap.evolution_closed_form`,
  `LeanPool.CasimirInterfaceGap.evolution_total_deviation`,
  `LeanPool.CasimirInterfaceGap.tolerance_attainment`,
  `LeanPool.CasimirInterfaceGap.finite_arrival_obstruction`,
  `LeanPool.CasimirInterfaceGap.driven_attainment`, `LeanPool.CasimirInterfaceGap.gain_regimes`,
  `LeanPool.CasimirInterfaceGap.spring_balance_pullin`,
  `LeanPool.CasimirInterfaceGap.width_scaling_regimes`,
  `LeanPool.CasimirInterfaceGap.single_gap_obstruction`,
  `LeanPool.CasimirInterfaceGap.falsification_kill_criteria`,
  `LeanPool.CasimirInterfaceGap.capstone_casimir_interface_gap`
Tags: mathematical-physics, interface, falsification
MSC: 81V10, 82D10
-/
/-!
## Spring equilibria and width readouts

For the candidate pressure `k / (d + sigma)^4`, a positive gap `d`
strictly below rest gap `D` balances the spring of stiffness `c` when
`k / c` equals `(D - d) * (d + sigma)^4`. If `(4 * D - sigma) / 5`
is positive, the attainable loads extend through the maximum there.
That maximum has a unique equilibrium. Otherwise the zero-gap load is
a strict upper bound for physical equilibria.

At a positive reference gap, a nonunit root ratio and a nonnegative
recovered width determine a unique nonnegative width. The inverse reuses
`ColdFrontMeasured.load_recovery`. Fitting two root ratios with a common
reference gap also requires the ScaleBridge affine consistency test.
The gap and width relax independently. Their sum enters the rational
pressure readout, which has a physical interpretation at an admissible gap
and width.

[Casimir's parallel-plate calculation](https://web.mit.edu/kardar/www/research/seminars/Casimir/Casimir1948.pdf)
supplies the ideal inverse-fourth-power pressure law.
[Lamoreaux's sphere–plate experiment](https://doi.org/10.1103/PhysRevLett.78.5)
provides qualitative background. The effective-gap and spring models are
candidate assumptions.
-/
