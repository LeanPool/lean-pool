/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.SuperasymmetryFlowDensity.Attainment
public import LeanPool.SuperasymmetryFlowDensity.Basic
public import LeanPool.SuperasymmetryFlowDensity.Evolution
public import LeanPool.SuperasymmetryFlowDensity.Falsification
public import LeanPool.SuperasymmetryFlowDensity.Regimes
public import LeanPool.SuperasymmetryFlowDensity.Transport

/-!
# Superasymmetry: symmetry relative to density and flow rate

Source: url:https://github.com/malahydeal/lean-pool/tree/b6fc39054719588b08b5c8b3a46c95f9741deb83/LeanPool/SuperasymmetryFlowDensity
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.SuperasymmetryFlowDensity.balance_characterization`,
  `LeanPool.SuperasymmetryFlowDensity.equilibrium_state`,
  `LeanPool.SuperasymmetryFlowDensity.step_transfer`,
  `LeanPool.SuperasymmetryFlowDensity.closed_form_evolution`,
  `LeanPool.SuperasymmetryFlowDensity.asymmetry_evolution`,
  `LeanPool.SuperasymmetryFlowDensity.dissipation`,
  `LeanPool.SuperasymmetryFlowDensity.balance_attainment`,
  `LeanPool.SuperasymmetryFlowDensity.finite_arrival_characterization`,
  `LeanPool.SuperasymmetryFlowDensity.driven_attainment`,
  `LeanPool.SuperasymmetryFlowDensity.critical_and_unstable_regimes`,
  `LeanPool.SuperasymmetryFlowDensity.positivity_and_bounds`,
  `LeanPool.SuperasymmetryFlowDensity.swap_and_scaling_symmetry`,
  `LeanPool.SuperasymmetryFlowDensity.readout_obstruction`,
  `LeanPool.SuperasymmetryFlowDensity.falsification_kill_criteria`,
  `LeanPool.SuperasymmetryFlowDensity.capstone_superasymmetry`,
  `LeanPool.SuperasymmetryFlowDensity.flux_transport_conserves_total`,
  `LeanPool.SuperasymmetryFlowDensity.flux_transport_nonnegative_iff`,
  `LeanPool.SuperasymmetryFlowDensity.flux_transport_spreads_positive`,
  `LeanPool.SuperasymmetryFlowDensity.flux_transport_two_sectors`,
  `LeanPool.SuperasymmetryFlowDensity.two_sector_flux_gains`
Tags: mathematical-physics, interface, symmetry, falsification
MSC: 85A05, 37N10
-/
/-!
## Model scope

The network update transfers density using the difference of neighboring fluxes.
Symmetric conductances conserve total density. With nonnegative gain, rates, and
conductances on a loopless network, the outgoing retention bound at every sector
characterizes preservation of nonnegative densities. Positive gain and a positive
incoming contribution give positive density at a destination that satisfies its
retention bound, with nonnegative rates, conductances, and densities.

At fixed total density, the two-sector case becomes PreparedStability's two-site
relaxation after translating the equal-flux equilibrium to the midpoint. Its sum
and difference formulas give the exact evolution. The flux coefficients can agree,
and positive rates with `0 < g ≤ 1` give movement toward the other flux when they
differ. Signed densities approach equilibrium for positive rates and `0 < g < 2`.

Joe Bolle and Kai authored the original two-sector development. The Lean Pool
follow-up adds the finite-network results and reuses the PreparedStability formulas.
The paper and C19 lattice references supply background. The transport law is a
candidate model with prescribed gain and conductances.
-/
