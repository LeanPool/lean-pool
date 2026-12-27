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
Authors: Joe Bolle, Kai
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

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known flux
relation and the specified dynamics.

Superasymmetry is symmetry relative to density and
flow rate. Two sectors carry densities `x` and `y`
and flow rates `u` and `v`. The known relation is
flux: density times flow rate. Balance is equal
flux, `x * u = y * v`, not equal density. At balance
the apparent density asymmetry is exactly the
negative of the flow asymmetry, so unequal densities
can be the symmetric state and equal densities can
be the asymmetric one. A declared-gain transfer step
conserves total density exactly and multiplies the
flux imbalance by exactly `1 - g` per step. Signed
densities approach the unique balanced state for
gain `0 < g < 2` and positive flow rates. With
nonnegative initial densities, gain `0 ≤ g ≤ 1`
preserves nonnegativity. The finite-network extension
uses symmetric conductances to conserve total
density. Its local outgoing weight determines whether
every nonnegative density is preserved.
Exact closed forms, asymmetry evolution, dissipation,
tolerance attainment, finite-arrival
characterization, driven attainment, critical and
unstable gain regimes, positivity, swap and scaling
symmetry, readout obstruction, and falsification
kill criteria. Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. C19 foundation is Greg D.
Partin's construction, credited distinctly; not a
coauthor, no C19 result used. Physical realization
remains open.
-/
