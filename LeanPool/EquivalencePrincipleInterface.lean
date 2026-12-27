/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.EquivalencePrincipleInterface.Attainment
public import LeanPool.EquivalencePrincipleInterface.Basic
public import LeanPool.EquivalencePrincipleInterface.Evolution
public import LeanPool.EquivalencePrincipleInterface.Falsification
public import LeanPool.EquivalencePrincipleInterface.Observations
public import LeanPool.EquivalencePrincipleInterface.Regimes

/-!
# Equivalence principle interface: physical readout ranges and pair observations

Source: url:https://github.com/malahydeal/lean-pool/tree/7af7e17c8878c3037a87f02254e77d53557b6e52/LeanPool/EquivalencePrincipleInterface
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.EquivalencePrincipleInterface.eotvos_null_condition`,
  `LeanPool.EquivalencePrincipleInterface.hesitance_width_identification`,
  `LeanPool.EquivalencePrincipleInterface.eotvos_exact_formula_inversion`,
  `LeanPool.EquivalencePrincipleInterface.three_body_closure_ratios`,
  `LeanPool.EquivalencePrincipleInterface.pair_step_curvature`,
  `LeanPool.EquivalencePrincipleInterface.closed_form_pair_evolution`,
  `LeanPool.EquivalencePrincipleInterface.modified_energy_invariant`,
  `LeanPool.EquivalencePrincipleInterface.driven_separation_attainment`,
  `LeanPool.EquivalencePrincipleInterface.driven_coupling_attainment`,
  `LeanPool.EquivalencePrincipleInterface.eventual_separation_exceedance`,
  `LeanPool.EquivalencePrincipleInterface.null_fall_attainment`,
  `LeanPool.EquivalencePrincipleInterface.width_coupling_regimes`,
  `LeanPool.EquivalencePrincipleInterface.eotvos_bound_saturation`,
  `LeanPool.EquivalencePrincipleInterface.readout_obstructions`,
  `LeanPool.EquivalencePrincipleInterface.falsification_kill_criteria`,
  `LeanPool.EquivalencePrincipleInterface.capstone_equivalence_principle_interface`,
  `LeanPool.EquivalencePrincipleInterface.physical_eotvos_fixed_couplings_iff`,
  `LeanPool.EquivalencePrincipleInterface.physical_eotvos_unit_couplings_iff`,
  `LeanPool.EquivalencePrincipleInterface.physical_readouts_identify_accelerations`,
  `LeanPool.EquivalencePrincipleInterface.physical_nonzero_readouts_feasible_iff`,
  `LeanPool.EquivalencePrincipleInterface.physical_zero_readout_feasible_iff`,
  `LeanPool.EquivalencePrincipleInterface.physical_readout_reconstruction_error`,
  `LeanPool.EquivalencePrincipleInterface.restoring_force_stability`
Tags: mathematical-physics, equivalence-principle, interface, falsification
MSC: 83C10, 83D05
-/

/-!
## Conventional measurement and candidate evolution

The Eötvös ratio is the acceleration difference divided by the mean
acceleration of two test bodies. MICROSCOPE used differential electrostatic
measurements to estimate the small-violation approximation.
[Touboul et al. and the MICROSCOPE Collaboration, equations (1) and (2)](https://doi.org/10.1103/PhysRevLett.129.121102)

The candidate model stipulates h = σ/(H + σ) and acceleration g(1 + c h).
The readout sign follows the coupling order at positive width and positive
normalized denominator. The pair update tracks signed relative displacement;
its second difference can be combined with the Eötvös ratio to check
admissibility and recover the two accelerations when the ratio is nonzero.
The algebraic drive formulas retain their own denominator hypotheses.
[Original Apache-2.0 Lean formalization](https://github.com/malahydeal/lean-pool/tree/7af7e17c8878c3037a87f02254e77d53557b6e52/LeanPool/EquivalencePrincipleInterface)

Joseph Bolle's Zenodo record (DOI 10.5281/zenodo.24525538, CC BY 4.0) and
Greg D. Partin's MIT-licensed C19 foundation supply background context.
-/

/-!
With a uniform positive field ceiling and a measured ratio separated from zero by more than its
error budget, the ratio and curvature error bounds control both reconstructed accelerations at
each sample. A separate linear restoring-force kick–drift model preserves a quadratic energy and
bounds both state coordinates when stiffness is positive and the step size squared times
stiffness is below four.
-/
