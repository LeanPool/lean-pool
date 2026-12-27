/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LatticeTransport.Basic
public import LeanPool.LatticeTransport.Dispersion
public import LeanPool.LatticeTransport.Energy
public import LeanPool.LatticeTransport.Falsification
public import LeanPool.LatticeTransport.Propagation

/-!
# Lattice transport on the half-line: sharp propagation, energy flux, and checkerboard growth

Source: url:https://github.com/malahydeal/lean-pool/tree/af69e6703f864465975f6675c5dd775f2b350650/LeanPool/LatticeTransport
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.LatticeTransport.evolve_is_solution`,
  `LeanPool.LatticeTransport.solution_unique`, `LeanPool.LatticeTransport.superposition_reversal`,
  `LeanPool.LatticeTransport.finite_speed`, `LeanPool.LatticeTransport.domain_of_dependence`,
  `LeanPool.LatticeTransport.front_sharp`, `LeanPool.LatticeTransport.no_superluminal_signal`,
  `LeanPool.LatticeTransport.energy_flux_identity`,
  `LeanPool.LatticeTransport.energy_conserved_zero_flux`,
  `LeanPool.LatticeTransport.energy_nonneg_stable`, `LeanPool.LatticeTransport.dispersion_relation`,
  `LeanPool.LatticeTransport.group_velocity_bound`, `LeanPool.LatticeTransport.stability_threshold`,
  `LeanPool.LatticeTransport.checkerboard_amplitude_growth`,
  `LeanPool.LatticeTransport.falsification_kill_criteria`,
  `LeanPool.LatticeTransport.capstone_lattice_transport`
Tags: mathematical-physics, lattice, causality, falsification
MSC: 82B20, 35L05
-/
