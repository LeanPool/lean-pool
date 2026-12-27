/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.NeutrinoDensityResonance.Attainment
public import LeanPool.NeutrinoDensityResonance.Basic
public import LeanPool.NeutrinoDensityResonance.Evolution
public import LeanPool.NeutrinoDensityResonance.Falsification
public import LeanPool.NeutrinoDensityResonance.Regimes
public import LeanPool.NeutrinoDensityResonance.WidthDynamics

/-!
# Neutrino density resonance: maximal mixing at exact density, antineutrino sign obstruction, interface width adiabatic threshold

Source: url:https://github.com/malahydeal/lean-pool/tree/0f1b550b4cc4ceefa64ffa3be54352655814b4fc/LeanPool/NeutrinoDensityResonance
Authors: Joe Bolle, Kai
Status: verified
Main declarations: `LeanPool.NeutrinoDensityResonance.known_msw_relations`,
  `LeanPool.NeutrinoDensityResonance.resonance_maximal_mixing`,
  `LeanPool.NeutrinoDensityResonance.adiabatic_width_threshold`,
  `LeanPool.NeutrinoDensityResonance.density_ramp_evolution`,
  `LeanPool.NeutrinoDensityResonance.population_jump_evolution`,
  `LeanPool.NeutrinoDensityResonance.width_gamma_evolution`,
  `LeanPool.NeutrinoDensityResonance.resonance_crossing_attainment`,
  `LeanPool.NeutrinoDensityResonance.driven_attainment`,
  `LeanPool.NeutrinoDensityResonance.survival_attainment`,
  `LeanPool.NeutrinoDensityResonance.antineutrino_sign_obstruction`,
  `LeanPool.NeutrinoDensityResonance.resonance_side_obstruction`,
  `LeanPool.NeutrinoDensityResonance.density_identification_from_cos`,
  `LeanPool.NeutrinoDensityResonance.width_comparison`,
  `LeanPool.NeutrinoDensityResonance.falsification_kill_criteria`,
  `LeanPool.NeutrinoDensityResonance.capstone_neutrino_density_resonance`,
  `LeanPool.NeutrinoDensityResonance.ramp_crossing_nonnegative`,
  `LeanPool.NeutrinoDensityResonance.matter_density_from_signed_cosine`,
  `LeanPool.NeutrinoDensityResonance.width_jump_bounds`,
  `LeanPool.NeutrinoDensityResonance.width_population_strict_decay`,
  `LeanPool.NeutrinoDensityResonance.width_population_geometric_decay`,
  `LeanPool.NeutrinoDensityResonance.width_population_physical_convergence`
Tags: mathematical-physics, neutrino, interface, falsification
MSC: 81V35, 85A05
-/
/-!
## Model scope

The [Particle Data Group matter-propagation review](https://pdg.lbl.gov/2025/reviews/rpp2025-rev-neutrino-mixing.pdf#page=12)
supplies the two-flavor gap, mixing, resonance, and matter-potential sign.
For positive vacuum term and positive matter potential the sign reversal
prevents antineutrino resonance. A physically normalized signed cosine
readout requires a supplied positive rational gap with the prescribed
square. A known nonzero matter coupling recovers the density from the
potential.

The width rule and the use of its reciprocal score as each population jump
are candidate assumptions. Bounded widths above the threshold give geometric
convergence within the nonnegative population interval. The ramp bracket
and driven one-step jump have separate algebraic statements.
-/
