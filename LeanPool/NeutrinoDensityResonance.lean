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
Authors: Joseph Bolle, Kai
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
  `LeanPool.NeutrinoDensityResonance.width_constrained_jump_dynamics`,
  `LeanPool.NeutrinoDensityResonance.pair_relaxation_identification`,
  `LeanPool.NeutrinoDensityResonance.physical_input_scope`,
  `LeanPool.NeutrinoDensityResonance.ramp_crossing_nonnegative`,
  `LeanPool.NeutrinoDensityResonance.matter_density_from_signed_cosine`,
  `LeanPool.NeutrinoDensityResonance.width_jump_bounds`,
  `LeanPool.NeutrinoDensityResonance.width_population_strict_decay`,
  `LeanPool.NeutrinoDensityResonance.width_population_geometric_decay`,
  `LeanPool.NeutrinoDensityResonance.width_population_physical_convergence`,
  `LeanPool.NeutrinoDensityResonance.driven_jump_admissible_iff`,
  `LeanPool.NeutrinoDensityResonance.width_population_offset_product`,
  `LeanPool.NeutrinoDensityResonance.width_population_ceiling_exact`
Tags: mathematical-physics, neutrino, interface, falsification
MSC: 81V35, 85A05
-/

/-!
## Mathematical overview

Exact rational matter-mixing relations and a candidate population model. With positive
vacuum scale and mixing input, maximal mixing occurs exactly at resonance. Positive vacuum
term and matter potential exclude antineutrino resonance after the potential changes sign.
Signed cosine recovers the potential from a supplied positive rational gap with the prescribed
square, and density recovery requires known nonzero coupling. The algebraic ramp can overshoot;
from below one half, the model jump is admissible exactly for targets in the closed interval
from the initial population to one half. The jump is half the width score. With positive vacuum
scale, mixing input and potential change, the width schedule gives an exact product of step
factors. Widths between the threshold and a finite ceiling give a uniform geometric
bound attained by the constant ceiling schedule. The Particle Data Group supplies the
conventional matter-mixing relations.

The conventional gap, mixing and sign formulas are credited to Section 14.5 of the Particle Data Group
neutrino review, equations (14.58) and (14.60)–(14.63). Joseph Bolle’s background paper is archived
at DOI 10.5281/zenodo.24525538 under CC BY 4.0. Greg D. Partin’s C19 lattice is separate background.
-/
