/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CoupledWaveReflection.Attainment
public import LeanPool.CoupledWaveReflection.Basic
public import LeanPool.CoupledWaveReflection.Evolution
public import LeanPool.CoupledWaveReflection.Falsification
public import LeanPool.CoupledWaveReflection.Interface

/-!
# Coupled two-medium characteristic evolution and attained scattering packets

Source: url:https://github.com/malahydeal/lean-pool/tree/16535624e5a367b17ad7c9af7dd459028123bde0/LeanPool/CoupledWaveReflection
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.CoupledWaveReflection.evolution_linear_reversible`,
  `LeanPool.CoupledWaveReflection.finite_propagation_arrival`,
  `LeanPool.CoupledWaveReflection.segment_energy_balance`,
  `LeanPool.CoupledWaveReflection.interface_continuity_unique`,
  `LeanPool.CoupledWaveReflection.reflection_transmission_derived`,
  `LeanPool.CoupledWaveReflection.energy_flux_interface`,
  `LeanPool.CoupledWaveReflection.no_reflection_iff_matched`,
  `LeanPool.CoupledWaveReflection.sign_regimes`,
  `LeanPool.CoupledWaveReflection.energy_fractions_partition`,
  `LeanPool.CoupledWaveReflection.total_reflection_limits`,
  `LeanPool.CoupledWaveReflection.identifiability_ratio`,
  `LeanPool.CoupledWaveReflection.steady_mode_attained`,
  `LeanPool.CoupledWaveReflection.packet_reflection_attained`,
  `LeanPool.CoupledWaveReflection.falsification_kill_criteria`,
  `LeanPool.CoupledWaveReflection.capstone_coupled_wave_reflection`
Tags: mathematical-physics, wave-equation, interface, falsification
MSC: 35L05, 82B20
-/

/-!
## Characteristic evolution

Apache-2.0. Kai wrote most Lean proofs. Joe Bolle led the research, design, and review.
Candidate model only. Claims only what Lean proves.

Two half-chains with different stiffness and mass at the same wave
speed meet at an interface; declared parameters are the positive
impedances `zL`, `zR`. Sites carry right-going and left-going
characteristic amplitudes, pressure `p = r + l`, `Z * v = r - l`.
The explicit coupled step shifts bulk amplitudes one site in their
direction of travel and produces interface outgoing amplitudes as
the unique pair matching pressure and velocity for the incoming
amplitudes before the step and the outgoing amplitudes after it.
For incidence from one side, the outgoing amplitudes are the
incident amplitude times BounceInterface's imported reflection
and transmission coefficients. A steady stream is a fixed
point, and an incident packet iterated through the interface becomes
exactly the reflected and transmitted packets. Sign, bound, and
energy-fraction facts are BounceInterface results applied to those
attained amplitudes; the quantitative impedance thresholds are
threshold statements at positive impedances.

Reuse fence: BounceInterface supplies the sharp-interface
coefficient algebra and is imported, not duplicated; its stacks and
cold-front boxes are not used. LatticeTransport is a single chain
and is not used. No cold-front box, stack, or C19 sector claim. Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from this Apache-2.0
source. C19 foundation is Greg D. Partin's construction, credited
distinctly; not a coauthor, no C19 result used. Physical
realization remains open.
-/
