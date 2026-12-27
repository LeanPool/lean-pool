/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/


module

public import LeanPool.ColdFrontEvolution.Attainment
public import LeanPool.ColdFrontEvolution.Basic
public import LeanPool.ColdFrontEvolution.Measured

/-!
# Cold-front evolution: target attainment and observational witnesses

Source: url:https://github.com/malahydeal/lean-pool/tree/42681c437098c5e6e80459059515fe42d8863606/LeanPool/ColdFrontEvolution
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.ColdFrontEvolution.specialization_impedance`,
  `LeanPool.ColdFrontEvolution.front_evolution_linear_reversible`,
  `LeanPool.ColdFrontEvolution.front_finite_propagation`,
  `LeanPool.ColdFrontEvolution.front_segment_energy_balance`,
  `LeanPool.ColdFrontEvolution.front_interface_matching_unique`,
  `LeanPool.ColdFrontEvolution.front_packet_reflection_attainment`,
  `LeanPool.ColdFrontEvolution.front_steady_stream_attainment`,
  `LeanPool.ColdFrontEvolution.target_reflection_attainment`,
  `LeanPool.ColdFrontEvolution.reflection_sign_attainment`,
  `LeanPool.ColdFrontEvolution.a3667_evolved_window`,
  `LeanPool.ColdFrontEvolution.rxcj_evolved_window`,
  `LeanPool.ColdFrontEvolution.rxcj_temperature_witnesses`,
  `LeanPool.ColdFrontEvolution.evolved_front_ordering`,
  `LeanPool.ColdFrontEvolution.falsification_thresholds_sharp`,
  `LeanPool.ColdFrontEvolution.capstone_cold_front_evolution`
Tags: mathematical-physics, scattering, discrete-dynamics, attainment, interval-arithmetic
MSC: 81Q05, 35P25
-/

/-!
## Model and scope

Original Lean formalization by Joe Bolle with Kai, Apache-2.0.
Candidate model only. Claims only what Lean proves.
Bounce is predicted, not measured.

Cold-front evolution as a specialization, not a second
dynamics: `CoupledWaveReflection` at left impedance `1`
and right impedance `c * q` (density contrast `c` times
declared rational factor `q`), reusing its matching,
propagation, reversibility, segment balance, packet and
steady-state results, and the landed `BounceInterface`
cold-front intervals for A3667 and RXCJ0352.9+1941.
The additional content is the contrast-factor
parameterization, the prescribed dense-side amplitude
attaining a target (including exact cancellation), sign
and ordering of attained packets, explicit RXCJ0352
temperature pairs in the input intervals with negative,
zero, and positive evolved signs, and sharp
falsification thresholds.

Acoustic reading: `Z = rho * v`, so the factor
multiplying density contrast is the speed ratio; with
`v` proportional to `sqrt T`, `q ^ 2` is the dense to
light temperature ratio, carried as a stated hypothesis.
Propagation takes equal one-site steps in the lattice
coordinates on both half-chains; that discrete
assumption is separate from physical wave speeds and
needs side-dependent physical spacing or rescaling
under the acoustic reading. No physical realization,
continuum limit, or dispersion is claimed.

Overlap fence: CoupledWaveReflection is the generic
two-medium dynamics and BounceInterface the
sharp-interface law with cold-front boxes; neither
main is re-proved here. Background: Joseph Bolle,
Zenodo DOI 10.5281/zenodo.24525538, CC BY 4.0, distinct
from this Apache-2.0 source. C19 foundation is Greg D.
Partin's construction, credited distinctly; not a
coauthor, no C19 result used.
-/
