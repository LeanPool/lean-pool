/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# CriticalDensity

Original Lean formalization by Joe Bolle with Kai, released
under Apache-2.0 as in the file headers. Candidate model
only. Claims only what Lean proves.

Compensation feasibility of a declared prepared sector
`rho + p = S0` with `rho, p ≥ 0`: feasible densities are
exactly the interval `0 ≤ rho ≤ S0` with unique
compensation equal to the headroom `S0 - rho`; the sector
is affinely parametrized by occupancy, convex, nested in
the declared total, and tolerates perturbations exactly up
to the headroom. Densities classify into five exact phases
(negative, empty, interior, saturated, infeasible) with a
quarter-band occupancy partition inside the sector. Inside,
density and compensation trade one for one; above the
boundary `rho = S0` the declared total must step by at
least the overshoot, with the minimal step exact, and a
linear loading path crosses at one explicit rational time.
Over finitely many sites, aggregate feasibility,
pigeonhole forcing, and saturation rigidity hold.
Occupancy and compensation odds invert exactly inside the
sector; the declared total is not identifiable from
density alone or compensation alone (decoder
impossibility), while density plus compensation determines
it. In signed-amplitude variables `rho = a * a`, sign kept
explicit, feasibility is exactly an amplitude bound, with
boundary amplitudes at totals `177` and `545` enclosed
between consecutive integers and at `361` exactly `19` in
absolute value; no rational square root is claimed where
none exists.

Distinctness fence: DensityGradient (merged PR #1587)
carries sector masses, stiffness, and density gradients,
with the compensation boundary as one readout among many;
PreparedStability (PR #1590) carries the splitting,
Hessian, chain, and phase-separation stability theory of
the compensated potential, whose stability threshold near
`177.56` is a different boundary from `rho = S0`. This
project proves neither sector masses nor stability: it is
the feasibility geometry of the boundary itself
(parametrization, phases, stepping, aggregate rigidity,
readout identifiability, signed amplitude). `S0` is a
declared input throughout; no value of `S0`, no
prepared-sector existence, and no measured tie is proved.

Background record: Joseph Bolle, "Density-Gradient and
Bounce Gate Tests, Planet Y and AGC 322753 Stress Tests",
Zenodo DOI 10.5281/zenodo.25661461, CC BY 4.0. That
background license is distinct from this Apache-2.0 Lean
source. The C19 lattice/action context for the wider
programme is Greg D. Partin's work, credited distinctly in
the project card and `formalization.yaml`; Partin is not a
coauthor of this project, and no C19 result is used or
restated here.

Entry point: `LeanPool.CriticalDensity.Imports`.
-/
