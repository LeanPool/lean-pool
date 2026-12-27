/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CoupledWaveReflection.Attainment
public import LeanPool.CoupledWaveReflection.Basic
public import LeanPool.CoupledWaveReflection.Evolution
public import LeanPool.CoupledWaveReflection.Falsification
public import LeanPool.CoupledWaveReflection.Interface

/-!
# CoupledWaveReflection

Original Lean formalization by Joe Bolle with Kai, Apache-2.0.
Candidate model only. Claims only what Lean proves.

Two half-chains with different stiffness and mass at the same wave
speed meet at an interface; declared parameters are the positive
impedances `zL`, `zR`. Sites carry right-going and left-going
characteristic amplitudes, pressure `p = r + l`, `Z * v = r - l`.
The explicit coupled step shifts bulk amplitudes one site in their
direction of travel and produces interface outgoing amplitudes as
the unique pair matching pressure and velocity. Coefficients are
derived from attained amplitudes: a steady stream is a fixed point,
and an incident packet iterated through the interface becomes
exactly the reflected and transmitted packets. Interface flux is
conserved through the evolution, no reflection iff impedances
match, sign regimes and total-reflection limits are quantitative.

Overlap fence: BounceInterface is a sharp-interface law with
coherent stacks and cold-front boxes; LatticeTransport is a single
chain. Neither main is re-proved; no cold-front box, stack, or C19
sector claim. Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from this Apache-2.0
source. C19 foundation is Greg D. Partin's construction, credited
distinctly; not a coauthor, no C19 result used. Physical
realization remains open.
-/
