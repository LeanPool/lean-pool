/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.TwoFluidInterfaceNetwork.Attainment
public import LeanPool.TwoFluidInterfaceNetwork.Basic
public import LeanPool.TwoFluidInterfaceNetwork.Evolution
public import LeanPool.TwoFluidInterfaceNetwork.Falsification
public import LeanPool.TwoFluidInterfaceNetwork.Regimes

/-!
# TwoFluidInterfaceNetwork

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: declared inputs only.

Two fluids meet at interfaces in a network. Density
is the sector, sigma is interface width, opposing
fluxes drive each interface. Velocity is flux
difference over total density, still iff fluxes
balance. Width relaxes to equilibrium sigma,
spreading over compression, exact deviation factor,
closed forms, attainment, finite arrival, driven
attainment, compression regimes. Network gap
collision iff already closed or rear faster.
Reflection inverts to impedance ratio; reflected
plus transmitted energy equals one. Width alone
cannot separate scaled compression and spreading.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. C19 foundation is Greg D.
Partin's construction, credited distinctly; not a
coauthor, no C19 result used.
-/
