/-
Copyright (c) 2026 Joseph Bolle. Released under Apache 2.0 license
as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.CoupledInterfaceIdentification.Basic
public import LeanPool.CoupledInterfaceIdentification.Dynamics
public import LeanPool.CoupledInterfaceIdentification.Falsification
public import LeanPool.CoupledInterfaceIdentification.Readouts

/-!
# CoupledInterfaceIdentification

Original Lean formalization by Joseph Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: declared inputs only.

One coupled interface state: densities, opposing
fluxes, compression, spreading, evolving width, and
column scale. Carrier is total flux over total
density and sharp reflection is density contrast,
both derived from the same state, never free
parameters. Equilibrium width is forced to spreading
over compression. Mass, bounce magnitude at two
wavenumbers, and phase clock are defined functions
of that one state and over-determine it: measured
readouts must satisfy explicit consistency relations
with no refit, violating one kills the coupled model
for that interface, agreement identifies width,
carrier, equilibrium ratio, and sharp contrast, and
scaled parameters give identical readouts so the
individual parameters stay non-identifiable. The
magnitude ansatz and Laplace kernels cannot both be
exact at positive load. Sigma and carrier are
identified inside the model, not derived from
nature; nothing is measured. Background: Joseph
Bolle, Zenodo DOI 10.5281/zenodo.24525538, CC BY 4.0,
distinct from this Apache-2.0 source. C19 spinor and
helicity sector is Greg D. Partin's construction,
credited distinctly; not a coauthor, no C19 result
used.
-/
