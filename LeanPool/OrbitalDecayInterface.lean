/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.OrbitalDecayInterface.Attainment
public import LeanPool.OrbitalDecayInterface.Basic
public import LeanPool.OrbitalDecayInterface.Evolution
public import LeanPool.OrbitalDecayInterface.Falsification
public import LeanPool.OrbitalDecayInterface.Interval
public import LeanPool.OrbitalDecayInterface.Regimes

/-!
# OrbitalDecayInterface

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known orbital
decay relations and the specified dynamics.

Known relations: the fourth power of semimajor axis
decays linearly under gravitational-wave emission,
carried as a declared quartic with a declared sharp
decay coefficient absorbing known constants, and
coalescence lifetime is quartic over decay rate;
binary-pulsar orbital-decay record cited
qualitatively only with no measured value used and
no DOI asserted. Candidate: decay reads through an
interface of width sigma at declared scale, so rate
falls below sharp, lifetime rises above sharp, rate
times lifetime is exactly the quartic, interval
readouts force sharp bounds, a rate readout recovers
sigma while a single rate cannot split coefficient,
scale, and width, linear quartic decay and
accumulated gap have exact closed forms, coalescence
is crossed in finite steps, exact arrival is
characterized, and exact kill criteria are proved.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. C19 foundation is Greg D.
Partin's construction, credited distinctly; not a
coauthor, no C19 result used. Physical realization
remains open.
-/
