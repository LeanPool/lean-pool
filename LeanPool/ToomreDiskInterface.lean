/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.ToomreDiskInterface.Attainment
public import LeanPool.ToomreDiskInterface.Basic
public import LeanPool.ToomreDiskInterface.Evolution
public import LeanPool.ToomreDiskInterface.Falsification
public import LeanPool.ToomreDiskInterface.Interval
public import LeanPool.ToomreDiskInterface.Regimes

/-!
# ToomreDiskInterface

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known disk
dispersion relation and the specified dynamics.

Known relation: the Safronov-Toomre dispersion
relation for a rotating disk, squared frequency
equal to epicyclic term minus gravity coupling
times wavenumber plus dispersion squared times
wavenumber squared, with instability exactly
below squared Toomre parameter one; the disk
record is cited qualitatively only with no
measured value used and no DOI asserted.
Candidate: the disk interface has width sigma
adding in quadrature to sharp dispersion.
Rotation stabilizes long waves, dispersion
stabilizes short waves, gravity destabilizes
only a finite intermediate band, width moves
the fastest-growing wavenumber, shrinks the
band, and past an exact Pythagorean threshold
eliminates instability with marginal stability
attained at finite width. Peak, minimum, and
squared Toomre readouts must agree on one
dispersion, interval readouts force sharp
bounds, ramps cross stability in finite steps,
modal energy grows or decays by signed drive,
tolerance and driven targets are attained, and
exact kill criteria are proved. Background:
Joseph Bolle, Zenodo DOI 10.5281/zenodo.24525538,
CC BY 4.0, distinct from this Apache-2.0 source.
C19 foundation is Greg D. Partin's construction,
credited distinctly; not a coauthor, no C19
result used. Physical realization remains open.
-/
