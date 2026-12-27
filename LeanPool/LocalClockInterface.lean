/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LocalClockInterface.Attainment
public import LeanPool.LocalClockInterface.Basic
public import LeanPool.LocalClockInterface.Evolution
public import LeanPool.LocalClockInterface.Falsification
public import LeanPool.LocalClockInterface.Regimes

/-!
# LocalClockInterface

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known clock
relation and the specified dynamics.

Known relation: a clock deeper in a gravitational
potential runs slower; in declared units the squared
local clock rate is one minus the potential depth,
the square carried so no root is taken. Candidate:
density is the sector, sigma is the interface width,
and the depth a local clock feels is the sharp depth
scaled by scale over scale plus sigma, so the clock
runs faster than sharp by exactly the held-back
share, deeper runs slower, wider runs faster, the
squared redshift between two clocks softens below
the sharp ratio, three clocks close exactly, an
absolute rate readout identifies sigma exactly while
ratios alone cannot, a wide enough interface keeps
the squared rate positive past the sharp stopping
depth, depth relaxation and accumulated phase have
exact closed forms and attain every tolerance at
stable gains, and exact kill criteria are proved.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. C19 foundation is Greg D.
Partin's construction, credited distinctly; not a
coauthor, no C19 result used. Physical realization
remains open.
-/
