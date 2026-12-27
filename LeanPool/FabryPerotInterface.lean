/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.FabryPerotInterface.Attainment
public import LeanPool.FabryPerotInterface.Basic
public import LeanPool.FabryPerotInterface.Evolution
public import LeanPool.FabryPerotInterface.Falsification
public import LeanPool.FabryPerotInterface.Interval
public import LeanPool.FabryPerotInterface.Regimes

/-!
# FabryPerotInterface

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known Airy
relation and the specified dynamics.

Known relation: Fabry-Perot Airy transmission is
one over one plus the coefficient of finesse times
the squared sine of half the phase difference,
exactly one at resonance, trough one over one plus
the coefficient at antiresonance, half maximum
exactly where coefficient times squared sine equals
one; the Fabry-Perot record is cited qualitatively
only with no measured value used and no DOI
asserted. Candidate: interface width sigma against
scale H softens the sharp coefficient F to F times
H over H plus sigma. Width cannot touch the peak:
resonance stays exactly one at every width while
the trough rises, contrast falls, and the
half-maximum crossing dies exactly past the
critical width H times F minus one. Interval
readouts force sharp attainable bounds, ramps cross
in finite steps, every tolerance is attained,
exact finite arrival is obstructed, and exact kill
criteria are proved. Background: Joseph Bolle,
Zenodo DOI 10.5281/zenodo.24525538, CC BY 4.0,
distinct from this Apache-2.0 source. C19
foundation is Greg D. Partin's construction,
credited distinctly; not a coauthor, no C19 result
used. Physical realization remains open.
-/
