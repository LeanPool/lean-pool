/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.SeriesParallelCompanion.Basic
public import LeanPool.SeriesParallelCompanion.Network
public import LeanPool.SeriesParallelCompanion.Moments
public import LeanPool.SeriesParallelCompanion.Obstruction
public import LeanPool.SeriesParallelCompanion.Falsification

/-!
# SeriesParallelCompanion: finite core for series-parallel moments

Original finite-core companion by Joe Bolle with Kai (AI
assistant), directed by Joe Bolle, licensed Apache-2.0.
Claims only what Lean proves here.

Companion to LeanPool issue #1542, the original proposal
by Fierthraix, "Cubic obstruction for power moments of
series-parallel resistance" (repository
Fierthraix/series-parallel-power-means, which is
Fierthraix's own work under its own terms; this
companion's Apache-2.0 license covers this companion code
only and claims no license over the original).  No code
or theorem is copied from Fierthraix's repository, the
original cubic obstruction theorem is not reproved, and
it is not claimed here.  This package is framed as
"Companion to #1542", not as closing it; Fierthraix should
be consulted before any submission presenting it as
helping #1542, and if a reviewer prefers, the modules can
fold into the original project with credit lines intact.

The specified model is an inductive type of series-parallel
networks (leaf resistor, series node, parallel node) over
the rationals, with effective resistance, leaf count, and
power moments by recursion.  Proved by structural
induction: resistance is positive, at most the leaf sum,
with reciprocal at most total conductance; duality inverts
resistance; scaling scales resistance and moments;
resistance is monotone under the network operations; the
moment sequence is log-convex at every order, in
particular the cubic obstruction `m2^2 <= m1 * m3`, with
the power-mean chain; two-leaf and three-leaf defect
identities give exact obstruction thresholds with equality
iff leaves agree; equal-leaf chains attain every bound;
named moment triples are unrealizable; and moments and
resistance do not identify each other or the topology.

Background only, not formalized or claimed: Joe Bolle's
Zenodo paper DOI 10.5281/zenodo.24525538 (CC BY 4.0) and
Greg D. Partin's C19 work (MIT, Greg D. Partin is not a
coauthor of this companion).  Licenses are distinct:
Apache-2.0 for this companion, Fierthraix's original
repository is Fierthraix's, CC BY 4.0 for the Zenodo
background, MIT for Partin's C19.

Entry point: `LeanPool.SeriesParallelCompanion`.
-/
