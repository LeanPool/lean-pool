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
public import LeanPool.SeriesParallelCompanion.Independence

/-!
# SeriesParallelCompanion: finite core for series-parallel moments

Original finite-core companion, licensed Apache-2.0.
Provenance is mix: Joe Bolle's human contribution is
direction, design, and review, and he is the responsible
author; Kai (AI assistant) carried out the Lean
formalization.  Claims only what Lean proves here.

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

Effective resistance is also proved independent of
representation and branch order in exact senses: a branch
enters either join only through its resistance, so
replacing it by an equal-resistance network or by its
equivalent single leaf changes nothing; joins commute and
associate; mirroring the tree changes neither resistance,
moments, nor leaf count.  Resistance itself scales with
the leaves, so it is not scale-independent; the normalized
ratios `resistance / m1` and `(1 / resistance) /
conductanceSum`, the product `resistance *
conductanceSum`, and the normalized cubic defect are
scale-independent.  Equality is characterized, not merely
attained: `resistance = m1` iff there is no parallel node
and `1 / resistance = conductanceSum` iff there is no
series node, strict otherwise, with equal-leaf chains
attaining both cases.  Fence: this independence does not
identify the network, since equal resistance can coexist
with different moments and leaf count and equal moments
of every order with different resistance.

Background only, not formalized or claimed: Joe Bolle's
Zenodo paper DOI 10.5281/zenodo.24525538 (CC BY 4.0) and
Greg D. Partin's C19 work (MIT, Greg D. Partin is not a
coauthor of this companion).  Licenses are distinct:
Apache-2.0 for this companion, Fierthraix's original
repository is Fierthraix's, CC BY 4.0 for the Zenodo
background, MIT for Partin's C19.

Entry point: `LeanPool.SeriesParallelCompanion`.
-/
