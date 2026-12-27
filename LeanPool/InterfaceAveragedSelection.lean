/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.InterfaceAveragedSelection.Attainment
public import LeanPool.InterfaceAveragedSelection.Basic
public import LeanPool.InterfaceAveragedSelection.Evolution
public import LeanPool.InterfaceAveragedSelection.Falsification
public import LeanPool.InterfaceAveragedSelection.Interval
public import LeanPool.InterfaceAveragedSelection.Regimes

/-!
# InterfaceAveragedSelection

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known selection
relation, the measure averaging, and the specified
dynamics.

Known relation: in discrete replicator and
selection dynamics the share ratio multiplies by
the fitness ratio each step, selection favors one
type exactly while its fitness exceeds the rival
fitness, is neutral at equality, and the exclusion
direction flips past equality. The replicator and
selection record is cited qualitatively only with
no measured value used and no DOI asserted.
Candidate physical picture with derived width law:
type one occupies a bulk sector of measure H with
fitness a and an interface sector of measure sigma
with declared interface fitness c; specified
mixing dynamics drive density to uniform over total
measure H plus sigma, and average fitness at
uniform density is proved to be H times a plus
sigma times c over H plus sigma, not stipulated.
In the admissible flip regime c below b below a,
selection against rival b flips exactly past
critical width H times a minus b over b minus c,
while the fitness ratio times one minus the
balance share stays pinned at the balance share.
Interface fitness at or above the rival never
flips; bulk and interface at or below the rival
never win. Mixing and replicator dynamics are
declared model dynamics, separate from physical
interpretation. Interval readouts force sharp
attainable bounds, ramps cross in finite steps,
every tolerance is attained, exact finite arrival
is obstructed, and exact kill criteria are proved.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. C19 foundation is Greg
D. Partin's construction, credited distinctly; not
a coauthor, no C19 result used. Physical realization
remains open.
-/
