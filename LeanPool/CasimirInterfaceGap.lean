/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CasimirInterfaceGap.Attainment
public import LeanPool.CasimirInterfaceGap.Basic
public import LeanPool.CasimirInterfaceGap.Evolution
public import LeanPool.CasimirInterfaceGap.Falsification
public import LeanPool.CasimirInterfaceGap.Regimes

/-!
# CasimirInterfaceGap

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known Casimir
relation and the specified dynamics.

Known relation: two uncharged conducting plates
attract with pressure falling as the inverse fourth
power of separation; in declared units pressure is
a declared coefficient over the fourth power of the
gap. Candidate: density is the sector, sigma is the
interface width, and the gap the boundary force
sees is separation plus sigma, so pressure is
suppressed against sharp by the fourth power of gap
over effective gap, the two-gap pressure ratio
softens toward one, a root readout identifies sigma
exactly, a third gap must satisfy an exact
consistency condition, coupled gap and width
relaxation has exact closed forms and attains every
tolerance at stable gains, exact finite arrival only
from target or unit gain, spring balance and pull-in
are governed by an exact positive stiffness,
single-gap and coefficient obstructions and exact
kill criteria are proved. Background: Joseph Bolle,
Zenodo DOI 10.5281/zenodo.24525538, CC BY 4.0,
distinct from this Apache-2.0 source. C19 foundation
is Greg D. Partin's construction, credited
distinctly; not a coauthor, no C19 result used.
Physical realization remains open.
-/
