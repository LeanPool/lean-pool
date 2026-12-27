/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.NeutrinoDensityResonance.Attainment
public import LeanPool.NeutrinoDensityResonance.Basic
public import LeanPool.NeutrinoDensityResonance.Evolution
public import LeanPool.NeutrinoDensityResonance.Falsification
public import LeanPool.NeutrinoDensityResonance.Regimes
public import LeanPool.NeutrinoDensityResonance.WidthDynamics

/-!
# NeutrinoDensityResonance

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known relations
and the specified dynamics.

A neutrino crossing matter is the density and width
spine tested where established physics already runs
on it. Matter potential proportional to density
detunes against a vacuum term; at one exact resonance
density mixing is maximal and the gap is at its floor,
symmetrically on both sides, so mixing alone cannot
tell which side of resonance the neutrino is on and a
side-resolving datum is necessary. Antineutrinos carry
the opposite sign and never resonate at positive
vacuum term. The candidate interface width governs
adiabaticity through an exact threshold width that
falls out of the relations; wider is strictly more
adiabatic with strictly smaller jump bound. Ramp,
population jump, and width growth evolutions have
exact closed forms, crossing and tolerance attainment,
driven attainment, and a finite-arrival obstruction.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from this
Apache-2.0 source. C19 foundation is Greg D. Partin's
construction, credited distinctly; not a coauthor, no
C19 result used.
-/
