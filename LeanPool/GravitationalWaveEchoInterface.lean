/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.GravitationalWaveEchoInterface.Attainment
public import LeanPool.GravitationalWaveEchoInterface.Basic
public import LeanPool.GravitationalWaveEchoInterface.Evolution
public import LeanPool.GravitationalWaveEchoInterface.Falsification
public import LeanPool.GravitationalWaveEchoInterface.Regimes

/-!
# GravitationalWaveEchoInterface

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known interface
relations and the specified dynamics.

A wave meeting an impedance step reflects inside unit
magnitude with sign given by impedance ordering;
reflected plus transmitted energy is one. A density
sector cavity of width sigma would return echoes
spaced by the round-trip delay, amplitudes retaining
by the cavity retention each trip, width relaxing to
target. Echo and width attainment within every
tolerance, finite-arrival obstruction, driven
attainment, exact regimes, identification channels,
energy-sign and delay-scaling obstructions, and kill
criteria are proved. No echo detection is claimed.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. C19 foundation is Greg D.
Partin's construction, credited distinctly; not a
coauthor, no C19 result used. Physical realization
remains open.
-/
