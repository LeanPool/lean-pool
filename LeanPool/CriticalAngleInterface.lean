/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CriticalAngleInterface.Attainment
public import LeanPool.CriticalAngleInterface.Basic
public import LeanPool.CriticalAngleInterface.Evolution
public import LeanPool.CriticalAngleInterface.Falsification
public import LeanPool.CriticalAngleInterface.Interval
public import LeanPool.CriticalAngleInterface.Regimes

/-!
# CriticalAngleInterface

Original Lean formalization by Joe Bolle with Kai,
Apache-2.0. Candidate model only. Claims only what
Lean proves. No added numbers: every quantity is a
declared input or falls out of the known Snell
relation and the specified dynamics.

Known relation: Snell's law in sine form, sharp
transmitted sine is index ratio times incident sine,
feasible exactly when it does not exceed one; the
refraction record (Snell 1621; Descartes 1637) is
cited qualitatively only with no measured value
used. Candidate: the sector is read through an
interface of width sigma, so the effective ratio is
softened, the transmitted sine falls below sharp,
the critical sine rises above sharp, and past the
exact elimination width every incident sine
transmits. Interval readouts force sharp attainable
bounds after intersecting with the feasible readout
range. The unbounded sine ramp crosses the critical
sine in finite steps; bounded samples at sine at
most one all transmit when the critical sine is at
least one, and can exceed it only below one without
jumping over the window. A driven width target is
attained uniquely; ratio and sine driven statements
are conditional uniqueness only. Exact kill criteria
are proved.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. C19 foundation is Greg D.
Partin's construction, credited distinctly; not a
coauthor, no C19 result used. Physical realization
remains open.
-/
