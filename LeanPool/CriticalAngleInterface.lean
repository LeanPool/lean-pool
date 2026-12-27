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
# Critical angle interface: width moves the feasibility threshold

Source: url:https://github.com/malahydeal/lean-pool/tree/3c058f0f9e5c3602045ca53e6597c82f2ec34632/LeanPool/CriticalAngleInterface
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.CriticalAngleInterface.softening_exact`,
  `LeanPool.CriticalAngleInterface.feasibility_threshold`,
  `LeanPool.CriticalAngleInterface.critical_sine_ordering`,
  `LeanPool.CriticalAngleInterface.elimination_threshold`,
  `LeanPool.CriticalAngleInterface.ratio_closure_exact`,
  `LeanPool.CriticalAngleInterface.width_identification`,
  `LeanPool.CriticalAngleInterface.readout_threshold`,
  `LeanPool.CriticalAngleInterface.interval_readout_bounds`,
  `LeanPool.CriticalAngleInterface.interval_width_bounds`,
  `LeanPool.CriticalAngleInterface.interval_common_width`,
  `LeanPool.CriticalAngleInterface.interval_common_physical_width`,
  `LeanPool.CriticalAngleInterface.evolution_closed_form`,
  `LeanPool.CriticalAngleInterface.ramp_bounded_crossing_iff_first`,
  `LeanPool.CriticalAngleInterface.accumulation_exact`,
  `LeanPool.CriticalAngleInterface.tolerance_attainment`,
  `LeanPool.CriticalAngleInterface.finite_arrival_obstruction`,
  `LeanPool.CriticalAngleInterface.driven_attainment`,
  `LeanPool.CriticalAngleInterface.ratio_regimes`,
  `LeanPool.CriticalAngleInterface.scaling_regimes`,
  `LeanPool.CriticalAngleInterface.degeneracy_obstruction`,
  `LeanPool.CriticalAngleInterface.falsification_kill_criteria`,
  `LeanPool.CriticalAngleInterface.capstone_critical_angle_interface`
Tags: mathematical-physics, interface, falsification
MSC: 78A05, 78A10
-/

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
transmits. Algebraic readout bands are clipped at the sharp
sine. Physical transmitted-sine bands are also clipped at
one, and two bands admit a common width exactly when both
clipped bands are nonempty and their inverse intervals
overlap. A positive-step ramp has a strict crossing at a
sine at most one exactly when the first strict crossing
sample is itself at most one. A driven width target is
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
