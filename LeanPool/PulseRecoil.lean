/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# PulseRecoil

Original Lean formalization by Joe Bolle with Kai, released under Apache-2.0
as in the file headers. Candidate model only. Claims only what Lean proves.

The specified source model is a discrete harmonic chain: Nat-indexed sites,
site masses, displacements, and velocities over `Rat`, nearest-neighbour
springs of stiffness `k`, bond tension `k * (u (i+1) - u i)`, and a light
pulse carrying declared momentum `E / c`. This project proves momentum
balance over finite segments by telescoping bond forces (induction on
segment length), total momentum conservation under free ends, exact momentum
exchange under fixed or driven ends, the recoil velocity `-(pulse / M)` and
recoil energy `pulse^2 / (2 * M)` of a finite block, recoil sign and
direction, exact scaling in pulse momentum and block mass, a finite-sum
Cauchy energy-momentum bound proved by induction, the exact excess-energy
decomposition around the centre-of-mass velocity, and falsification
thresholds for sign, speed, mass-doubling ratio, momentum leak, and energy.

Overlap fence. BounceInterface proves the sharp-interface reflection law,
ColdFrontMeasured proves measurement theory for that law, and StringModes
proves normal-mode facts. This project contains no reflection coefficient,
no impedance ratio, no cold front, and no mode spectrum, and re-proves none
of their mains; its subject is recoil and momentum: where segment momentum
goes, what a pulse takes, and what the block must do in return. Recoil and
momentum, not a reflection law.

Background record: Joseph Bolle, main paper, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from this Apache-2.0 Lean
source. The chain, the pulse momentum `E / c`, and every threshold are
declared model inputs, not derived constants. The C19 lattice foundation is
Greg D. Partin's construction (c19-core), credited distinctly; Partin is not
a coauthor, and no derivation of this chain or of recoil from C19 dynamics is
claimed.

Entry point: `LeanPool.PulseRecoil.Imports`.
-/
