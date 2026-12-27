/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# LatticeTransport

Original Lean formalization by Joe Bolle with Kai,
released under Apache-2.0 as in the file headers.
Candidate model only. Claims only what Lean proves.

One specified source model: the discrete wave
equation on `Nat` sites over exact rationals,
`u (t+2) x = 2 u (t+1) x - u t x
  + c * (u (t+1) (x+1) + leftNb (u (t+1)) x
         - 2 u (t+1) x)`,
with mirror boundary `leftNb u 0 = u 1` at the
origin and declared coupling `c`. This project
proves existence and uniqueness of solutions,
superposition and reversibility, finite propagation
speed (support expands at most one site per step,
by two-step induction), domain of dependence, a
sharp spike front of amplitude `c ^ t`, no
superluminal signal, exact finite-segment energy
balance with two boundary flux terms, conservation
under zero flux, energy positivity in the stable
range, the algebraic dispersion relation and
discriminant sign condition, a squared
group-velocity bound `c (1-A) / (1-cA) ≤ c ≤ 1`,
the stability threshold `0 ≤ c ≤ 1` for every band
symbol, explicit checkerboard growth outside that
range, falsification kill criteria, and a capstone.

Overlap fence. StringModes treats the spectrum of
string modes; BounceInterface treats a
sharp-interface reflection law and its flux. This
project re-proves none of their mains and contains
no mode spectrum, reflection coefficient, or
impedance ratio: its subject is propagation,
causality, and energy flux of the transport update
itself.

Background record: Joseph Bolle, main paper,
Zenodo DOI 10.5281/zenodo.24525538, CC BY 4.0,
distinct from this Apache-2.0 Lean source. The C19
lattice foundation is Greg D. Partin's construction
(c19-core), credited distinctly; Partin is not a
coauthor, and no derivation of this equation from
C19 dynamics is claimed. Whether a physical lattice
realizes the update, and at what coupling, remains
open; the front amplitude identifies `c`, so it
cannot be retuned to absorb a failure.

Entry point: `LeanPool.LatticeTransport.Imports`.
-/
