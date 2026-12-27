/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# LatticeModeSum

Original Lean formalization by Joe Bolle with Kai,
released under Apache-2.0 as in the file headers.
Candidate model only. Claims only what Lean proves.

A declared finite harmonic chain: `N` sites, `N`
modes `k = 1, ..., N`, acoustic branch
`modeFreq f0 k N = f0 * k / (N + 1)` at declared
frequency scale `f0`, algebraic dispersion surrogate
`x * (2 - x)` at normalized wave number
`x = k / (N + 1)`, zero-point energy `h * f / 2` per
mode, classical equipartition and declared rational
freeze-out surrogates for thermal energy and heat
capacity in units with Boltzmann constant `1`. Exact
finite power sums by induction give exact totals:
frequency sum `f0 * N / 2`, squared-frequency and
dispersion sums in closed form, zero-point total
`h * f0 * N / 4`, equipartition total `N * T`,
density-of-states counting `countLE N M = min N M`,
heat-capacity enclosures, and large-`N` per-site
enclosures with explicit error `1 / (6 * (N + 1))`.
Against that, the unnormalized cutoff sum at fixed
spacing is exactly `delta * K * (K + 1) / 2`:
quadratic divergence with an explicit threshold,
doubling factor `4 - 2 / (K + 1)` in `[3, 4)`, and
no cutoff-independent finite total. Falsification
kill criteria and a capstone close the project.

Overlap fence. StringModes proves single-spectrum
discrimination between competing tower laws for one
spectrum. This project proves none of that; its
subject is finite-chain sums and thermodynamics of
one declared branch. The shared surface is only
modes named by a positive integer index.

Background: Joseph Bolle main paper, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 Lean source. The chain model is a
declared specified model, not extracted from that
record. The C19 lattice foundation is Greg D.
Partin's construction (c19-core), credited
distinctly; Partin is not a coauthor, and no
derivation from C19 dynamics, no branch derivation,
and no Bose factor are claimed. The dispersion and
thermal functions are declared algebraic surrogates,
not sine or exponential formulas.

Entry point: `LeanPool.LatticeModeSum.Imports`.
-/
