/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# WignerMassCompanion: finite Fock-truncation companion to issue #1546

Original Lean formalization by Joe Bolle with Kai (AI
assistant) as companion only, directed by Joe Bolle.  The
Lean code is licensed under Apache-2.0; see the project
card.  Claims only what Lean proves.

This package is a companion to LeanPool issue #1546, which
proposes Fierthraix's `wigner-mass-energy` v1.0.0 for
import.  That work is MIT-licensed, and OpenAI Codex
developed its argument and formalization for Fierthraix.
No code is copied from it, and none of its headline
theorems is restated or claimed here: this package does
not prove a finite witness at fixed absolute Wigner mass,
a pure-state infimum at fixed mass, or nonattainment for
the true Wigner mass.  Those are Fierthraix's results, in
an analytic model where the Wigner function and its
absolute integral are defined.  The context named in the
issue, a pure energy-bounded restriction of Arnhem et al.,
Eqs. (130)-(132), with a prior refutation of the
unrestricted conjecture using mixed states, is background
only and is not formalized here.

Instead, this package builds an original, exactly rational
finite model: nonnegative weights on photon numbers below
a cutoff, with total mass, mean photon number, and a
parity proxy (even weight minus odd weight, the finite
diagonal analogue of Wigner-origin sign information).
The proxy is clearly not the Wigner function and not its
absolute integral.  In this model the absolute proxy never
exceeds the mass, so no normalized truncation presents a
proxy above one; odd weight is at most the mean photon
number, so a parity deficit `c` costs mean at least
`(1 + c) / 2`, attained exactly at level one; a negative
proxy needs mean above `1 / 2`, and the strict sign flip
has infimum `1 / 2` with no minimum, while deficit above
one is infeasible; even levels are invisible to the
proxy; truncation tails obey an exact Markov bound and
budget the proxy error; scaling leaves normalized ratios
invariant; and mixtures interpolate mass, mean, and proxy
linearly between endpoints, never beating the better one.

The value of the companion is the contrast, stated as
theorems: diagonal odd weight pays for parity at rate
one, and conflating the origin proxy with absolute Wigner
mass is falsified at exact rational thresholds.  Whatever
the true mass construction does, it does it through
coherence structure this diagonal model does not have.

Entry point: `LeanPool.WignerMassCompanion.Imports`.
-/
