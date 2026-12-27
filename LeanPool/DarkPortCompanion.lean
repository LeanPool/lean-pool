/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# DarkPortCompanion: finite core around the dark-port bound

Original finite-core companion by Joe Bolle with Kai (AI
assistant), directed by Joe Bolle, licensed Apache-2.0.
Claims only what Lean proves here.

This package helps the original proposer Fierthraix
(LeanPool issue #1545, "Dark-port photon statistics and
log-convexity under loss"; Fierthraix/dark-port-log-convexity
v1.0.0, MIT, developed with OpenAI Codex for Fierthraix),
whose detector inequality `p1^2 <= 2 * p0 * p2` is equation
(B8) of Hertz et al. (2026), DOI 10.1007/s40509-026-00402-0,
and who proves generating-function log-convexity under loss
in a quantum-optics model.  No code is copied from that
repository, its detector theorem is not reproved, and it is
not claimed here.  Fierthraix and Hertz et al.,
DOI 10.1007/s40509-026-00402-0, are credited for the
original result and source equation; Joe Bolle and Kai are
authors of this companion only.

What is proved is the finite rational core around that
bound: log-convexity implies it with constant one and
constant two is sharp; vanishing outer terms force the
middle term to vanish; log-convex sequences close under
mixture, pointwise product, affine loss reindexing, and
stride two; the quadratic generating discriminant at zero
is exactly the bound, is sign-controlled on its interval,
and transports under affine substitution by a square;
derivative coefficients carry the sharp factorial factor
`4/3`; interval data falsify the bound robustly; and
finite observations do not identify the tail.  No Hilbert
space, trace norm, limit, or physical state appears, and
no claim about any quantum system is proved.

Entry point: `LeanPool.DarkPortCompanion.Imports`.
-/
