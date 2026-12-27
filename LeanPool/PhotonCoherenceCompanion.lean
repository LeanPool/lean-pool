/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# PhotonCoherenceCompanion: a finite spectral companion

Original Lean formalization by Joe Bolle with Kai (AI
assistant), directed by Joe Bolle.  The Lean code is licensed
under Apache-2.0; see the project card.  Candidate finite
analogue only.  Claims only what Lean proves.

This package is a companion to the proposal by Fierthraix in
LeanPool issue #1550, "Wigner negativity coherence floor",
with extension issues #1546 and #1548.  Fierthraix is the
original proposer; the background repository
`Fierthraix/photon-coherence-floor` (v1.0.0, MIT), prepared
with OpenAI Codex for Fierthraix, is credited as the source
of the question.  No code is copied from that repository,
and this package does not state or claim Fierthraix's
`Photon.all_budgets` or `Photon.sharp_rank` results.  If the
pool prefers a single project, this companion is meant to be
folded beside Fierthraix's, not to compete with it.

What is proved here is an original finite analogue over
`Rat`: a packet is read on its first `n` modes, weights have
a finite mass and purity, amplitudes have a linear coherence
sum and a squared coherence sum.  Nonnegative weights of
mass one have purity at most one, with equality exactly for
weights in `{0, 1}`, and purity at least the reciprocal mode
count; a fixed linear coherence sum forces a squared-sum
floor met exactly by flat packets; a spectral cap bounds
purity; rank truncation splits squared coherence exactly
into kept part plus gap, the gap is antitone in rank and
positive exactly when a dropped mode is occupied, and a
captured packet obeys the floor at its effective rank;
coherence budgets are monotone, survive truncation, and
cannot be repaired by adding modes; squared coherence is
convex under interpolation between packets, so endpoint
budgets hold along the whole segment; and the scalar
summaries do not identify the packet, by explicit
counterexample, which is what makes the bounds usable as
falsification tests.

There is no Wigner function, density operator, Hilbert
space, continuum limit, or measured photon data in this
package, and no claim that a physical coherence floor holds
is proved.  Provenance is mixed: the question and original
proposal are Fierthraix's (MIT background); this Lean
development is original work by Joe Bolle with Kai and is
Apache-2.0.  Joe Bolle is the responsible author.

Entry point: `LeanPool.PhotonCoherenceCompanion.Imports`.
-/
