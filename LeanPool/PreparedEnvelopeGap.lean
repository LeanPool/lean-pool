/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedEnvelopeGap.Falsification
public import LeanPool.PreparedEnvelopeGap.Submission

/-!
# PreparedEnvelopeGap

The envelope of the compensated C19 site energy
`compF S0 y = (y - 361)^6 / (4 * 19^8) + (S0^2 - y^2) / 4`,
imported from merged `PreparedStability`, is not attained
rationally, quantitatively. The coexistence threshold
`3 * (y - 361)^4 = 19^8` has no rational solution: fourth
powers mod `16` are `0` or `1` and `19^8` is `1` mod `16`,
so an integer solution forces both entries even and
infinite descent excludes it. A rational displacement with
denominator `b` misses the threshold equation by at least
`1 / b^4`. The rational envelope line of slope `-361 / 2`
lies strictly under the energy at every rational density
with exact deficit; the integer optimum is displacement
`274`, pair `87` and `635`, deficit below `1 / 6` per
site; every finite rational chain at mean `361` and
nonnegative coupling lies strictly above the envelope;
the integer pair beats uniformity exactly below coupling
`11347157265 / 67934252164`.

C19 action input is Greg D. Partin's published model,
credited distinctly; he is not a coauthor and no C19Core
theorem is imported. Candidate only: preparation existence,
full C19 stability, and measured bounce remain open.

Provenance: AI. Kai wrote most of the Lean proofs; Joe Bolle
provided research direction, design, selection, and review
and is responsible author and submitter.
-/
