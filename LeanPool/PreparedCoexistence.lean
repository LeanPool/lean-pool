/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedCoexistence.Falsification
public import LeanPool.PreparedCoexistence.Submission

/-!
# PreparedCoexistence

Common tangents of the compensated C19 site energy
`compF S0 y = (y - 361)^6 / (4 * 19^8) + (S0^2 - y^2) / 4`,
imported from merged `PreparedStability`, characterized
exactly. Equal slopes and tangent-equals-secant are two
quartic conditions in the shifted densities; their
difference factors as
`(u - v) * (u + v) * (2u^2 + uv + 2v^2)`, forcing any
rational common-tangent pair to reflect about `361` at the
threshold `3 * (x - 361)^4 = 19^8`, with common slope
`-361 / 2` and densities strictly between `86` and `87`
and between `635` and `636`. The rational line of that
slope lies under the energy everywhere and within `1 / 4`
at coexistence densities; the equal mixture beats
uniformity by `(x - 361)^2 / 6`; on a two-site chain the
pair wins exactly below coupling `1 / 6`.

C19 action input is Greg D. Partin's published model,
credited distinctly; he is not a coauthor and no C19Core
theorem is imported. Candidate only: preparation existence,
full C19 stability, and measured bounce remain open.

Provenance: AI. Kai wrote most of the Lean proofs; Joe Bolle
provided research direction, design, selection, and review
and is responsible author and submitter.
-/
