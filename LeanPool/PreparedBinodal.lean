/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedBinodal.Falsification
public import LeanPool.PreparedBinodal.Submission

/-!
# PreparedBinodal

Binodal threshold of the compensated C19 site energy:
the supporting line that merged `PreparedStability` left as
an explicit hypothesis, unresolved, is characterized
exactly. For `compF S0 y = (y - 361)^6 / (4 * 19^8)
+ (S0^2 - y^2) / 4` imported from `PreparedStability`, the
tangent gap factors as `(x - y)^2` times a bracket
minimized at the reflected density `722 - y`. The
supporting tangent line at `y` exists for all rational site
densities if and only if `19^8 <= 3 * (y - 361)^4`; at
integer resolution, for `y <= 86` or `y >= 636`, and at no
slope at all for `87 <= y <= 635`. The binodal region is
strictly outside the spinodal region of
`PreparedStability`: bands `87..177` and `545..635` are
locally convex (`compFpp y > 0`) but globally unsupported,
with `177` and `545` reflecting to each other at exact
negative gap. In the stable region the constant profile is
the unique same-mean finite-chain minimizer at nonnegative
coupling, discharging the imported minimizer hypothesis.

C19 action input is Greg D. Partin's published model,
credited distinctly; he is not a coauthor and no C19Core
theorem is imported. Candidate only: preparation existence,
full C19 stability, and measured bounce remain open.

Provenance: AI. Kai wrote most of the Lean proofs; Joe Bolle
provided research direction, design, selection, and review
and is responsible author and submitter.
-/
