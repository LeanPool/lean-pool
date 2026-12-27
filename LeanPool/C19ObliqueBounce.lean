/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.C19ObliqueBounce.Falsification
public import LeanPool.C19ObliqueBounce.Submission

/-!
# C19ObliqueBounce

Exact oblique-mode bounce on a prepared C19 density step.
Extension of the merged `BounceInterface`: full 19-point
stencil symbol derived from neighbor pair sums, affine
transverse reduction, exact propagating band, exact squared
impedance, and the reflection-sign criterion

`zSq2 - zSq1 = (rho2 - rho1) * signBracket / B^2`.

Axially the sign bracket is `6 * E`, so reflection sign always
follows density order inside the band, recovering the board.
Obliquely the bracket can go negative: at transverse mode
`cy = cz = 0`, scaled energy `6`, densities `1` and `11 / 10`
on a prepared step, the denser side has smaller impedance and
reflection sign flips against the density step. That is the
distinguishing prediction. Evanescent and degenerate `B = 0`
regimes are proved obstructions, not sign claims.

C19 action input is Greg D. Partin's published model, credited
distinctly; he is not a coauthor and no C19Core theorem is
imported. Prepared compensation and matching are Joe Bolle's
`BounceInterface` constructions. Candidate only: preparation
existence and stability in full C19, interface-bond dynamics,
and measured bounce remain open.

Provenance: AI. Kai wrote most of the Lean proofs; Joe Bolle
provided research direction, design, selection, and review and
is responsible author and submitter.
-/
