/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedRingTopology.Falsification
public import LeanPool.PreparedRingTopology.Submission

/-!
# PreparedRingTopology

Closing the merged `PreparedStability` open chain into a
ring by adding exactly one bond, from the last site back
to the first, with the same imported bond law
`(kappa / 2) * (jump)^2`, flips the phase-separation
verdict at finite size. The equal two-block reflected
profile, `n` sites at `361 - d` and `n` sites at
`361 + d`, has open excess
`n * splitDelta S0 361 d + 2 * kappa * d^2` over uniform
(one interface) and ring excess
`n * splitDelta S0 361 d + 4 * kappa * d^2` (two
interfaces). It beats uniform on the open chain exactly
when `kappa < n * kappaCrit 361 d` and on the ring
exactly when `kappa < n * kappaCrit 361 d / 2`. At the
existing witness `d = 184`, `kappaCrit 361 184` lies
between `23 / 100` and `47 / 200`, so the flip interval
between the thresholds is nonempty at every block size:
same sites, same mean, same local energy, same bond
law, different topology, opposite verdict. Both critical
couplings grow linearly in `n`; the per-site ring
interface cost tends to zero in the exact epsilon sense;
coarsening four alternating sites into two blocks saves
exactly `4 * kappa * d^2`; the uniform ring profile is
the minimizer under a supporting line.

C19 action input is Greg D. Partin's published model,
credited distinctly; he is not a coauthor and no C19Core
theorem is imported. Candidate only: preparation
existence, full C19 stability, and measured bounce
remain open.

Provenance: AI. Kai wrote most of the Lean proofs; Joe
Bolle provided research direction, design, selection, and
review and is responsible author and submitter.
-/
