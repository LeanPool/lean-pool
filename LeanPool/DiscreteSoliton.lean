/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# DiscreteSoliton

Original Lean formalization by Joe Bolle with Kai,
released under Apache-2.0 as in the file headers.
Candidate model only. Claims only what Lean proves.

A specified model, declared in full: the stationary
discrete nonlinear Schrodinger equation for a real
signed amplitude sequence on a half-line,
`mu * u (n+1) = -C * (u (n+2) + u n)
+ gamma * (u (n+1))^3`, with coupling `C`, cubic
coefficient `gamma` (focusing when positive in this
convention), and frequency `mu`. Exact rational
arithmetic throughout; squared amplitudes are
carried as squares, no square root is taken.

What is proved: amplitude-width relations on the
dimer (symmetric `gamma * A^2 = mu + C`,
antisymmetric `gamma * A^2 = mu - C`, splitting
exactly `2 * C`), the focusing versus defocusing
existence regime as a sign iff with a defocusing
obstruction, complete asymmetric dimer
characterization (`gamma * u * v = -C`,
`gamma * (u^2 + v^2) = mu`, pitchfork threshold
`mu > 2 * C`), trimer width-ratio relation, linear
geometric tail relation `mu * r = -C * (1 + r^2)`
with band exclusion (decaying tails force `mu`
strictly outside `[-2 * C, 2 * C]`), nonexistence
of an exact geometric nonlinear profile, geometric
tail decay by induction with finite norm control
`(1 - q) * norm ≤ sq (u 0)`, an explicit recurrence
step bound, dimer and finite-window norm-energy
identities, the Peierls-type site-versus-bond
pinning energy difference at fixed norm with its
defocusing flip threshold `gamma * B^2 = -2 * C`,
a reduced-model stability slope sign criterion
(branch norm slope exactly `2 / gamma`), kill
criteria, and a capstone.

Overlap fence. PreparedStability proves stability
of a prepared state under splitting and relaxation
dynamics; StringModes proves linear string mode
frequencies and oscillator energy. This project
contains no prepared-state splitting, no relaxation
iterate, and no string tension or mode frequency,
and re-proves none of their mains. Its subject is
the nonlinear stationary equation: branches,
thresholds, tails, pinning, and slope sign. The
linear tail here is the DNLS band comparison, not a
string mode.

Background record: Joseph Bolle, main paper,
Zenodo DOI 10.5281/zenodo.24525538, CC BY 4.0,
distinct from this Apache-2.0 Lean source. The C19
lattice foundation is Greg D. Partin's construction
(c19-core), credited distinctly; Partin is not a
coauthor, and no derivation of DNLS dynamics from
C19 is claimed. Whether a physical excitation obeys
this equation, and with what `C`, `gamma`, and
`mu`, remains open; complex phase, infinite-lattice
existence, and spectral stability of the linearized
operator are not formalized.

Entry point: `LeanPool.DiscreteSoliton.Imports`.
-/
