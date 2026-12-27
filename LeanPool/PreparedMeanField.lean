/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedMeanField.Falsification
public import LeanPool.PreparedMeanField.Submission

/-!
# PreparedMeanField

Candidate only. Claims only what Lean proves here.
Lean core only, no Mathlib.

Deep extension of the merged PreparedStability project:
its two-site transfer dynamics are extended to N-site
mean-field averaging, where every site moves the same
fraction `t` of its deviation toward the profile mean.
This is declared model dynamics, stated separately from
physical interpretation; it is not derived from full C19
dynamics and no physical relaxation rate is claimed.
The pair case is proved to reduce exactly to the merged
`relaxStep` and `relaxIter`.

Sum, mean, and length are conserved. The iterate has a
closed form with deviation scale `(1 - t)^n`. The local
energy and the full chain energy of every iterate are
exact polynomials in that scale whose coefficients are
the deviation moments of the initial profile; the
quadratic coefficient is `compFpp mean / 2` plus the bond
coupling contribution, so the sign of the merged
convexity function at the mean decides the leading
energy response to averaging.

For symmetric profiles the energy difference factors
exactly, giving a bracket sign threshold: a convex mean
dissipates under averaging, a small profile inside the
concave band anti-dissipates. The witness pair at mean
361 strictly gains local energy under every contracting
step, and the pair at mean 177 strictly loses it, tying
the merged spinodal band to a dynamical verdict.

Fixed points at nonzero rate are exactly the uniform
profiles. Inside the rate interval the second moment
falls below any tolerance in finitely many steps, unit
rate arrives in one step, rate two is a period-two
reflection preserving second moment and coupling, and
rates outside the interval expand the second moment and
never approach uniformity. Kill criteria are exact
contrapositives; there is no refit parameter.

The 361 and 19 inputs come from Greg D. Partin's C19
action through PreparedStability. Greg D. Partin is
credited distinctly and is not a coauthor; no C19Core
theorem is imported. Preparation existence, full C19
dynamical stability, and measured bounce remain open.

AI provenance: Kai wrote most of the Lean proofs.
Joe Bolle directed the research, designed and selected
the model, and reviewed the result. Joe Bolle is the
responsible author and submitter.
-/
