/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# MuonProtocol: blinded, pre-registered decision protocol

Original Lean formalization by Joe Bolle with Kai (AI
assistant), directed by Joe Bolle.  The Lean code is licensed
under Apache-2.0; see the project card.  Candidate model
only.  Claims only what Lean proves.

Focus: what a blinded, pre-registered muon analysis can and
cannot decide.  Offset blinding is safe exactly in
equivariant form and flips fixed-threshold verdicts for some
outcome at any nonzero offset; a post-hoc threshold always
manufactures either verdict; interval verdicts against a
registered threshold are a trichotomy whose inconclusive
case is exactly straddling, with precision deciding exactly
off the boundary; error budgets compose by correlation with
the declared lattice term dominant and experimental
improvement alone unable to decide; three sigma at the
declared 0.3 to 0.5 sigma signal needs 36 to 100 independent
bins; HVP method choice by closeness is a midpoint rule,
robust exactly when the gap exceeds the sum of radii;
tolerance agreement across bins is not transitive and chains
drift at `n * tol`.

Distinct from the companion MuonAnomaly project (PR #1595),
which covers the kappa overshoot intervals, forced coupling
interval, and falsification modes of the declared coupling
model.  No kappa appears here, kappa remains underived, the
declared residual 38/63 is under one sigma and not a
detection, and no claim that nature uses the coupling or
that either HVP method is correct is proved.  The C19
lattice foundation behind the source model is Greg D.
Partin's construction, credited as background only.

Background only: Joe Bolle, "Muon g-2 as a Local Probe of
Universal Oscillation in the Superfluid Bubble Universe",
Zenodo DOI 10.5281/zenodo.24525372, and Joe Bolle, "A
Time-Binned Muon Test of Universal Oscillation in the
Superfluid Bubble Universe" (muon test protocol), Zenodo DOI
10.5281/zenodo.24614179.  Those published papers are CC BY
and are cited for background and declared inputs only; this
Lean development is original, is Apache-2.0, and does not
formalize the papers as a whole.  Declared inputs (residual
38, uncertainty 63, experimental 14.8, lattice 62, HVP 6931
and 6845, method gap 223, signal 0.3 to 0.5 sigma) are
rounded values stated there; the link from the papers to
those numbers is not proved in Lean.

Entry point: `LeanPool.MuonProtocol.Imports`.
-/
