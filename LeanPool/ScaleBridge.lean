/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.ScaleBridge.Anchor
public import LeanPool.ScaleBridge.Dimensionless
public import LeanPool.ScaleBridge.Impedance
public import LeanPool.ScaleBridge.Replication
public import LeanPool.ScaleBridge.ThreeFront

/-!
# ScaleBridge: scale identifiability

Original Lean formalization by Joseph Bolle, directed by
Joseph Bolle and produced with Kai (AI assistant). The Lean
code is licensed under Apache-2.0; see the project card.
Candidate model only. Claims only what Lean proves.

Focus: scale identifiability. Degree-zero observables are
determined by ratios and cannot recover an absolute scale;
replication determines girth from mass only after density
and shape are declared; signed impedance bounce `rSharp`
sees only an impedance ratio; `k*w` sees only width over
carrier wavelength; two distinct front widths identify
scale and offset in the declared linear load model, while
one front does not; and an anchor-chosen calibration
returning the anchor is an identity, not a prediction.
The physical scale remains missing.

Background only: Joseph Bolle, "The Scale Bridge Problem
in the Superfluid Bubble Universe: From Lattice Mass to
Physical Mass", Zenodo DOI 10.5281/zenodo.24612245. That
published PDF is CC BY 4.0 and is cited for background and
declared inputs only; this Lean development is original
and does not formalize the PDF as a whole.

Cold-front impedance boxes are declared inputs, not proved
from the cited papers in Lean: A3667 from Vikhlinin,
Markevitch and Murray 2001, ApJ 551, 160; RXCJ0352.9+1941
from Sonkamble et al. 2024, arXiv:2404.19549. No measured
reflection is claimed.

Entry point: `LeanPool.ScaleBridge`, which publicly
imports the five implementation modules above. The
generated `LeanPool.ScaleBridge.Imports` aggregate
additionally lists Submission; Challenge is excluded.
-/
