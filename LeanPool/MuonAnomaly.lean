/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.MuonAnomaly.Basic
public import LeanPool.MuonAnomaly.Falsification
public import LeanPool.MuonAnomaly.Intervals
public import LeanPool.MuonAnomaly.Modes
public import LeanPool.MuonAnomaly.Overshoot

/-!
# Muon anomaly coupling obstruction

Original Lean formalization written by Joe Bolle and Kai
(AI assistant), directed by Joe Bolle.  The Lean code is
licensed Apache-2.0; see the project card.  Candidate model
only.  Claims only what Lean proves.

Declared model and inputs, kept separate from the analysis
reproduced here.  Joe Bolle, Muon g-2 as a Local Probe of
Universal Oscillation in the Superfluid Bubble Universe,
https://doi.org/10.5281/zenodo.24525372 (CC BY 4.0),
declares the linear density-coupling model
`delta_a = kappa * 6931 * eps` in units of `10^-11`
(Sec. 5.2), with `kappa ~ 1` an underived order-of-magnitude
estimate tagged [OPEN] and the local amplitude `eps` assumed
comparable to the declared cosmological 2-5% box
(Secs. 3.4 and 5.5).  Declared rounded inputs, all
`x10^-11` where applicable: lattice HVP 6931 and dispersive
HVP 6845 (Sec. 2.3), residual 38(63) (Abstract, Sec. 2.4),
and method gap 223, a total-prediction shift, not the
difference of the rounded HVP values (Abstract, Secs. 2.5
and 5.6).  The paper is background and declared-input
source only; it is not formalized as a whole, and its
CC BY 4.0 license is not the license of this code.  The
muon test protocol, https://doi.org/10.5281/zenodo.24614179
(CC BY), is likewise background for the time-binned test.

These proofs are not copied from, and do not import, the
`DensitySectors.lean` Lean attachment associated with the
cited muon paper; that attachment concerns density-dependent
sector masses, and none of its declarations are used here.
The C19 lattice foundation is Greg D. Partin's construction,
credited as background context; no Partin code is in this
package, and sector selection and any `kappa` extracted
from it remain open.

What is proved is the exact structure around the missing
coupling, beyond interval propagation: `kappa = 1`
overshoots the residual at every amplitude in the declared
box; hitting the residual forces `kappa` into
`[760/6931, 1900/6931]` and every value in that interval is
attained, so the forced interval is exact with no slack; no
single `kappa` accounts for both the residual 38 and the
method gap 223 when each amplitude lies in the declared box
(the amplitudes may differ; both hypotheses are explicit in
the theorem), because the forced coupling intervals are
disjoint; falsification thresholds are equivalences with
exact constants; and, conditional on the declared
mass-squared scaling law (Sec. 5.4), an electron fluctuation
at the `10^-11` level would force a muon shift of at least
`42754 x10^-11`.  Kappa is not derived, the local amplitude
is not predicted, and no claim that nature uses this
coupling is proved.
-/
