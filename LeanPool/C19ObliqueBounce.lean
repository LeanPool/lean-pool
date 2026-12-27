/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.C19ObliqueBounce.Basic
public import LeanPool.C19ObliqueBounce.Dispersion
public import LeanPool.C19ObliqueBounce.Falsification
public import LeanPool.C19ObliqueBounce.Impedance
public import LeanPool.C19ObliqueBounce.Prepared

/-!
# C19 oblique bounce: reflection sign flips against density step

Source: url:https://github.com/malahydeal/lean-pool/tree/b66974ffc89c9ab8084b46de212cb8b273e0bfe0
Authors: Joseph Bolle, Kai
Status: verified
Main declarations: `LeanPool.C19ObliqueBounce.edge_plane_pair`,
  `LeanPool.C19ObliqueBounce.symbol_bounds`, `LeanPool.C19ObliqueBounce.symbol_eq_zero_iff`,
  `LeanPool.C19ObliqueBounce.symbol_profile_exact`, `LeanPool.C19ObliqueBounce.band_iff`,
  `LeanPool.C19ObliqueBounce.no_propagating_outside_band`,
  `LeanPool.C19ObliqueBounce.dispersion_profile_exact`, `LeanPool.C19ObliqueBounce.zSq_order_iff`,
  `LeanPool.C19ObliqueBounce.zSq_axial_order`, `LeanPool.C19ObliqueBounce.sign_flip_witness`,
  `LeanPool.C19ObliqueBounce.zSq_nonneg_iff_band`,
  `LeanPool.C19ObliqueBounce.impedance_profile_exact`,
  `LeanPool.C19ObliqueBounce.prepared_reflect_sign`,
  `LeanPool.C19ObliqueBounce.witness_prepared_flip`,
  `LeanPool.C19ObliqueBounce.prepared_profile_exact`,
  `LeanPool.C19ObliqueBounce.axial_only_sign_prediction_false`,
  `LeanPool.C19ObliqueBounce.oblique_bands_can_be_disjoint`,
  `LeanPool.C19ObliqueBounce.sign_flip_regime_interval`,
  `LeanPool.C19ObliqueBounce.falsification_profile_exact`,
  `LeanPool.C19ObliqueBounce.capstone_c19_oblique_bounce`
Tags: c19, bounce-interface, lattice-symbol, oblique-incidence, reflection-sign
MSC: 82B20, 35P25
-/

/-!
# C19ObliqueBounce

Exact oblique-mode bounce on a prepared C19 density step.
Extension of the merged `BounceInterface`: full 19-point
stencil symbol derived from neighbor pair sums, affine
transverse reduction, closed cosine band for positive density
and transverse factor, exact squared impedance, and the reflection-sign criterion

`zSq2 - zSq1 = (rho2 - rho1) * signBracket / B^2`.

The uniform-vacuum Cartesian-cosine symbol is linked exactly:
`uniformSymbol cx cy cz = 2 * symbol cx cy cz`, where
`uniformSymbol` is the eight-times six-term Cartesian form of
Greg D. Partin's `LeanDirac.c19TransportSymbol` at
`cx = cos kx`, `cy = cos ky`, `cz = cos kz`. The package symbol
`Lambda` is therefore half the uniform transport symbol.

Axially the sign bracket is `6 * E`. When both axial impedances
are positive, reflection sign follows density order.
Obliquely the bracket can go negative: at transverse mode
`cy = cz = 0`, scaled energy `6`, densities `1` and `10 / 9`
on a prepared step, squared impedances are `1` and `64 / 81`,
realized by positive rational impedances `1` and `8 / 9`, and
reflection is exactly `-1 / 17`. The denser side has smaller
impedance and reflection sign flips against the density step.
That is the distinguishing prediction. Evanescent and
degenerate `B = 0` regimes are proved obstructions, not sign
claims.

C19 action input is Greg D. Partin's published model, credited
distinctly; he is not a coauthor and no C19Core theorem is
imported as a theorem dependency. Prepared compensation and matching are Joe Bolle's
`BounceInterface` constructions. Candidate only: preparation
existence and stability in full C19, interface-bond dynamics,
and measured bounce remain open.

Provenance: AI. Kai wrote most of the Lean proofs; Joe Bolle
provided research direction, design, selection, and review and
is responsible author and submitter.
-/
