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

Exact rational analysis of oblique modes on a prepared C19 density step.
The polarized dispersion law and the squared impedance normalized by a
common positive factor are inputs. The transverse affine stencil formula
gives the forced normal cosine and the closed propagation band.

For transverse cosines zero and densities `1` and `10 / 9`, both forced
cosines lie in their closed bands on `[50 / 9, 6]`, and the denser side has
smaller squared impedance. Its square is zero at `50 / 9`. On `(50 / 9, 6]`
negative reflection follows from `BounceInterface` matching whenever
positive rational impedances realize the squares. At energy `6`, impedances
`1` and `8 / 9` realize the squares and give reflection `-1 / 17`. The first
axial square is zero at the same energy.

The Cartesian and axial rational formulas restate Greg D. Partin's pooled
transport results. The zero-mode characterization is the rational-cosine
specialization of `LeanDirac.c19_zero_forces_axis_cosines`. The analysis uses
the prepared compensation and matching from Joseph Bolle and Kai's
`BounceInterface`. Preparation existence and stability in full C19,
interface-bond dynamics, and measured reflection remain open.

Kai wrote most of the Lean proofs. Joseph Bolle directed the research,
designed and selected the model, reviewed the proofs, and is the responsible
author and submitter.
-/
