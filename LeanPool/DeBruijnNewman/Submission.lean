/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.DeBruijnNewman.DeBruijn
public import LeanPool.DeBruijnNewman.RiemannMellin
public import LeanPool.DeBruijnNewman.Zeros
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_H_zero_eq_riemannXi :
    ∀ (z : ℂ), DBN.H 0 z = DBN.riemannXi ((1 + Complex.I * z) / 2) / 8 :=
  _root_.DBN.H_zero_eq_riemannXi

public theorem problem_riemannHypothesis_iff_onlyRealZeros_H_zero :
    RiemannHypothesis ↔ DBN.OnlyRealZeros (DBN.H 0) :=
  _root_.DBN.riemannHypothesis_iff_onlyRealZeros_H_zero

public theorem problem_isClosed_onlyRealZeros_H :
    IsClosed (X := ℝ) {t : ℝ | DBN.OnlyRealZeros (DBN.H t)} :=
  _root_.DBN.isClosed_onlyRealZeros_H

public theorem problem_deBruijn_of_isRealRootedLimit :
    ∀ {t : ℝ}, 0 ≤ t → DBN.IsRealRootedLimit (DBN.H 0) → DBN.OnlyRealZeros (DBN.H t) :=
  _root_.DBN.deBruijn_of_isRealRootedLimit
