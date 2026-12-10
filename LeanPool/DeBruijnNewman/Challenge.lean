/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.DeBruijnNewman.DeBruijn
public import LeanPool.DeBruijnNewman.MainTheorem
public import LeanPool.DeBruijnNewman.RiemannMellin
public import LeanPool.DeBruijnNewman.Zeros
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_H_zero_eq_riemannXi :
    ∀ (z : ℂ), DBN.H 0 z = DBN.riemannXi ((1 + Complex.I * z) / 2) / 8 :=
  sorry

public theorem problem_riemannHypothesis_iff_onlyRealZeros_H_zero :
    RiemannHypothesis ↔ DBN.OnlyRealZeros (DBN.H 0) :=
  sorry

public theorem problem_isClosed_onlyRealZeros_H :
    IsClosed (X := ℝ) {t : ℝ | DBN.OnlyRealZeros (DBN.H t)} :=
  sorry

public theorem problem_deBruijn_of_isRealRootedLimit :
    ∀ {t : ℝ}, 0 ≤ t → DBN.IsRealRootedLimit (DBN.H 0) → DBN.OnlyRealZeros (DBN.H t) :=
  sorry

public theorem problem_riemannHypothesis_iff :
    RiemannHypothesis ↔ ∀ t : ℝ, 0 < t → DBN.OnlyRealZeros (DBN.H t) :=
  sorry

public theorem problem_newman_conjecture_infinite :
    ∀ {t : ℝ}, t < 0 → {z : ℂ | DBN.H t z = 0 ∧ z.im ≠ 0}.Infinite :=
  sorry

public theorem problem_onlyRealZeros_H_iff :
    RiemannHypothesis → ∀ (t : ℝ), DBN.OnlyRealZeros (DBN.H t) ↔ 0 ≤ t :=
  sorry

public theorem problem_deBruijnNewmanConstant_eq_zero :
    RiemannHypothesis → DBN.deBruijnNewmanConstant = 0 :=
  sorry
