/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ArtinQuintic.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_artin_odd_degree_5_Q2_counterexample :
    ∃ (F : MvPolynomial (Fin 27) ℤ),
      F.IsHomogeneous 5 ∧
        ∀ (x : Fin 27 → ℚ_[2]),
          x ≠ 0 → (MvPolynomial.aeval x : MvPolynomial (Fin 27) ℤ → ℚ_[2]) F ≠ 0 :=
  _root_.Green98.artin_odd_degree_5_Q2_counterexample

public theorem problem_not_hasNontrivialZero_5_27 :
    ¬Green98.HasNontrivialZero 5 27 :=
  _root_.Green98.not_hasNontrivialZero_5_27

public theorem problem_disproof_green_98 :
    ¬∀ (d : ℕ), Odd d → 3 ≤ d → Green98.nu d = d ^ 2 :=
  _root_.Green98.disproof_green_98

public theorem problem_nu_five_ge_27 :
    (∃ (ν : ℕ), ∀ (n : ℕ), ν < n → Green98.HasNontrivialZero 5 n) → 27 ≤ Green98.nu 5 :=
  _root_.Green98.nu_five_ge_27
