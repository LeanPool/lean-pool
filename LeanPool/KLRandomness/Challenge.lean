/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.KLRandomness.BaseInvariance
public import LeanPool.KLRandomness.Separation
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_martinLofRandom_ssubset_kolmogorovLovelandRandom :
    {X : Klr.Cantor | Klr.MartinLofRandom X} ⊂
      {X : Klr.Cantor | Klr.KolmogorovLovelandRandom X} :=
  sorry

public theorem problem_exists_not_martinLofRandom_no_partial_rational_success :
    ∃ (X : Klr.Cantor),
      ¬Klr.MartinLofRandom X ∧
        ∀ (c : Nat.Partrec.Code) (r : Klr.PartialBetting.SourceRun c X), ¬r.Succeeds :=
  sorry

public theorem problem_binary_random_ssubset_baseFour_random :
    {X : Klr.Cantor | Klr.KolmogorovLovelandRandom X} ⊂
      {X : Klr.Cantor | Klr.BaseFour.KolmogorovLovelandRandom (Klr.BaseFour.pairDigits X)} :=
  sorry
