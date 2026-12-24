/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.MatroidFlatAverages.Main
meta import LeanPoolLinters.Challenge

/-! # MatroidFlatAverages exercises -/

challenge_pair

open CampbellGeelenKroeker2310

public theorem problem_counterexample_for_prime :
    ∀ (p : ℕ) [Fact p.Prime], ∃ (n : ℕ) (M : Matroid (Fin n)),
      IsSimple M ∧ M.eRank = 6 ∧ avgLineLength M ≤ 3 ∧ (p + 2 : ℝ) ≤ avgPlaneSize M :=
  CampbellGeelenKroeker2310.counterexample_for_prime

public theorem problem_not_conjecture_two_six :
    ¬ ConjectureTwoSix :=
  CampbellGeelenKroeker2310.not_conjecture_two_six
