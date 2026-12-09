/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ForbiddenDifferences.CliqueCascade
public import LeanPool.ForbiddenDifferences.LocalIntersectivity
public import LeanPool.ForbiddenDifferences.PrimeFormula
public import LeanPool.ForbiddenDifferences.RuzsaMeasure
public import LeanPool.ForbiddenDifferences.SquareShiftOne
public import LeanPool.ForbiddenDifferences.SquareShiftTwo
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_tendsto_forbidDiffMax_div :
    ∀ (X : Set ℤ),
      Filter.Tendsto
        (fun (N : ℕ) ↦
          HDiv.hDiv (α := ℝ) (↑(ForbiddenDifferences.forbidDiffMax X N) : ℝ) (↑N : ℝ))
        Filter.atTop (nhds (ForbiddenDifferences.intersectivityMeasure X)) :=
  _root_.ForbiddenDifferences.tendsto_forbidDiffMax_div

public theorem problem_exists_natDiffFree_upperNaturalDensity_eq :
    ∀ (X : Set ℤ),
      ∃ (A : Set ℕ),
        ForbiddenDifferences.IsNatDiffFree X A ∧
          Dynamics.upperNaturalDensity A = ForbiddenDifferences.intersectivityMeasure X :=
  _root_.ForbiddenDifferences.exists_natDiffFree_upperNaturalDensity_eq

public theorem problem_exists_locallyIntersective_not_intersective :
    ∃ (X : Set ℤ),
      ForbiddenDifferences.IsLocallyIntersective X ∧ ¬ForbiddenDifferences.IsIntersective X :=
  _root_.ForbiddenDifferences.exists_locallyIntersective_not_intersective

public theorem problem_forbidDiffMax_primeSet :
    ∀ (N : ℕ),
      ForbiddenDifferences.forbidDiffMax ForbiddenDifferences.primeSet N =
        ⌈(↑N : ℝ) / 4⌉₊ + if N ∈ ForbiddenDifferences.primeExceptSet then 1 else 0 :=
  _root_.ForbiddenDifferences.forbidDiffMax_primeSet

public theorem problem_forbidDiffMax_posSquareSet_add_one :
    ∀ (N : ℕ),
      ForbiddenDifferences.forbidDiffMax
          (ForbiddenDifferences.shiftSet ForbiddenDifferences.posSquareSet 1) N =
        (⌈(↑N : ℝ) / 3⌉₊ + if N ∈ ForbiddenDifferences.sqPlusOneExceptSet then 1 else 0) +
          if N ∈ ForbiddenDifferences.sqPlusOneDoubleSet then 1 else 0 :=
  _root_.ForbiddenDifferences.forbidDiffMax_posSquareSet_add_one

public theorem problem_intersectivityMeasure_posSquareSet_add_two_le :
    ForbiddenDifferences.intersectivityMeasure
        (ForbiddenDifferences.shiftSet ForbiddenDifferences.posSquareSet 2) ≤
      38 / 149 :=
  _root_.ForbiddenDifferences.intersectivityMeasure_posSquareSet_add_two_le

public theorem problem_forbidDiffMax_primeSubOne_eq_table2PrimeSubOneValue :
    ∀ {N : ℕ},
      1 ≤ N →
        N ≤ 500 →
          ForbiddenDifferences.forbidDiffMax
              (ForbiddenDifferences.shiftSet ForbiddenDifferences.primeSet (-1)) N =
            ForbiddenDifferences.table2PrimeSubOneValue N :=
  _root_.ForbiddenDifferences.forbidDiffMax_primeSubOne_eq_table2PrimeSubOneValue
