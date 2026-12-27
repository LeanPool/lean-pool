/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Polytopes.EulerRelation
public import LeanPool.Polytopes.MainTheorem
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_MainTheoremOfPolytopes :
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [CompleteSpace E] [FiniteDimensional ℝ E] [Nontrivial E],
      (∀ (S : Set E) (hS : S.Finite),
          ∃ (H_ : Set (Halfspace E)) (hH_ : H_.Finite), Hpolytope hH_ = Vpolytope hS) ∧
        ∀ {H_ : Set (Halfspace E)} (hH_ : H_.Finite),
          IsCompact (Hpolytope hH_) →
            ∃ (S : Set E) (hS : S.Finite), Hpolytope hH_ = Vpolytope hS :=
  _root_.MainTheoremOfPolytopes

public theorem problem_sum_neg_one_pow_mul_faceCount_convexHull :
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {S : Set E},
      S.Finite →
        S.Nonempty →
          ∑ d ∈ Finset.range (Module.finrank ℝ E + 1),
              (-1 : ℤ) ^ d * EulerRelation.faceCount (convexHull ℝ S) d = 1 :=
  _root_.EulerRelation.sum_neg_one_pow_mul_faceCount_convexHull

public theorem problem_ncard_extremePoints_add_faceCount_two :
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = 3 →
        ∀ {S : Set E},
          S.Finite →
            (interior (convexHull ℝ S)).Nonempty →
              ((convexHull ℝ S).extremePoints ℝ).ncard +
                  EulerRelation.faceCount (convexHull ℝ S) 2 =
                EulerRelation.faceCount (convexHull ℝ S) 1 + 2 :=
  _root_.EulerRelation.ncard_extremePoints_add_faceCount_two
