/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ExactVolumeBinPacking.ExactPacking
public import LeanPool.ExactVolumeBinPacking.NormalizedPacking
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_refute_conjecture_9_1 :
    ¬ExactPacking.YuanTengSun91 :=
  _root_.ExactPacking.refute_conjecture_9_1

public theorem problem_unbounded_deficit :
    ∀ (d : ℕ),
      ∃ (X : ExactPacking.Assignment),
        ∑ x : X.V, X.a x = 0 ∧
          X.Fractional ∧ ∀ (P : Finset (Finset X.V)), X.Matching P → P.card + d < X.m :=
  _root_.ExactPacking.unbounded_deficit

public theorem problem_unbounded_normalized_gap :
    ∀ (c : ℕ),
      ∃ (Y : ExactPacking.Assignment) (w : Finset Y.V → ℝ),
        (∀ (x : Y.V), 1 / 4 < Y.a x ∧ Y.a x < 1 / 2) ∧
          Eq (α := ℝ) (∑ x : Y.V, Y.a x) (↑Y.m : ℝ) ∧
            NormalizedPacking.FullTripleCover Y.a w ∧
              Eq (α := ℝ) (∑ T : Finset Y.V, w T) (↑Y.m : ℝ) ∧
                (∀ (v : Finset Y.V → ℝ),
                    (∀ (T : Finset Y.V), 0 ≤ v T) →
                      (∀ (T : Finset Y.V), 0 < v T → ∑ x ∈ T, Y.a x ≤ 1) →
                        (∀ (x : Y.V), 1 ≤ ∑ T : Finset Y.V with x ∈ T, v T) →
                          LE.le (α := ℝ) (↑Y.m : ℝ) (∑ T : Finset Y.V, v T)) ∧
                  ¬∃ (f : Y.V → Fin (Y.m + c)), NormalizedPacking.Fits Y.a (Y.m + c) f :=
  _root_.NormalizedPacking.unbounded_normalized_gap
