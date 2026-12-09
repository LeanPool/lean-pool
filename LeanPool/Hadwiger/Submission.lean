/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Hadwiger.Asymptotics
public import LeanPool.Hadwiger.Rigidity
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_fractionalIlluminationNumber_le_and_eq_iff :
    ∀ {d : ℕ},
      0 < d →
        ∀ {K : ConvexBody (EuclideanSpace ℝ (Fin d))},
          (interior (↑K : Set (EuclideanSpace ℝ (Fin d)))).Nonempty →
            Hadwiger.fractionalIlluminationNumber K ≤ 2 ^ d ∧
              (Hadwiger.fractionalIlluminationNumber K = 2 ^ d ↔ Hadwiger.IsParallelotope K) :=
  _root_.Hadwiger.fractionalIlluminationNumber_le_and_eq_iff

public theorem problem_eventually_worstCaseCoveringNumber_le :
    ∀ᶠ (d : ℕ) in Filter.atTop,
      (↑(Hadwiger.worstCaseCoveringNumber d) : ENNReal) ≤
        ENNReal.ofReal
          (2 ^ d *
            ((↑d : ℝ) * Real.log (↑d : ℝ) + (↑d : ℝ) * Real.log (Real.log (↑d : ℝ)) +
              23 * (↑d : ℝ))) :=
  _root_.Hadwiger.eventually_worstCaseCoveringNumber_le

public theorem problem_eventually_worstCaseCoveringNumber_rate :
    ∀ᶠ (d : ℕ) in Filter.atTop,
      2 ^ d ≤ (↑(Hadwiger.worstCaseCoveringNumber d) : ENNReal) ∧
        (↑(Hadwiger.worstCaseCoveringNumber d) : ENNReal) ≤
          ENNReal.ofReal (2 ^ d * HPow.hPow (α := ℝ) (↑d : ℝ) 3) :=
  _root_.Hadwiger.eventually_worstCaseCoveringNumber_rate
