/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.FourierDecayInterval
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_norm_integral_mul_cexp_le_of_contDiffOn :
    ∀ {a b : ℝ} {p : ℕ} {h : ℝ → ℝ} {K : NNReal}, a < b →
      ContDiffOn ℝ p h (Set.Icc a b) →
      LipschitzOnWith K (iteratedDerivWithin p h (Set.Icc a b)) (Set.Icc a b) →
      (∀ k < p, iteratedDerivWithin k h (Set.Icc a b) a = 0) →
      (∀ k < p, iteratedDerivWithin k h (Set.Icc a b) b = 0) →
      ∀ {ω : ℝ}, ω ≠ 0 →
        ‖∫ y in a..b, (h y : ℂ) * Complex.exp (ω * y * Complex.I)‖ ≤
          2 * (|iteratedDerivWithin p h (Set.Icc a b) a| +
            |iteratedDerivWithin p h (Set.Icc a b) b| + K * (b - a)) / |ω| ^ (p + 1) :=
  _root_.LeanPool.FourierDecayInterval.norm_integral_mul_cexp_le_of_contDiffOn

public theorem problem_norm_integral_mul_cexp_le_of_lipschitzOn :
    ∀ {a b : ℝ} {h : ℝ → ℝ} {K : NNReal}, a ≤ b →
      LipschitzOnWith K h (Set.Icc a b) → ∀ {ω : ℝ}, ω ≠ 0 →
        ‖∫ y in a..b, (h y : ℂ) * Complex.exp (ω * y * Complex.I)‖ ≤
          2 * (|h a| + |h b| + K * (b - a)) / |ω| :=
  _root_.LeanPool.FourierDecayInterval.norm_integral_mul_cexp_le_of_lipschitzOn

public theorem problem_integral_mul_cexp_eq_of_hasDerivWithinAt :
    ∀ {a b : ℝ} {h h' : ℝ → ℝ}, a ≤ b →
      (∀ x ∈ Set.Icc a b, HasDerivWithinAt h (h' x) (Set.Icc a b) x) →
      ContinuousOn h' (Set.Icc a b) → h a = 0 → h b = 0 → ∀ {ω : ℝ}, ω ≠ 0 →
        ∫ y in a..b, (h y : ℂ) * Complex.exp (ω * y * Complex.I) =
          -((ω : ℂ) * Complex.I)⁻¹ * ∫ y in a..b, (h' y : ℂ) * Complex.exp (ω * y * Complex.I) :=
  _root_.LeanPool.FourierDecayInterval.integral_mul_cexp_eq_of_hasDerivWithinAt
