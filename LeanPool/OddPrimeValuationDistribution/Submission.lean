/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.OddPrimeValuationDistribution.GeneratingFunction
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_oddPrimeValuationGeneratingSeries_identity :
    ∀ (half : ℕ),
      0 < half →
        ∀ [Fact (Nat.Prime (OddPrimeValuationDistribution.oddBase half))],
          OddPrimeValuationDistribution.oddPrimeValuationGeneratingSeries half +
                HMul.hMul (α := PowerSeries (Polynomial ℕ))
                  ((PowerSeries.C : Polynomial ℕ → PowerSeries (Polynomial ℕ))
                      (HMul.hMul (α := Polynomial ℕ)
                        (↑(OddPrimeValuationDistribution.oddBase half) : Polynomial ℕ)
                        Polynomial.X) :
                    PowerSeries (Polynomial ℕ))
                  (HPow.hPow (α := PowerSeries (Polynomial ℕ)) PowerSeries.X 2 *
                    OddPrimeValuationDistribution.oddPrimeValuationGeneratingSeries half) +
              HMul.hMul (α := PowerSeries (Polynomial ℕ)) (β := PowerSeries (Polynomial ℕ))
                ((PowerSeries.C : Polynomial ℕ → PowerSeries (Polynomial ℕ)) Polynomial.X :
                  PowerSeries (Polynomial ℕ))
                PowerSeries.X =
            1 +
              HMul.hMul (α := PowerSeries (Polynomial ℕ))
                ((PowerSeries.C : Polynomial ℕ → PowerSeries (Polynomial ℕ))
                    ((↑(half + 1) : Polynomial ℕ) * (1 + Polynomial.X)) :
                  PowerSeries (Polynomial ℕ))
                (PowerSeries.X *
                  OddPrimeValuationDistribution.oddPrimeValuationGeneratingSeries half) :=
  _root_.OddPrimeValuationDistribution.oddPrimeValuationGeneratingSeries_identity
