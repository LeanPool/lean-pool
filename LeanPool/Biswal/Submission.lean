/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Biswal.Theorem23
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_thm_manifest_coeff_nonneg :
    ∀ (m μ : ℕ) {s : ℕ} (ξ : s.Partition),
      2 ≤ m →
        (∀ i ∈ ξ.parts, i ≤ m) →
          Biswal.Theorem23.countMaxParts m ξ ≤ μ / m + 1 →
            ∀ (k : ℕ),
              k = Biswal.Theorem23.reducedK m μ ξ →
                ∀ (pairs : Fin k → ℕ × ℕ),
                  (∀ (ν : Fin k),
                      (pairs ν).1 ≤ m - 1 ∧
                        (pairs ν).2 ≤ m - 1 ∧ (pairs ν).1 + (pairs ν).2 ≤ m - 1) →
                    Eq (α := Polynomial ℚ) (Biswal.Theorem23.alphaProd ℚ m μ ξ)
                        (∏ ν : Fin k,
                          HMul.hMul (α := Polynomial ℚ)
                            (Biswal.Theorem23.polyP ℚ (pairs ν).1)
                            (Biswal.Theorem23.polyP ℚ (pairs ν).2)) →
                      ∀ (r : ℕ), 0 ≤ Biswal.Theorem23.genFunCoeff ℚ m μ r ξ :=
  _root_.Biswal.Theorem23.thm_manifest_coeff_nonneg
