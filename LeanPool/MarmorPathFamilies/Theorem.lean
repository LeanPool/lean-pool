/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.MarmorPathFamilies.Hypermetric
public import LeanPool.MarmorPathFamilies.PositiveDefinite

/-!
# Solution: Extremal Uniform `(ℓ₁, ℓ₂)`-Intersecting Families Have `ℓ₁ = ℓ₂` Unless `n = 5`

This file resolves **Question 5.1** of Avichai Marmor, *"Tight lower bound for pattern
avoidance and symmetric functions"*, *Israel Journal of Mathematics* **270** (2025),
337–356 (`arXiv:2210.11858`, Section 5.1):

> **Theorem 1.** Let `n ≥ 3` with `n ≠ 5`. Every extremal `k`-uniform
> `(ℓ₁, ℓ₂)`-intersecting family of `n` distinct subsets of `[n]` satisfies `ℓ₁ = ℓ₂`.

## Proof Architecture

The formalization is organized into three modules mirroring the paper:

1. `Moments`: defines the point-incidence sum `f_w`, coordinate sum `S(w)`, and path
   quadratic form `q(w)`; establishes the elementary parameter bounds `a = k - ℓ₂ ≥ 1`,
   `2a ≤ n`, `d = ℓ₁ - ℓ₂ ≠ 0` (`param_bounds`), the fundamental moment identities
   `∑ f_w = k S(w)` and `∑ f_w^2 = q(w) + ℓ₂ S(w)^2` (`sum_incidenceSum`,
   `sum_incidenceSum_sq`), and the discrete hypermetric bound (`hypermetric_bound`,
   Lemma 2).
2. `Hypermetric`: rules out the indefinite regime `2|d| > a` (`no_exceptional_large_ratio`)
   via three integer test vectors in Lemma 2, forcing `a = -d = 1`, `n ≥ 5`, and
   contradiction once `n ≥ 6`.
3. `PositiveDefinite`: rules out the positive-definite regime `2|d| ≤ a`
   (`no_exceptional_small_ratio`) via the sum-of-squares decomposition of `q`,
   finite-dimensional bijectivity of `w ↦ f_w` over `ℚ`, and Cauchy–Schwarz bounds
   trapping the integer `N = k^2 - n ℓ₂` strictly between consecutive integers.
-/

@[expose] public section

namespace MarmorQ51

/-- Answer to Marmor (`arXiv:2210.11858`, Section 5.1, Question 5.1):
no exceptional extremal `k`-uniform `(ℓ₁, ℓ₂)`-intersecting family with `ℓ₁ ≠ ℓ₂`
exists for `n ≥ 3`, `n ≠ 5`. -/
def answer : Bool := false

/-- **Theorem 1:** No extremal `k`-uniform `(ℓ₁, ℓ₂)`-intersecting family on `n ≥ 3`
points with `n ≠ 5` has `ℓ₁ ≠ ℓ₂`. -/
theorem no_exceptional_family : ¬ ExceptionalFamilyExists := by
  rintro ⟨n, k, l₁, l₂, A, hn, hn5, hl, hA⟩
  obtain ⟨ha, h2a, _, hd⟩ := param_bounds hn hl hA
  by_cases hregime : 2 * |(l₁ : ℤ) - (l₂ : ℤ)| ≤ (k : ℤ) - (l₂ : ℤ)
  · exact no_exceptional_small_ratio hn hA h2a hd hregime
  · exact no_exceptional_large_ratio hn hn5 hA ha (not_le.mp hregime)

/-- Main target resolving Marmor (`arXiv:2210.11858`, Section 5.1, Question 5.1):
`answer = false` and `¬ ExceptionalFamilyExists`. -/
theorem main_target :
    if answer then ExceptionalFamilyExists else ¬ ExceptionalFamilyExists := by
  simpa [answer] using no_exceptional_family

end MarmorQ51
