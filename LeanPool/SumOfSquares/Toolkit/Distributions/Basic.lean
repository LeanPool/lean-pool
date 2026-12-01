/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Basic
public import LeanPool.SumOfSquares.Moments

/-!
# Expectations from moments

A random vector `X = (Xᵢ)_{i ∈ ι}` enters the facts about distributions only through its moments
`E[X^β] = M β`, for multi-indices `β`, through the expectation from moments (`SoS.momentExpect`,
`SumOfSquares/Moments.lean`), which replaces each monomial `x^β` by `M β`. The coefficients may lie
in any `ℝ`-algebra, such as the polynomials in other indeterminates, so `E[⟨a, X⟩^{2t}]` is a
polynomial in the indeterminates `a`, for the pairing `⟨a, x⟩ = ∑ᵢ aᵢ xᵢ` (`SoS.pairing`). The
Gaussian expectation (`SoS.Gaussian.expect`) and the expectation over independent coordinates
(`SoS.indepExpect`) are the cases of Gaussian and of product moments.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

section Pairing

variable {ι : Type*} [Fintype ι]

/-- The pairing `⟨a, x⟩ = ∑ᵢ aᵢ xᵢ`: a linear form in the variables `x`, with the indeterminates
`a` as coefficients. -/
noncomputable def pairing : MvPolynomial ι (MvPolynomial ι ℝ) := ∑ i, C (X i) * X i

/-- `∂ᵢ ⟨a, x⟩ = aᵢ`. -/
theorem pderiv_pairing (i : ι) :
    pderiv i (pairing : MvPolynomial ι (MvPolynomial ι ℝ)) = C (X i) := by
  classical
  simp [pairing, pderiv_X, Pi.single_apply]

/-- `⟨a, x⟩` has degree at most `1` in `x`. -/
theorem totalDegree_pairing_le : (pairing : MvPolynomial ι (MvPolynomial ι ℝ)).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun _ _ ↦ (totalDegree_C_mul_le _ _).trans (totalDegree_X _).le

/-- `⟨a, x⟩^s` has degree at most `s` in `x`. -/
theorem totalDegree_pairing_pow_le (s : ℕ) :
    (pairing ^ s : MvPolynomial ι (MvPolynomial ι ℝ)).totalDegree ≤ s := by
  simpa using totalDegree_pow_le_of_le s totalDegree_pairing_le

/-- `q(⟨a, x⟩)` has degree at most `deg q` in `x`. -/
theorem totalDegree_aeval_pairing_le (q : MvPolynomial (Fin 1) ℝ) :
    (aeval (fun _ : Fin 1 ↦ (pairing : MvPolynomial ι (MvPolynomial ι ℝ))) q).totalDegree ≤
      q.totalDegree := by
  conv_lhs => rw [q.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun s hs ↦ ?_
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ j ∈ s.support, (pairing ^ s j : MvPolynomial ι (MvPolynomial ι ℝ)).totalDegree ≤
        ∑ j ∈ s.support, s j := Finset.sum_le_sum fun j _ ↦ totalDegree_pairing_pow_le _
    _ ≤ q.totalDegree := le_totalDegree hs

end Pairing

end SoS
