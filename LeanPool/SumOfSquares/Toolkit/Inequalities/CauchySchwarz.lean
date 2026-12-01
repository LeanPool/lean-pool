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

/-!
# The Cauchy–Schwarz inequality

`⟨u, v⟩² ≤ ‖u‖² ‖v‖²` for two vectors of indeterminates, `uᵢ = X (inl i)` and `vᵢ = X (inr i)`,
`i ∈ s`, from no hypotheses, in degree `4` and size `2 r²`, `r = |s|`
(`SoS.Derives.cauchy_schwarz`). The sum of squares is Lagrange's identity
`(∑ᵢ uᵢ²)(∑ᵢ vᵢ²) - (∑ᵢ uᵢ vᵢ)² = ½ ∑ᵢ ∑ⱼ (uᵢ vⱼ - uⱼ vᵢ)²` (`SoS.isSumSq_lagrange`).

Other forms are substitutions (`SoS.Derives.subst`): polynomials for `u` and `v`; the weighted
inner product `∑ᵢ wᵢ uᵢ vᵢ`, `wᵢ ≥ 0`, by `uᵢ ↦ √wᵢ uᵢ`, `vᵢ ↦ √wᵢ vᵢ`; and the inner product
`uᵀ M v` of a positive semidefinite matrix `M = Bᵀ B`, by `u ↦ B u`, `v ↦ B v`.

## References

* [A.-L. Cauchy, *Cours d'analyse de l'École royale polytechnique. Ire partie: Analyse
  algébrique*][Cau21]
* [S. Kichenassamy, *Apodictic discourse and the Cauchy–Bunyakovsky–Schwarz inequality*][Kic20]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace Derives

variable {ι : Type*}

/-- **The Cauchy–Schwarz inequality** `(∑ᵢ uᵢ vᵢ)² ≤ (∑ᵢ uᵢ²)(∑ᵢ vᵢ²)` for indeterminates
`uᵢ = X (inl i)`, `vᵢ = X (inr i)`, `i ∈ s`: from no hypotheses, in degree `4` and size `2 r²`,
`r = |s|`.

Known; SoS proof, by Lagrange's identity, in [Cau21, Note II, Théorème XVI]; the case `n = 3` is
Lagrange's (1773), see [Kic20, §2]. -/
theorem cauchy_schwarz (s : Finset ι) :
    Derives (∅ : System (ι ⊕ ι)) 4 0 (2 * (s.card : ℝ) ^ 2)
      ((∑ i ∈ s, X (Sum.inl i) ^ 2) * (∑ i ∈ s, X (Sum.inr i) ^ 2) -
        (∑ i ∈ s, X (Sum.inl i) * X (Sum.inr i)) ^ 2) := by
  have hsq : IsSumSq ((∑ i ∈ s, X (Sum.inl i) ^ 2) * (∑ i ∈ s, X (Sum.inr i) ^ 2) -
      (∑ i ∈ s, X (Sum.inl i) * X (Sum.inr i)) ^ 2 : MvPolynomial (ι ⊕ ι) ℝ) :=
    isSumSq_lagrange s _ _
  refine of_isSumSq ∅ hsq ?_ ?_
  · -- Every sum has degree at most `2`.
    have hd : ∀ f : ι → MvPolynomial (ι ⊕ ι) ℝ, (∀ i, (f i).totalDegree ≤ 2) →
        (∑ i ∈ s, f i).totalDegree ≤ 2 := fun f hf ↦ totalDegree_finsetSum_le fun i _ ↦ hf i
    refine (totalDegree_sub_le_of_le
      (totalDegree_mul_le_of_le (hd _ fun i ↦ (totalDegree_X_pow _ 2).le)
        (hd _ fun i ↦ (totalDegree_X_pow _ 2).le))
      (totalDegree_pow_le_of_le 2 (hd _ fun i ↦
        totalDegree_mul_le_of_le (totalDegree_X _).le (totalDegree_X _).le))).trans ?_
    norm_num
  · -- Every sum has `‖·‖₁ ≤ r`.
    have hr : ∀ f : ι → MvPolynomial (ι ⊕ ι) ℝ, (∀ i, coeffNorm1 (f i) ≤ 1) →
        coeffNorm1 (∑ i ∈ s, f i) ≤ s.card := fun f hf ↦
      (coeffNorm1_sum_le_card_mul s f fun i _ ↦ hf i).trans_eq (mul_one _)
    have hu := hr _ fun i ↦ (coeffNorm1_X_pow (Sum.inl i) 2).le
    have hv := hr _ fun i ↦ (coeffNorm1_X_pow (Sum.inr i) 2).le
    have huv := hr (fun i ↦ X (Sum.inl i) * X (Sum.inr i)) fun i ↦ by simp
    exact (coeffNorm1_sub_le_of_le (coeffNorm1_mul_le_of_le hu hv)
      (coeffNorm1_pow_le_of_le huv 2)).trans_eq (by ring)

end Derives

end SoS
