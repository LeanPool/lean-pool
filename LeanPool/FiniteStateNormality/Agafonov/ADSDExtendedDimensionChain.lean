/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.ADSDExtendedSupportedBaseline
public import LeanPool.FiniteStateNormality.Agafonov.ADSDExtendedNullLetter

/-!
# The extended-real dimension chain for non-point-mass laws

A non-point-mass probability law has at least two distinct letters of
positive probability. For an arbitrary stream, either every stream letter
has positive probability, so the supported-stream baseline applies, or
some stream position contains a null letter, so the null-letter baseline
applies. These alternatives give the upper bound for the extended-real
strong finite-state dimension; the lower bounds follow from the general
exponent-set comparison.

Reference: Huang, Lutz, Mayordomo and Stull, *Asymptotic Divergences and
Strong Dichotomy*, IEEE Transactions on Information Theory (2021),
Section IV, p. 7, lines 1088–1092; extended-real boundary convention
and P06 erratum.
-/

@[expose] public section



namespace Agafonov

open scoped BigOperators

/-- A probability law that is not a point mass has at least two distinct
positive coordinates. If it had only one positive coordinate, the sum
of all coordinates would equal that coordinate, forcing it to be one. -/
private theorem adsd_two_supported_of_not_point_mass
    {b : ℕ} (α : LetterDistribution b)
    (hα : ¬ ∃ c : Fin b, α.prob c = 1) :
    ADSDTwoSupportedLetters α := by
  classical
  obtain ⟨a, ha⟩ := α.exists_pos
  by_contra htwo
  have hzero (c : Fin b) (hca : c ≠ a) : α.prob c = 0 := by
    apply le_antisymm
    · apply le_of_not_gt
      intro hc
      exact htwo ⟨a, c, Ne.symm hca, ha, hc⟩
    · exact α.nonneg c
  have hsum : (∑ c : Fin b, α.prob c) = α.prob a := by
    refine Finset.sum_eq_single a ?_ ?_
    · intro c _ hca
      exact hzero c hca
    · simp
  have ha_one : α.prob a = 1 := by
    calc
      α.prob a = ∑ c : Fin b, α.prob c := hsum.symm
      _ = 1 := α.sum_eq_one
  exact hα ⟨a, ha_one⟩

/-- For a non-point-mass law and any stream, either the law has two
distinct positive-probability letters and the stream uses only
positive-probability letters, or the stream contains a letter of
probability zero. This is the exact supported/null-occurrence
dichotomy used in the Section IV dimension argument. -/
theorem ADSDTwoSupportedLetters_or_null_occurrence
    {b : ℕ} (α : LetterDistribution b) (x : ℕ → Fin b)
    (hα : ¬ ∃ c : Fin b, α.prob c = 1) :
    (ADSDTwoSupportedLetters α ∧ ADSDSupported α x) ∨
      ∃ a k, α.prob a = 0 ∧ x k = a := by
  classical
  by_cases hx : ADSDSupported α x
  · exact Or.inl ⟨adsd_two_supported_of_not_point_mass α hα, hx⟩
  · have hbad : ∃ k : ℕ, ¬ 0 < α.prob (x k) := by
      simpa [ADSDSupported] using hx
    obtain ⟨k, hk⟩ := hbad
    have hzero : α.prob (x k) = 0 :=
      le_antisymm (le_of_not_gt hk) (α.nonneg (x k))
    exact Or.inr ⟨x k, k, hzero, rfl⟩

/-- For every probability law that is not a point mass and every stream,
the extended-real finite-state dimensions satisfy
\(0 \leq \dim_{FS}^{\alpha}(x)
\leq \Dim_{FS}^{\alpha}(x) \leq 1\).
The last inequality follows from the supported-stream baseline when
the stream avoids null letters, and from the null-letter baseline
otherwise. This is the all-stream form of the Section IV dimension
chain, with the P06 extended-real convention at zero-mass prefixes.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, IV-baseline (corrected). -/
theorem extendedFiniteStateDimension_chain
    {b : ℕ} (α : LetterDistribution b) (x : ℕ → Fin b)
    (hα : ¬ ∃ c : Fin b, α.prob c = 1) :
    0 ≤ extendedFiniteStateDimension α x ∧
      extendedFiniteStateDimension α x ≤
        extendedFiniteStateStrongDimension α x ∧
      extendedFiniteStateStrongDimension α x ≤ 1 := by
  have hnonneg := extendedFiniteStateDimension_nonneg α x
  have hcompare := extendedFiniteStateDimension_le_strong α x
  have hupper :
      extendedFiniteStateStrongDimension α x ≤ 1 := by
    rcases ADSDTwoSupportedLetters_or_null_occurrence α x hα with
      hsupported | ⟨a, k, ha, hk⟩
    · exact extendedFiniteStateStrongDimension_le_one_of_supported
        α x hsupported.1 hsupported.2
    · exact extendedFiniteStateStrongDimension_le_one_of_null_occurrence
        α x a ha k hk
  exact ⟨hnonneg, hcompare, hupper⟩

end Agafonov
