/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.Statements
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.EmpiricalLaw

/-!
# The trivial implications 3 ⇒ 2 ⇒ 1 of Kamae (1973), Theorem 4

In T. Kamae, *Subsequences of normal sequences*, Israel J. Math. 16 (1973), Theorem 4, p. 147,
Condition 3 (selection maps the `P`-normal sequences onto the `P`-normal sequences) implies
Condition 2 (selection preserves `P`-normality), which implies Condition 1 (every `P`-normal
sequence is a `τ`-collective). Both steps are immediate from the definitions.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology

/-- `3 ⇒ 2`: if the selected images of the `P`-normal sequences are exactly the `P`-normal
sequences, then in particular every selected image of a `P`-normal sequence is `P`-normal. -/
theorem conditionTwo_of_conditionThree {b : ℕ} {P : LetterDistribution b} {τ : ℕ → ℕ}
    (h : ConditionThree P τ) : ConditionTwo P τ := by
  intro x hx
  have hmem : (fun n => x (τ n)) ∈
      {y : ℕ → Fin b | ∃ x : ℕ → Fin b, IsWeightedNormal P x ∧ y = fun n => x (τ n)} :=
    ⟨x, hx, rfl⟩
  rw [h] at hmem
  exact hmem

/-- A `P`-normal sequence has single-letter frequencies `P a`; this is the case of
one-letter words in the definition of normality. -/
theorem letter_frequency_of_isWeightedNormal {b : ℕ} {P : LetterDistribution b}
    {y : ℕ → Fin b} (hy : IsWeightedNormal P y) (a : Fin b) :
    Tendsto (fun N : ℕ => (wordCount y [a] N : ℝ) / (N : ℝ)) atTop (𝓝 (P.prob a)) := by
  have h := hy [a]
  have hmass : P.wordMass [a] = P.prob a := by
    simp [LetterDistribution.wordMass_cons, LetterDistribution.wordMass_nil]
  rw [hmass] at h
  refine h.congr (fun N => ?_)
  rw [wordCount_fin_eq_blockCount]

/-- `2 ⇒ 1`: if selection preserves `P`-normality, every `P`-normal sequence is a
`τ`-collective, by the single-letter frequencies of its selected subsequence. -/
theorem conditionOne_of_conditionTwo {b : ℕ} {P : LetterDistribution b} {τ : ℕ → ℕ}
    (h : ConditionTwo P τ) : ConditionOne P τ := by
  intro x hx a
  exact letter_frequency_of_isWeightedNormal (h x hx) a

end Agafonov.Kamae1973
