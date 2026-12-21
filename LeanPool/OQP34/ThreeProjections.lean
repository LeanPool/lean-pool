/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
/- Modified for Lean Pool.
The port adapts the upstream source to the pinned dependencies and repository layout.
-/

/-
`mem_spectrum_sub_of_eq_smul_sub` and `nontrivial_clm_of_nontrivial` are copied from Google
DeepMind's formalization of Gao, Ji and Liu, arXiv:2609.18865 (google-deepmind/formal-papers-2026,
commit 74af66e, `FourProjections.lean`, Apache License 2.0), where they are private.

The file copied from carries this notice:

   Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minbo Gao, Zhengfeng Ji, Chenghua Liu,
   "Quantum Behaviors Are Not Semialgebraic", arXiv:2609.18865 (v1),
   https://arxiv.org/abs/2609.18865. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied.
-/
module

public import LeanPool.OQP34.Defs
public import LeanPool.OQP34.PaperLib.WeylCriterion
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Three projections summing to a scalar

`OQP34.three_projections_sum`: if three self-adjoint projections on a nonzero complex Hilbert space
sum to `γ`, then `γ ∈ {0, 1, 3/2, 2, 3}`. This is Lemma 4 of the written proof
(S. A. Kruglyak, V. I. Rabanovich and Yu. S. Samoilenko, "On sums of projections", Funct. Anal.
Appl. 36 (2002) 182-195, doi:10.1023/A:1020193804109, Proposition 2(a)).

The proof is spectral. Put `A = P₀ + P₁ = γ - P₂`. The spectrum of `P₂` lies in `{0, 1}`, so
the spectrum of `A` lies in `{γ - 1, γ}`; it is nonempty. The spectrum of a sum of two
projections lies in `[0, 2]` and is symmetric about `1` inside `(0, 2)`. A spectral value in
`(0, 2)` other than `1` forces `{γ - 1, γ}` to be symmetric about `1`, so `γ = 3/2`; otherwise
some spectral value lies in `{0, 1, 2}`, so `γ ∈ {0, 1, 2, 3}`.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap

namespace OQP34

theorem mem_spectrum_sub_of_eq_smul_sub
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : H →L[ℂ] H} {α : ℝ} (hB : B = (α : ℂ) • (1 : H →L[ℂ] H) - A) (μ : ℝ) :
    ((μ : ℝ) : ℂ) ∈ spectrum ℂ B ↔ ((α - μ : ℝ) : ℂ) ∈ spectrum ℂ A := by
  rw [spectrum.mem_iff, spectrum.mem_iff, hB]
  have heq : algebraMap ℂ (H →L[ℂ] H) (μ : ℂ) - ((α : ℂ) • (1 : H →L[ℂ] H) - A) =
      -(algebraMap ℂ (H →L[ℂ] H) ((α - μ : ℝ) : ℂ) - A) := by
    simp only [Algebra.algebraMap_eq_smul_one, Complex.ofReal_sub, sub_smul]; abel
  rw [heq]
  exact not_congr ⟨fun h ↦ by simpa using h.neg, IsUnit.neg⟩

theorem nontrivial_clm_of_nontrivial
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H] :
    Nontrivial (H →L[ℂ] H) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  exact ⟨⟨1, 0, fun h ↦ hv (by simpa using DFunLike.congr_fun h v)⟩⟩

/-- Lemma 4: three projections on a nonzero Hilbert space summing to `γ` force
`γ ∈ {0, 1, 3/2, 2, 3}`. -/
theorem three_projections_sum
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] {P : Setting → H →L[ℂ] H} (hP : ∀ i, IsStarProjection (P i)) {γ : ℝ}
    (hsum : ∑ i, P i = (γ : ℂ) • (1 : H →L[ℂ] H)) :
    γ = 0 ∨ γ = 1 ∨ γ = 3 / 2 ∨ γ = 2 ∨ γ = 3 := by
  set A : H →L[ℂ] H := P 0 + P 1 with hAdef
  have hA_eq : P 2 = (γ : ℂ) • (1 : H →L[ℂ] H) - A := by
    rw [← hsum, Fin.sum_univ_three, hAdef]; abel
  -- every real spectral value of `A` is `γ` or `γ - 1`
  have hvals : ∀ {μ : ℝ}, ((μ : ℝ) : ℂ) ∈ spectrum ℂ A → μ = γ ∨ μ = γ - 1 := by
    intro μ hμ
    have hμ' : ((γ - (γ - μ) : ℝ) : ℂ) ∈ spectrum ℂ A := by
      rwa [show γ - (γ - μ) = μ by ring]
    rw [← mem_spectrum_sub_of_eq_smul_sub hA_eq] at hμ'
    rcases (hP 2).isIdempotentElem.spectrum_subset ℂ hμ' with h | h
    · left
      have : γ - μ = 0 := by exact_mod_cast h
      linarith
    · right
      have : γ - μ = 1 := by exact_mod_cast (Set.mem_singleton_iff.mp h)
      linarith
  -- the spectrum of `A` is nonempty
  have := nontrivial_clm_of_nontrivial (H := H)
  obtain ⟨z, hz⟩ := spectrum.nonempty A
  obtain ⟨hre, hIcc⟩ := ContinuousLinearMap.mem_spectrum_add_of_isStarProjection (hP 0) (hP 1) hz
  set μ : ℝ := z.re
  have hμ : ((μ : ℝ) : ℂ) ∈ spectrum ℂ A := by rw [hre]; exact hz
  by_cases hint : μ ∈ Set.Ioo (0 : ℝ) 2 ∧ μ ≠ 1
  · have hr := ContinuousLinearMap.two_sub_mem_spectrum_add_of_isStarProjection (hP 0) (hP 1)
      hint.1 hμ
    have hne : μ ≠ 1 := hint.2
    rcases hvals hμ with h1 | h1 <;> rcases hvals hr with h3 | h3
    · exact absurd (by linarith : μ = 1) hne
    · right; right; left; linarith
    · right; right; left; linarith
    · exact absurd (by linarith : μ = 1) hne
  · have h012 : μ = 0 ∨ μ = 1 ∨ μ = 2 := by
      rcases hIcc with ⟨h0, h2⟩
      by_contra hcon
      push Not at hcon
      exact hint ⟨⟨lt_of_le_of_ne h0 (Ne.symm hcon.1), lt_of_le_of_ne h2 hcon.2.2⟩, hcon.2.1⟩
    rcases hvals hμ with h1 | h1 <;> rcases h012 with h | h | h
    · left; linarith
    · right; left; linarith
    · right; right; right; left; linarith
    · right; left; linarith
    · right; right; right; left; linarith
    · right; right; right; right; linarith

end OQP34
