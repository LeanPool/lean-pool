/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.Tensor.Words.Basic

/-!
# Block-word cancellation for block-injective parent-Hamiltonian arguments

This file provides the algebraic word-span cancellation lemmas needed in the
periodic parent-Hamiltonian closure argument for block-injective tensors.

## Main results

- `MPSTensor.exists_right_factor_of_block_word_compatibility`
- `MPSTensor.commutes_block_words_of_commutes_long_words_of_isNBlkInjective`

## Mathematical content

If words of a fixed length \(L\) span the full matrix algebra, then the trace map
`groundSpaceMap A L` is injective. We use this to formulate a block-word
compatibility argument: if a family indexed by length-\(L₀\) words satisfies a
common right-factor relation after multiplying by every length-\(K\) suffix, then
block injectivity at length \(L₀\) cancels the suffix and produces a common right
factor already at block length \(L₀\).

The final theorem applies this word-span cancellation mechanism to commutation relations:
commutation with all words of length \(m ≥ L₀\) forces commutation with all block
words of length \(L₀\).

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2021] arXiv:2011.12127,
  Section IV.C, lines 2049--2094
-/

@[expose] public section

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} {D : ℕ}

/-- If a family indexed by length-\(L₀\) words is compatible with multiplication by
single physical letters, then block injectivity strips the letter and produces a
common right factor already at block length \(L₀\). -/
private theorem exists_right_factor_of_block_letter_compatibility [Finite α]
    {A : MPTensor α (Fin D)} {L₀ : ℕ} (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀)
    {Z : (Fin L₀ → α) → Matrix (Fin D) (Fin D) ℂ}
    (hCompat : ∀ i : α, ∃ Y : Matrix (Fin D) (Fin D) ℂ,
      ∀ σ : Fin L₀ → α,
        Z σ * A i = Kraus.evalWord A (List.ofFn σ) * Y) :
    ∃ X : Matrix (Fin D) (Fin D) ℂ,
      ∀ σ : Fin L₀ → α, Z σ = Kraus.evalWord A (List.ofFn σ) * X := by
  have : Fintype α := Fintype.ofFinite α
  have hCompatBlock : ∀ τ : Fin L₀ → α,
      ∃ Yτ : Matrix (Fin D) (Fin D) ℂ,
        ∀ σ : Fin L₀ → α,
          Z σ * Kraus.evalWord A (List.ofFn τ) = Kraus.evalWord A (List.ofFn σ) * Yτ := by
    intro τ
    have hw : List.ofFn τ ≠ [] := by
      intro hnil
      have hlen : L₀ = 0 := by
        simpa [List.length_ofFn] using congrArg List.length hnil
      omega
    exact exists_evalWord_factor_of_letter_compatibility
      (A := A) (F := fun σ : Fin L₀ → α => Kraus.evalWord A (List.ofFn σ))
      (Z := Z) hCompat (List.ofFn τ) hw
  choose Y hY using hCompatBlock
  let gen : (Fin L₀ → α) → Matrix (Fin D) (Fin D) ℂ :=
    fun σ => Kraus.evalWord A (List.ofFn σ)
  have hSurj : Function.Surjective (Fintype.linearCombination ℂ gen) := by
    apply (span_range_eq_top_iff_surjective_fintypeLinearCombination ℂ gen).mp
    simpa [gen, Kraus.wordSpan] using
      (show Kraus.wordSpan A L₀ = ⊤ from hInj)
  obtain ⟨c, hc⟩ := hSurj (1 : Matrix (Fin D) (Fin D) ℂ)
  have hc' : ∑ τ, c τ • gen τ = (1 : Matrix (Fin D) (Fin D) ℂ) := by
    simpa [Fintype.linearCombination_apply] using hc
  let X : Matrix (Fin D) (Fin D) ℂ := ∑ τ, c τ • Y τ
  refine ⟨X, ?_⟩
  intro σ
  calc
    Z σ = Z σ * (1 : Matrix (Fin D) (Fin D) ℂ) := by simp
    _ = Z σ * ∑ τ, c τ • gen τ := by rw [hc']
    _ = ∑ τ, c τ • (Z σ * gen τ) := by simp [Finset.mul_sum]
    _ = ∑ τ, c τ • (gen σ * Y τ) := by
          refine Finset.sum_congr rfl ?_
          intro τ _
          rw [hY τ σ]
    _ = gen σ * ∑ τ, c τ • Y τ := by simp [Finset.mul_sum]
    _ = Kraus.evalWord A (List.ofFn σ) * X := by rfl

/-- Block-word cancellation theorem: compatibility with every suffix word of a fixed
length \(K\) implies a common right factor already at block length \(L₀\). -/
theorem exists_right_factor_of_block_word_compatibility [Finite α]
    {A : MPTensor α (Fin D)} {K L₀ : ℕ} (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀)
    {Z : (Fin L₀ → α) → Matrix (Fin D) (Fin D) ℂ}
    (hCompat : ∀ τ : Fin K → α, ∃ Yτ : Matrix (Fin D) (Fin D) ℂ,
      ∀ σ : Fin L₀ → α,
        Z σ * Kraus.evalWord A (List.ofFn τ) = Kraus.evalWord A (List.ofFn σ) * Yτ) :
    ∃ X : Matrix (Fin D) (Fin D) ℂ,
      ∀ σ : Fin L₀ → α, Z σ = Kraus.evalWord A (List.ofFn σ) * X := by
  classical
  have : Fintype α := Fintype.ofFinite α
  induction K generalizing Z with
  | zero =>
      let τ0 : Fin 0 → α := Fin.elim0
      obtain ⟨Y, hY⟩ := hCompat τ0
      refine ⟨Y, ?_⟩
      intro σ
      simpa [τ0, Kraus.evalWord] using hY σ
  | succ K ih =>
      have hCompat1 : ∀ i : α, ∃ Xi : Matrix (Fin D) (Fin D) ℂ,
          ∀ σ : Fin L₀ → α,
            Z σ * A i = Kraus.evalWord A (List.ofFn σ) * Xi := by
        intro i
        let Zi : (Fin L₀ → α) → Matrix (Fin D) (Fin D) ℂ :=
          fun σ => Z σ * A i
        have hCompatZi : ∀ τ : Fin K → α, ∃ Yτ : Matrix (Fin D) (Fin D) ℂ,
            ∀ σ : Fin L₀ → α,
              Zi σ * Kraus.evalWord A (List.ofFn τ) = Kraus.evalWord A (List.ofFn σ) * Yτ := by
          intro τ
          obtain ⟨Yτ, hYτ⟩ := hCompat (Fin.cons i τ)
          refine ⟨Yτ, ?_⟩
          intro σ
          simpa [Zi, List.ofFn_cons, Kraus.evalWord, Matrix.mul_assoc] using hYτ σ
        exact ih hCompatZi
      exact exists_right_factor_of_block_letter_compatibility hInj hL₀ hCompat1

/-- If a family has a common right boundary matrix after multiplication by every
length-\(K\) word product, and the length-\(K\) word products span the matrix
algebra, then the same common boundary matrix exists before this multiplication.

This is the spanning form used for boundary-condition comparisons. The family
index set is arbitrary; only the length-\(K\) word is a physical word of the
tensor. -/
theorem exists_common_boundary_matrix_of_word_identities_of_wordSpan_eq_top
    {A : MPTensor α (Fin D)} {ι : Type*} {K : ℕ}
    {F Z : ι → Matrix (Fin D) (Fin D) ℂ}
    (hWord : Kraus.wordSpan A K = ⊤)
    (hCompat : ∀ τ : Fin K → α,
      ∃ Yτ : Matrix (Fin D) (Fin D) ℂ,
        ∀ a : ι, Z a * Kraus.evalWord A (List.ofFn τ) = F a * Yτ) :
    ∃ Y : Matrix (Fin D) (Fin D) ℂ, ∀ a : ι, Z a = F a * Y := by
  have hspan : ∀ M ∈ Kraus.wordSpan A K,
      ∃ Y : Matrix (Fin D) (Fin D) ℂ, ∀ a : ι, Z a * M = F a * Y := by
    apply Submodule.span_induction
    · intro M hM
      rcases hM with ⟨τ, rfl⟩
      exact hCompat τ
    · exact ⟨0, by intro a; simp⟩
    · intro M₁ M₂ _ _ h₁ h₂
      rcases h₁ with ⟨Y₁, hY₁⟩
      rcases h₂ with ⟨Y₂, hY₂⟩
      refine ⟨Y₁ + Y₂, ?_⟩
      intro a
      simp [Matrix.mul_add, hY₁ a, hY₂ a]
    · intro c M _ hM
      rcases hM with ⟨Y, hY⟩
      refine ⟨c • Y, ?_⟩
      intro a
      simp [hY a]
  have hOne : (1 : Matrix (Fin D) (Fin D) ℂ) ∈ Kraus.wordSpan A K := by
    simp [hWord]
  obtain ⟨Y, hY⟩ := hspan 1 hOne
  refine ⟨Y, ?_⟩
  intro a
  simpa using hY a

/-- If a matrix commutes with all words of some length \(m ≥ L₀\), then it already
commutes with every block word of length \(L₀\). -/
theorem commutes_block_words_of_commutes_long_words_of_isNBlkInjective [Finite α]
    {A : MPTensor α (Fin D)} {L₀ m : ℕ} (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀)
    (hm : L₀ ≤ m) {X : Matrix (Fin D) (Fin D) ℂ}
    (hComm : ∀ ω : Fin m → α,
      X * Kraus.evalWord A (List.ofFn ω) = Kraus.evalWord A (List.ofFn ω) * X) :
    ∀ σ : Fin L₀ → α,
      X * Kraus.evalWord A (List.ofFn σ) = Kraus.evalWord A (List.ofFn σ) * X := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let Z : (Fin L₀ → α) → Matrix (Fin D) (Fin D) ℂ :=
    fun σ => X * Kraus.evalWord A (List.ofFn σ)
  have hmEq : L₀ + (m - L₀) = m := by omega
  have hComm' : ∀ ω : Fin (L₀ + (m - L₀)) → α,
      X * Kraus.evalWord A (List.ofFn ω) = Kraus.evalWord A (List.ofFn ω) * X := by
    intro ω
    let ω' : Fin m → α := fun i => ω (Fin.cast hmEq.symm i)
    have hω' := hComm ω'
    have hlist : List.ofFn ω' = List.ofFn ω := (List.ofFn_congr hmEq ω).symm
    simpa [ω', hlist] using hω'
  have hCompat : ∀ τ : Fin (m - L₀) → α,
      ∃ Yτ : Matrix (Fin D) (Fin D) ℂ,
        ∀ σ : Fin L₀ → α,
          Z σ * Kraus.evalWord A (List.ofFn τ) = Kraus.evalWord A (List.ofFn σ) * Yτ := by
    intro τ
    refine ⟨Kraus.evalWord A (List.ofFn τ) * X, ?_⟩
    intro σ
    have hστ := hComm' (Fin.append σ τ)
    rw [List.ofFn_fin_append, Kraus.evalWord_append, ← Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc] at hστ
    simpa [Z, Matrix.mul_assoc] using hστ
  obtain ⟨R, hR⟩ :=
    exists_right_factor_of_block_word_compatibility (A := A) hInj hL₀ (Z := Z) hCompat
  let gen : (Fin L₀ → α) → Matrix (Fin D) (Fin D) ℂ :=
    fun σ => Kraus.evalWord A (List.ofFn σ)
  have hSurj : Function.Surjective (Fintype.linearCombination ℂ gen) := by
    apply (span_range_eq_top_iff_surjective_fintypeLinearCombination ℂ gen).mp
    simpa [gen, Kraus.wordSpan] using
      (show Kraus.wordSpan A L₀ = ⊤ from hInj)
  obtain ⟨c, hc⟩ := hSurj (1 : Matrix (Fin D) (Fin D) ℂ)
  have hc' : ∑ σ, c σ • gen σ = (1 : Matrix (Fin D) (Fin D) ℂ) := by
    simpa [Fintype.linearCombination_apply] using hc
  have hXR : X = R := by
    calc
      X = X * (1 : Matrix (Fin D) (Fin D) ℂ) := by simp
      _ = X * ∑ σ, c σ • gen σ := by rw [hc']
      _ = ∑ σ, c σ • (X * gen σ) := by simp [Finset.mul_sum]
      _ = ∑ σ, c σ • (gen σ * R) := by
            refine Finset.sum_congr rfl ?_
            intro σ _
            exact congrArg (fun M => c σ • M) (hR σ)
      _ = (∑ σ, c σ • gen σ) * R := by simp [Finset.sum_mul]
      _ = R := by rw [hc', one_mul]
  intro σ
  simpa [Z, hXR] using hR σ

/-- If a matrix commutes with all words of some length \(m ≥ L₀\), then block
injectivity forces it to commute with every matrix in the ambient algebra. -/
theorem commutes_all_of_commutes_long_words_of_isNBlkInjective [Finite α]
    {A : MPTensor α (Fin D)} {L₀ m : ℕ} (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀)
    (hm : L₀ ≤ m) {X : Matrix (Fin D) (Fin D) ℂ}
    (hComm : ∀ ω : Fin m → α,
      X * Kraus.evalWord A (List.ofFn ω) = Kraus.evalWord A (List.ofFn ω) * X) :
    ∀ M : Matrix (Fin D) (Fin D) ℂ, X * M = M * X := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hBlock :=
    commutes_block_words_of_commutes_long_words_of_isNBlkInjective
      (A := A) hInj hL₀ hm hComm
  have hφ : LinearMap.mulLeft ℂ X = LinearMap.mulRight ℂ X := by
    apply LinearMap.ext_on_range
      (v := fun σ : Fin L₀ → α => Kraus.evalWord A (List.ofFn σ))
    · simpa [Kraus.wordSpan] using
        (show Kraus.wordSpan A L₀ = ⊤ from hInj)
    · intro σ
      simpa [LinearMap.mulLeft_apply, LinearMap.mulRight_apply] using hBlock σ
  intro M
  simpa [LinearMap.mulLeft_apply, LinearMap.mulRight_apply] using congrArg (fun f => f M) hφ

end MPSTensor
