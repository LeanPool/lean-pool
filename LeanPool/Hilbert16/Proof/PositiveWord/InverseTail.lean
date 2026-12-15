/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.PositiveWord.BlockLegality
public import LeanPool.Hilbert16.Proof.PositiveWord.LegalDomain

/-! # Cancelling a common prefix of supplied inverse words

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.1, lines 61–68,
and §3.3, lines 369–378. This is the domain-sensitive cancellation required for
backward registered transitions. No word is assumed to preserve its source set.
-/

@[expose] public section

namespace Hilbert16.PositiveWord

open Set

/-- A legal word is injective between any two legal inputs, even when the inputs
were obtained from different moving images. Source: §1.1, positive-power convention.
Every atom has positive scale and exponent, so the maximal legal domain theorem
gives strict monotonicity there. -/
theorem eval_injective_of_legal (W : PositiveWord) {x y : ℝ}
    (hx : W.LegalOn {x}) (hy : W.LegalOn {y}) (hxy : W.eval x = W.eval y) : x = y := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hm, _⟩ := word_legal_domain W
  exact hm.injOn hx hy hxy

/-- Suppose `G` reverses `A` and `R ++ G` reverses `A ++ B` on `K`, with every
word legal on its actual image. Then `R` reverses the intervening block `B` on
`A(K)`. Source: §3.3, lines 369–378, cancellation of shared registered prefixes.
Proof: append legality gives legality of B, R, and G at the relevant intermediate
points. Applying G to R(B(A(x))) and A(x) gives x in both cases. Injectivity of G
on its maximal legal domain cancels it. Thus only the given left inverse identities
are needed, and no common invariant interval is assumed. -/
theorem inverse_tail (A B G R : PositiveWord) (K : Set ℝ)
    (hAB : (A ++ B).LegalOn K) (hG : G.LegalOn (A.eval '' K))
    (hRG : (R ++ G).LegalOn ((A ++ B).eval '' K))
    (hi : ∀ x ∈ K, G.eval (A.eval x) = x)
    (hi' : ∀ x ∈ K, (R ++ G).eval ((A ++ B).eval x) = x) :
    B.LegalOn (A.eval '' K) ∧
    R.LegalOn (B.eval '' (A.eval '' K)) ∧
    ∀ y ∈ A.eval '' K, R.eval (B.eval y) = y := by
  have himage : (A ++ B).eval '' K = B.eval '' (A.eval '' K) := by
    ext y
    simp only [mem_image, eval_append]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨A.eval x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  obtain ⟨hR, hG'⟩ := (legalOn_append_iff R G _).mp hRG
  refine ⟨((legalOn_append_iff A B K).mp hAB).2, by rwa [← himage], ?_⟩
  rintro y ⟨x, hx, rfl⟩
  apply eval_injective_of_legal G
  · apply hG'.mono
    rw [singleton_subset_iff]
    exact ⟨(A ++ B).eval x, ⟨x, hx, rfl⟩, by rw [eval_append]⟩
  · exact hG.mono (singleton_subset_iff.mpr ⟨x, hx, rfl⟩)
  · simpa only [eval_append, hi x hx] using hi' x hx

end Hilbert16.PositiveWord
