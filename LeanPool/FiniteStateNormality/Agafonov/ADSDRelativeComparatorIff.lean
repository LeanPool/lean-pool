/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.ADSDRelativeNormality

/-!
# Relative-comparator characterizations of weighted normality

This module proves the full existential-comparator equivalences in
Huang, Lutz, Mayordomo, and Stull, *Asymptotic Divergences and Strong
Dichotomy*, IEEE Transactions on Information Theory (2021),
Theorem II.1(4) at a fixed block length and Theorem II.2(4) for all
block lengths.

The relative block divergence in the compiled development is the KL
divergence between the two empirical block distributions. When the
streams agree, these distributions are identical. The finite-alphabet
self-KL theorem handles zero coordinates by assigning zero to a
zero-numerator term; it does not declare a spurious infinite divergence.
No support assumption on the reference distribution or either stream
is needed.
-/

@[expose] public section



namespace Agafonov

noncomputable section

/-- The pointwise relative block KL divergence of a stream from itself
vanishes, including when its empirical law has zero coordinates. -/
theorem ADSD_relativeBlockKL_self {b : ℕ}
    (S : ℕ → Fin b) (k n : ℕ) :
    relativeBlockKL S S k n = 0 := by
  simp [relativeBlockKL]

/-- The fixed-length upper relative block divergence of a stream from
itself is zero. -/
theorem ADSD_relativeUpperBlockDivergence_self {b : ℕ}
    (S : ℕ → Fin b) (k : ℕ) :
    relativeUpperBlockDivergence S S k = 0 := by
  have h : relativeBlockKL S S k = fun _ : ℕ => 0 := by
    funext n
    exact ADSD_relativeBlockKL_self S k n
  simp [relativeUpperBlockDivergence, h]

/-- The global upper relative divergence of a stream from itself is
zero, since every positive block length has zero upper divergence. -/
theorem ADSD_relativeUpperDivergence_self {b : ℕ}
    (S : ℕ → Fin b) :
    relativeUpperDivergence S S = 0 := by
  apply (relativeUpperDivergence_eq_zero_iff S S).2
  intro k _hk
  exact ADSD_relativeUpperBlockDivergence_self S k

/-- Theorem II.1(4): at each fixed block length, alpha-normality is
equivalent to the existence of an alpha-normal comparator with zero
upper relative block divergence. The comparator may be the stream
itself, so no support hypothesis is required. -/
theorem ADSD_relativeComparator_iff_normalAt {b : ℕ}
    (α : LetterDistribution b) (S : ℕ → Fin b) (k : ℕ) :
    ADSDNormalAt α S k ↔
      ∃ T : ℕ → Fin b,
        ADSDNormalAt α T k ∧ relativeUpperBlockDivergence S T k = 0 := by
  constructor
  · intro hS
    exact ⟨S, hS, ADSD_relativeUpperBlockDivergence_self S k⟩
  · rintro ⟨T, hT, hrel⟩
    exact ADSD_relative_zero_normal_transfer_at α S T k hT hrel

/-- Theorem II.2(4): weighted alpha-normality is equivalent to the
existence of a weighted alpha-normal comparator with zero global upper
relative divergence. No support hypothesis is required. -/
theorem ADSD_relativeComparator_iff_weightedNormal {b : ℕ}
    (α : LetterDistribution b) (S : ℕ → Fin b) :
    IsWeightedNormal α S ↔
      ∃ T : ℕ → Fin b,
        IsWeightedNormal α T ∧ relativeUpperDivergence S T = 0 := by
  constructor
  · intro hS
    exact ⟨S, hS, ADSD_relativeUpperDivergence_self S⟩
  · rintro ⟨T, hT, hrel⟩
    exact ADSD_relative_zero_normal_transfer α S T hT hrel

end
end Agafonov
