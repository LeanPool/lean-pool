/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Kraus.Wielandt.RectangularSpan.Basic
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Kraus.Wielandt.RankOne.Construction
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Kraus.Wielandt.RectangularSpan.Universality
public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.Tensor

/-!
# Rectangular Span Foundations: Lemma 2(b) (blocked fixed-length matrix spanning)

This module contains the foundational rectangular-span theory used in the Wielandt
bound: the basic one-sided rectangular span and the blocked fixed-length matrix
spanning theorem for Lemma 2(b).

The later growth, stabilization, universality, and sharp quantitative theorems
live in `TNLean.Wielandt.RectangularSpan.Growth` and
`TNLean.Wielandt.RectangularSpan.Universality`.

## Main results

- `Kraus.rectSpan`
- `wielandt_blocked_assembly`

## Full rank-one extraction for MPS tensors

This file preserves the paper-facing MPS rank-one extraction theorem and proves
Wielandt Lemma 2(b). The finite-family construction is in
`TNLean.Kraus.Wielandt.RankOne.ExtractionFull`.

### References

- arXiv:0909.5347, Lemma 2(b)

## Rectangular span growth for matrix product tensors

The rectangular-span growth and stabilization results hold for arbitrary finite
matrix families. This module restates them for matrix product tensors.

## Rectangular span universality compatibility names

Transfer-free results are proved for arbitrary finite matrix families in the corresponding
`Kraus` module. The three normality capstones remain specific to matrix product tensors.
-/

@[expose] public section

section

open scoped Matrix

namespace MPSTensor

variable {α : Type*} {D : ℕ}

/-! ## Blocked fixed-length matrix spanning -/

/-- **Fixed-length matrix spanning at the blocked level.**

Reduces the Wielandt bound to producing a rank-one element in the word
span of the **blocked** tensor. The blocking period `L` absorbs the
word lengths of both the column and row eigenvectors.

### Conclusion:
`Kraus.wordSpan A ((D - 1 + (m_blocked + (D - 1))) * L) = ⊤`. -/
theorem wielandt_blocked_assembly [NeZero D]
    (A : MPTensor α (Fin D))
    (hNormal : Kraus.IsNormal A)
    (L : ℕ) (hL : 0 < L)
    (σ₀ : Fin L → α)
    (φ : Fin D → ℂ) (hφ : φ ≠ 0)
    (μ : ℂ) (hμ : μ ≠ 0)
    (heigφ : Kraus.evalWord A (List.ofFn σ₀) *ᵥ φ = μ • φ)
    (τ₀ : Fin L → α)
    (ψ : Fin D → ℂ) (hψ : ψ ≠ 0)
    (ν : ℂ) (hν : ν ≠ 0)
    (heigψ : (Kraus.evalWord A (List.ofFn τ₀))ᵀ *ᵥ ψ = ν • ψ)
    {m_blocked : ℕ}
    (hRankOne :
      Matrix.vecMulVec φ ψ ∈ Kraus.wordSpan (Kraus.block A L) m_blocked) :
    Kraus.wordSpan A ((D - 1 + (m_blocked + (D - 1))) * L) = ⊤ := by
  have hBtop : Kraus.wordSpan (Kraus.block A L) ((D - 1) + (m_blocked + (D - 1))) = ⊤ :=
    Kraus.wielandt_lemma2b_conditional (Kraus.block A L) (hNormal.block hL)
      σ₀ μ hμ φ hφ (by simpa [Kraus.block_apply] using heigφ)
      τ₀ ν hν ψ hψ (by simpa [Kraus.block_apply] using heigψ) hRankOne
  rwa [Kraus.wordSpan_block] at hBtop

end MPSTensor

end

section

open scoped Matrix

namespace MPSTensor

variable {α : Type*} {D : ℕ}

/-- **Wielandt Lemma 2(b), unconditional version.**

For any normal MPS tensor `A` with positive bond dimension, some fixed-length
word span is the full matrix algebra. -/
theorem wielandt_lemma2b [NeZero D]
    (A : MPTensor α (Fin D)) (hN : Kraus.IsNormal A) :
    ∃ N : ℕ, Kraus.wordSpan A N = ⊤ := by
  classical
  obtain ⟨N₀, hN₀pos, hN₀⟩ := hN
  obtain ⟨σ₀, τ₀, φ, ψ, μ, ν, m_blocked,
      hφ, hψ, hμ, hν, heigφ, heigψ, hRankOne⟩ :=
    Kraus.exists_rankOne_mem_wordSpan_block A hN₀ hN₀pos
  exact ⟨(D - 1 + (m_blocked + (D - 1))) * N₀,
    wielandt_blocked_assembly A ⟨N₀, hN₀pos, hN₀⟩ N₀ hN₀pos
      σ₀ φ hφ μ hμ heigφ
      τ₀ ψ hψ ν hν heigψ hRankOne⟩

end MPSTensor

end

section

open scoped Matrix

namespace MPSTensor

open Module

variable {α : Type*} {D : ℕ}

/-- Under normality, some rectangular span equals the full range of left
multiplication. -/
theorem exists_rectSpan_eq_range_of_isNormal
    (P : Matrix (Fin D) (Fin D) ℂ) (A : MPTensor α (Fin D))
    (hN : Kraus.IsNormal A) :
    ∃ n, Kraus.rectSpan P A n = LinearMap.range (LinearMap.mulLeft ℂ P) := by
  obtain ⟨N₀, _hN₀pos, hN₀⟩ := hN
  exact ⟨N₀, Kraus.rectSpan_eq_range_of_wordSpan_eq_top P A hN₀⟩

end MPSTensor

end

section

open scoped Matrix
namespace MPSTensor
open Module Matrix Wielandt
variable {α : Type*} {D : ℕ}

/-- Under normality, the sharp rank-one conclusion holds at the exact word length. -/
theorem vecMulVec_eigenvector_exact_wordSpan
    (A : MPTensor α (Fin D)) (i₀ : α) (hN : Kraus.IsNormal A)
    (hNotInv : ¬ IsUnit (toLin' (A i₀))) {φ : Fin D → ℂ} {μ : ℂ} (hμ : μ ≠ 0)
    (heig : A i₀ *ᵥ φ = μ • φ) :
    ∀ ψ : Fin D → ℂ, vecMulVec φ ψ ∈ Kraus.wordSpan A (D ^ 2 - D + 1) := by
  intro ψ
  set r := nilpIndex (toLin' (A i₀))
  have hStrict : ∀ n,
      finrank ℂ (Kraus.rectSpan ((A i₀) ^ r) A n) < D * ((A i₀) ^ D).rank →
      finrank ℂ (Kraus.rectSpan ((A i₀) ^ r) A n) <
        finrank ℂ (Kraus.rectSpan ((A i₀) ^ r) A (n + 1)) :=
    fun n hlt => Kraus.rectSpan_nilpIndex_strict_growth_of_isNormal A i₀ hN n hlt
  obtain ⟨n₀, hn₀, hstab⟩ :=
    Kraus.rectSpan_nilpIndex_eq_range_of_strict_growth A i₀ hStrict
  have hmem : vecMulVec φ ψ ∈ Kraus.wordSpan A (r + n₀) :=
    Kraus.vecMulVec_eigenvector_mem_wordSpan_nilpIndex A i₀ hμ heig hstab ψ
  have hbound : r + n₀ ≤ D ^ 2 - D + 1 := by
    calc
      r + n₀ ≤ r + D * ((A i₀) ^ D).rank := Nat.add_le_add_left hn₀ _
      _ = D * ((A i₀) ^ D).rank + r := by ring
      _ ≤ D ^ 2 - D + 1 := Kraus.sharp_bound_le A i₀ hNotInv
  exact Kraus.vecMulVec_eigenvector_mem_wordSpan_of_le A i₀ hμ heig hbound hmem

end MPSTensor

end
