/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import LeanPool.Erdos1127.Internal.Davies
public import LeanPool.Erdos1127.Internal.Kunen

/-!
# Erdős Problem #1127 — Complete ZFC Independence Theorem Suite

This module assembles the independence of Erdős Problem #1127, which asks for a
partition of `ℝⁿ` into countably many subsets with distinct distances between
unordered pairs in each subset. The ambient Lean theory supplies the initial
model `ZFSet.{0} ⊨ ZFC`.

- **Object-level equivalence** (`erdos1127_iff_CH`, `erdos1127Dim_iff_CH`,
  `erdos1127_dim1_iff_CH`, `erdos1127_dim2_iff_CH`): in native Mathlib (`EuclideanSpace ℝ (Fin n)`),
  Erdős Problem #1127 is equivalent to the Continuum Hypothesis `𝔠 = ℵ₁` for every
  dimension `n ≥ 1`.
- **Faithfulness** (`erdos1127_sentence_faithful`, `CH_sentence_faithful`): the first-order
  `ZFCLanguage` sentences `erdos1127Sentence` and `chSentence` realize `Erdos1127Statement` and
  `ContinuumHypothesis` in the standard cumulative hierarchy `ZFSet.{0} ⊨ ZFC`.
- **Internal equivalence** (`models_E1127_iff_CH`): inside every model `N ⊨ ZFC`,
  `(N ⊨ erdos1127Sentence) ↔ (N ⊨ chSentence)`.
- **Direction 1 — Positive Consistency & Non-Refutability**
  (`erdos1127_consistent_pos`, `erdos1127_not_refutable`): via Gödel's constructible
  universe `L^M ⊨ ZFC + CH` and the internal Kunen `ω₁`-recursion,
  `Con(ZFC) → Con(ZFC + erdos1127Sentence)` and `¬ (ZFC ⊨ᵇ ∼ erdos1127Sentence)`.
- **Direction 2 — Negative Consistency & Unprovability**
  (`erdos1127_consistent_neg`, `erdos1127_not_provable`): via Cohen forcing `Add(ω, ω₂)`
  producing `M[G] ⊨ ZFC + ¬ CH` and an internal form of Davies's converse on the line,
  `Con(ZFC) → Con(ZFC + ¬ erdos1127Sentence)` and `¬ (ZFC ⊨ᵇ erdos1127Sentence)`.
- **ZFC Independence** (`erdos1127_independent`,
  `erdos1127_relative_consistency`): `erdos1127Sentence` is neither provable nor refutable
  from `ZFC` (with relative consistency from `Con(ZFC)` in both directions).

## References

* [Erdős Problem #1127](https://www.erdosproblems.com/1127)
* P. Erdős and S. Kakutani, [On non-denumerable graphs](https://www.renyi.hu/~p_erdos/1943-05.pdf),
  Bull. Amer. Math. Soc. 49 (1943), 457–461. Part 2 treats partitions into rationally
  independent sets.
* R. O. Davies, Partitioning the plane into denumerably many sets without repeated distances,
  [Math. Proc. Camb. Philos. Soc. 72 (1972), 179–183](https://doi.org/10.1017/S0305004100046983).
  Theorem 1 proves sufficiency in the plane. Theorem 2 proves necessity on the line.
* K. Kunen, [Partitioning Euclidean space](https://doi.org/10.1017/S0305004100067426),
  Math. Proc. Cambridge Philos. Soc. 102 (1987), 379–383.
* C. Xiang, A Unified First-Order ZFC, Constructibility, and Forcing Framework in Lean 4,
  [§3](https://hexagonmath.org/2612.00709v1).
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Erdos1127

open ZFCLanguage

/-! ### Top-Level Re-Exports in `Erdos1127` -/

/-- Faithfulness of `erdos1127Sentence` in the cumulative hierarchy `ZFSet.{0}`. -/
theorem erdos1127_sentence_faithful :
    (ZFSet.{0} ⊨ erdos1127Sentence) ↔ Erdos1127Statement :=
  ZFCLanguage.erdos1127_sentence_faithful

/-- Faithfulness of `chSentence` in the cumulative hierarchy `ZFSet.{0}`. -/
theorem CH_sentence_faithful :
    (ZFSet.{0} ⊨ chSentence) ↔ ContinuumHypothesis :=
  ZFCLanguage.CH_sentence_faithful

/-- Inside any model `N ⊨ ZFC`, `erdos1127Sentence` is equivalent to `chSentence`. -/
theorem models_E1127_iff_CH {N : Type*} [ZFCLanguage.Structure N] [N ⊨ ZFC] :
    (N ⊨ erdos1127Sentence) ↔ (N ⊨ chSentence) :=
  ⟨Internal.models_E1127_imp_CH, Internal.CH_imp_models_E1127⟩

/-- Direction 1 (positive relative consistency): `Con(ZFC) → Con(ZFC + erdos1127Sentence)`. -/
theorem erdos1127_consistent_pos :
    Consistent ZFC → Consistent (insert erdos1127Sentence ZFC) :=
  Internal.erdos1127_consistent_pos

/-- Direction 1 (unconditional non-refutability): `ZFC` does not refute `erdos1127Sentence`. -/
theorem erdos1127_not_refutable :
    ¬ (ZFC ⊨ᵇ ∼ erdos1127Sentence) :=
  Internal.erdos1127_not_refutable

/-- Direction 2 (negative relative consistency): `Con(ZFC) → Con(ZFC + ¬ erdos1127Sentence)`. -/
theorem erdos1127_consistent_neg :
    Consistent ZFC → Consistent (insert (∼ erdos1127Sentence) ZFC) :=
  Internal.erdos1127_consistent_neg

/-- Direction 2 (unconditional unprovability): `ZFC` does not prove `erdos1127Sentence`. -/
theorem erdos1127_not_provable :
    ¬ (ZFC ⊨ᵇ erdos1127Sentence) :=
  Internal.erdos1127_not_provable

/-- Relative consistency of both `ZFC + erdos1127Sentence` and `ZFC + ¬ erdos1127Sentence` from
  `Con(ZFC)`. -/
theorem erdos1127_relative_consistency :
    Consistent ZFC →
      Consistent (insert erdos1127Sentence ZFC) ∧
      Consistent (insert (∼ erdos1127Sentence) ZFC) := fun hcon =>
  ⟨erdos1127_consistent_pos hcon, erdos1127_consistent_neg hcon⟩

/-- **Main Theorem (Erdős Problem #1127)**:
Erdős Problem #1127 (`erdos1127Sentence`) is independent of `ZFC`. -/
theorem erdos1127_independent :
    ¬ (ZFC ⊨ᵇ erdos1127Sentence) ∧ ¬ (ZFC ⊨ᵇ ∼ erdos1127Sentence) :=
  ⟨erdos1127_not_provable, erdos1127_not_refutable⟩

end Erdos1127
