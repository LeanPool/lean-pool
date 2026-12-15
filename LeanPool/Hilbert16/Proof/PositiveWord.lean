/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.PowerSegment
public import Mathlib.Data.List.Basic
public import Mathlib.Order.Interval.Set.Defs

/-!
# Positive-power words and their legal domains

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, Definition `def:word`,
lines 53–58. DAG node: `D01_PositiveWord`.

Words are lists in traversal order: `[s₁, ..., sₙ]` evaluates to `sₙ ∘ ... ∘ s₁`.
Length, concatenation and prefixes use the native list operations. In particular, lengths
count the chosen representation; words are not identified by equality of their evaluated maps.

The empty word represents the identity with length zero and exponent product one,
as in [Definition 2.3](https://arxiv.org/html/2611.37789v1#S2.Thmthm3).

Legality is a predicate on arbitrary real sets, so it can also describe open neighborhoods and
moving image tubes. The source's positive compact intervals use `Set.Icc` with ordered positive
endpoints. No exponent-product, inverse, self-map or analytic regularity condition is bundled
into legality; such requirements are separate hypotheses or consequences in later nodes.
-/

@[expose] public section

namespace Hilbert16

/-- A finite list of positive-power segments in application order.

Source: Definition `def:word`, lines 53–58 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
The first entry acts first. The empty list is allowed for the zero-length base in §4.2, line 412.
The representation length is the native `List.length`.
-/
abbrev PositiveWord := List PowerSegment

namespace PositiveWord

/-- Evaluate a word by applying its segments in list order.

Source: the composite `W = sₙ ∘ ... ∘ s₁` in Definition `def:word`, line 54 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
The empty fold returns its input, so the empty word evaluates to the identity.
-/
noncomputable def eval (W : PositiveWord) (x : ℝ) : ℝ :=
  W.foldl (fun t s ↦ s.eval t) x

/-- Evaluate the first `k` segments of a word, with the empty prefix equal to the identity.

Source: the partial composite `W⁽ᵏ⁾` in Definition `def:word`, line 58 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
This uses native `List.take`; legality checks only `k ≤ W.length`.
-/
noncomputable def prefixEval (W : PositiveWord) (k : ℕ) (x : ℝ) : ℝ :=
  eval (W.take k) x

/-- The product of the real exponents of the listed segments, with empty product one.

Source: `Π(W)` in Definition `def:word`, line 58 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
The condition that this product equals one is separate from the definition of a legal word.
-/
noncomputable def exponentProduct (W : PositiveWord) : ℝ :=
  W.foldl (fun p s ↦ p * s.nu) 1

/-- Every input and every prefix output is strictly positive on `K`.

Definition 2.3 of the published paper checks all prefixes from zero to the length
of the word. The zeroth prefix checks the input and the last prefix checks the final output.
-/
def LegalOn (W : PositiveWord) (K : Set ℝ) : Prop :=
  ∀ x ∈ K, ∀ k : ℕ, k ≤ W.length → 0 < prefixEval W k x

/-- Legality on the source's nonempty positive compact interval `[lower, upper]`.

Source: the positive compact tube in Definition `def:word`, line 58 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
The interval is Mathlib's `Set.Icc`. Equal endpoints are permitted; any requirement of a
nonempty interior must be stated separately. The word need not map this interval into itself.
-/
def LegalOnInterval (W : PositiveWord) (lower upper : ℝ) : Prop :=
  0 < lower ∧ lower ≤ upper ∧ LegalOn W (Set.Icc lower upper)

end PositiveWord

end Hilbert16
