/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.SuccessorInterface
public import LeanPool.BurnsideX.ART.CubeFree.OverlapFreeSequence

/-! # The deferred winner-output relation and its single threshold sequence

The relation describes an actual ≥78 signed-family computation with the paper's
certified policies, profile minima and positioned tie comparison. All runs use
one fixed sequence. It is not a relation between arbitrary quotient-equivalent
words. Its implementation and defining run characterization remain deferred.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Definition obligation: the single overlap-free sequence used by every
rank's certification. It is selected once, not separately for each run. -/
noncomputable def rankCertificationSequence : ℕ → Bool :=
  StageRaw.certificationSequence

/-- The globally fixed sequence starts with the high certification threshold. -/
theorem rankCertificationSequence_one : rankCertificationSequence 1 = true :=
  firstHighSequence_one _

/-- Basic obligation: selection from the already stated Deep existence result.
The property has no existence content beyond its explicit premise. -/
theorem rankCertificationSequence_spec
    (hex : ∃ s : ℕ → Bool, ∀ start period, 0 < period →
      ∃ j, j ≤ period ∧ s (start + j) ≠ s (start + period + j)) :
    ∀ start period, 0 < period → ∃ j, j ≤ period ∧
      rankCertificationSequence (start + j) ≠
        rankCertificationSequence (start + period + j) := by
  exact firstHighSequence_overlap_free _ (Classical.epsilon_spec hex)

/-- Definition obligation: B is an actual winner-mask output on input A,
using the fixed sequence above and fixed permitted certification thresholds.
Its intended working input domain is the preceding canonical μ band, μ=n−123,
as in the supplied winner bound/stability statements. Existence on that whole
domain is a Higher obligation, not part of the definition. -/
noncomputable def IsRankWinnerOutput {m : ℕ} (n s : ℕ)
    (A B : FreeGroup (Fin m)) : Prop :=
  StageRaw.winnerOutput m n s (StageRaw.input n s) A B

/-- Basic obligation: canonical words are the image of the actual winner
process on λ-semicanonical inputs, λ=n/2+46. This is the paper's image
definition, independent of the later unique-coset representative choice.
Image/fixed-point equivalence is not asserted as a Basic law. -/
theorem canonicalWords_succ_iff_winner_output {m : ℕ} (n s : ℕ) (hs : 2 ≤ s)
    (B : FreeGroup (Fin m)) :
    B ∈ canonicalWords n s ↔ ∃ A : FreeGroup (Fin m),
      A ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) A ∧ IsRankWinnerOutput n s A B := by
  match s with
  | 0 | 1 => omega
  | s + 2 => rfl

/-- The immediate quantitative and literal winner-output laws. The relation
is a parameter; none of the fields supplies an implementation or quotient
uniqueness. In particular determinism belongs to the separate stability proof. -/
structure RankWinnerOutputHypotheses (m n s : ℕ)
    (output : FreeGroup (Fin m) → FreeGroup (Fin m) → Prop) : Prop where
  exists_output : ∀ A ∈ canonicalWords (m := m) n (s - 1),
    ¬HasLargeRankPower n s ((n : ℚ) - 123) A → ∃ B, output A B
  output_properties : ∀ A B, A ∈ canonicalWords (m := m) n (s - 1) →
    ¬HasLargeRankPower n s ((n : ℚ) - 123) A → output A B →
      B ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) B ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s, relators n i)) B =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s, relators n i)) A
  unchanged_small : ∀ A ∈ canonicalWords (m := m) n (s - 1),
    ¬HasLargeRankPower n s (rankImmediateThreshold n : ℚ) A → output A A
  inv : ∀ A B, A ∈ canonicalWords (m := m) n (s - 1) →
    ¬HasLargeRankPower n s ((n : ℚ) - 123) A → output A B → output A⁻¹ B⁻¹

end BurnsideX.Proof
