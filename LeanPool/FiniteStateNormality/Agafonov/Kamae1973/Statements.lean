/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.BlockFamilyDefs
public import Mathlib.Order.LiminfLimsup

/-!
# Kamae (1973), Theorem 4: frozen statements

The four conditions of T. Kamae, *Subsequences of normal sequences*, Israel J. Math. 16
(1973), p. 139 and Theorem 4 on p. 147, in the finite-alphabet scope with a letter law `P`
that is not a point mass, and the statements of the auxiliary results used in the proof
(finite-block form of complete determinism, zero-entropy disjointness, the positive-entropy
correlated joining); the random-fill statement is in `RandomFillStatement`, which needs measure
theory. Each statement is a `Prop`; the proof modules
prove these propositions without changing them.
-/

@[expose] public section



namespace Agafonov
namespace Kamae1973

open Filter Topology
open scoped BigOperators

/-- Indicator of the range of a selection function. -/
noncomputable def rangeIndicator (τ : ℕ → ℕ) (k : ℕ) : Bool :=
  @decide (k ∈ Set.range τ) (Classical.propDecidable _)

/-- A letter law concentrated on one letter. -/
def IsPointMass {b : ℕ} (P : LetterDistribution b) : Prop :=
  ∃ a : Fin b, P.prob a = 1

/-- Kamae's τ-collective, finite-alphabet form: every letter frequency of `x ∘ τ` tends to
its `P`-probability (the letter frequencies of a `P`-normal `x` itself tend to `P`). -/
def IsCollective {b : ℕ} (P : LetterDistribution b) (x : ℕ → Fin b) (τ : ℕ → ℕ) : Prop :=
  ∀ a : Fin b, Tendsto (fun N : ℕ => (wordCount (fun n => x (τ n)) [a] N : ℝ) / (N : ℝ))
    atTop (𝓝 (P.prob a))

/-- The growth hypothesis `limsup τ(n)/n < ∞`, in eventual-linear form. -/
def HasLinearGrowth (τ : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (τ n : ℝ) ≤ C * (n : ℝ)

/-- Condition 1: every `P`-normal sequence is a τ-collective. -/
def ConditionOne {b : ℕ} (P : LetterDistribution b) (τ : ℕ → ℕ) : Prop :=
  ∀ x : ℕ → Fin b, IsWeightedNormal P x → IsCollective P x τ

/-- Condition 2: selection by τ maps `P`-normal sequences to `P`-normal sequences. -/
def ConditionTwo {b : ℕ} (P : LetterDistribution b) (τ : ℕ → ℕ) : Prop :=
  ∀ x : ℕ → Fin b, IsWeightedNormal P x → IsWeightedNormal P (fun n => x (τ n))

/-- Condition 3: the image of the `P`-normal sequences under selection by τ is exactly the
set of `P`-normal sequences. -/
def ConditionThree {b : ℕ} (P : LetterDistribution b) (τ : ℕ → ℕ) : Prop :=
  {y : ℕ → Fin b | ∃ x : ℕ → Fin b, IsWeightedNormal P x ∧ y = fun n => x (τ n)} =
    {y : ℕ → Fin b | IsWeightedNormal P y}

/-- Condition 4: the range indicator of τ is completely deterministic. -/
def ConditionFour (τ : ℕ → ℕ) : Prop :=
  IsCompletelyDeterministic (rangeIndicator τ)

/-- K1: finite-block form of complete determinism. -/
def CompletelyDeterministicIffStatement : Prop :=
  ∀ t : ℕ → Bool, IsCompletelyDeterministic t ↔
    ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 1 ≤ n ∧
      limsup (fun N : ℕ => finiteLawEntropy (empiricalLaw t N n) / (n : ℝ)) atTop < ε

/-- K6 (Lemma 3.2, p. 139): a joining of the i.i.d. law of `P` with a zero-entropy block
family over any finite alphabet is the product. -/
def ZeroEntropyDisjointStatement : Prop :=
  ∀ {b : ℕ} {C : Type} [Fintype C] (P : LetterDistribution b) (μ : BlockFamily C)
    (ν : BlockFamily (Fin b × C)),
    (∀ n : ℕ, ν.fst n = fun w : Fin n → Fin b => ∏ i : Fin n, P.prob (w i)) →
    (∀ n : ℕ, ν.snd n = μ.law n) →
    μ.entropyRate = 0 →
    ∀ n : ℕ, ν.law n = BlockFamily.prod P μ n

/-- K5 (Lemma 3.1, p. 136): positive entropy gives a joining with the i.i.d. law of `P`
whose time-zero coordinates are correlated, with an explicit positive gap. -/
def CorrelatedJoiningStatement : Prop :=
  ∀ {b : ℕ} (P : LetterDistribution b) (μ : BlockFamily Bool),
    ¬ IsPointMass P → 0 < μ.entropyRate →
    ∃ aStar : Fin b, ∃ δ : ℝ, 0 < δ ∧ ∃ ν : BlockFamily (Fin b × Bool),
      (∀ n : ℕ, ν.fst n = fun w : Fin n → Fin b => ∏ i : Fin n, P.prob (w i)) ∧
      (∀ n : ℕ, ν.snd n = μ.law n) ∧
      P.prob aStar * μ.law 1 (fun _ => true) + δ ≤ ν.law 1 (fun _ => (aStar, true))

/-- K8 (Lemma 4.1, p. 141): Condition 4 implies Condition 2 under the growth hypothesis. -/
def PreservationStatement : Prop :=
  ∀ {b : ℕ} (P : LetterDistribution b) (τ : ℕ → ℕ),
    StrictMono τ → HasLinearGrowth τ → ConditionFour τ → ConditionTwo P τ

/-- K7 (Theorem 3, p. 139): Condition 1 implies Condition 4; no growth hypothesis. -/
def CollectiveImpliesCDStatement : Prop :=
  ∀ {b : ℕ} (P : LetterDistribution b) (τ : ℕ → ℕ),
    StrictMono τ → ¬ IsPointMass P → ConditionOne P τ → ConditionFour τ

/-- K10 (statement (4.9), pp. 142–147): Condition 4 implies Condition 3. -/
def SurjectivityStatement : Prop :=
  ∀ {b : ℕ} (P : LetterDistribution b) (τ : ℕ → ℕ),
    StrictMono τ → HasLinearGrowth τ → ConditionFour τ → ConditionThree P τ

/-- Kamae (1973), Theorem 4, finite-alphabet form. -/
def Theorem4Statement : Prop :=
  ∀ {b : ℕ} (P : LetterDistribution b) (τ : ℕ → ℕ),
    ¬ IsPointMass P → StrictMono τ → HasLinearGrowth τ →
    (ConditionOne P τ ↔ ConditionFour τ) ∧
    (ConditionTwo P τ ↔ ConditionFour τ) ∧
    (ConditionThree P τ ↔ ConditionFour τ)

end Kamae1973
end Agafonov
