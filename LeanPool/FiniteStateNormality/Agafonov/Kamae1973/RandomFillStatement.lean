/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.Statements
public import Mathlib.Probability.ProductMeasure

/-!
# Kamae (1973): the random-fill statement

The lemma behind Condition 4 ⇒ Condition 3 in its almost-sure form: keeping a `P`-normal
sequence along the range of τ and filling the other positions with independent `P`-letters
gives a `P`-normal sequence almost surely. The compact-metric lift of Theorem 4 needs this
form, not only the existence of a normal preimage. Importing the product-measure library
needs a 4 GiB Lean memory limit at the pinned Mathlib.
-/

@[expose] public section



namespace Agafonov
namespace Kamae1973

open MeasureTheory
open scoped BigOperators ENNReal

/-- The letter law `P` as a measure on `Fin b`. -/
noncomputable def letterMeasure {b : ℕ} (P : LetterDistribution b) : Measure (Fin b) :=
  ∑ a : Fin b, ENNReal.ofReal (P.prob a) • Measure.dirac a

/-- Keep `y` along the range of τ (in order) and take `z` at the unselected positions. -/
noncomputable def randomFill {b : ℕ} (τ : ℕ → ℕ) (y z : ℕ → Fin b) (k : ℕ) : Fin b :=
  @dite _ (k ∈ Set.range τ) (Classical.propDecidable _)
    (fun hk => y (Classical.choose hk)) (fun _ => z k)

/-- Random fill: fixing a `P`-normal `y` along τ and filling the other positions with
independent `P`-letters gives a `P`-normal sequence almost surely. -/
def RandomFillStatement : Prop :=
  ∀ {b : ℕ} (P : LetterDistribution b) [IsProbabilityMeasure (letterMeasure P)]
    (τ : ℕ → ℕ), StrictMono τ → HasLinearGrowth τ → ConditionFour τ →
    ∀ y : ℕ → Fin b, IsWeightedNormal P y →
      ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ => letterMeasure P),
        IsWeightedNormal P (randomFill τ y z)

end Kamae1973
end Agafonov
