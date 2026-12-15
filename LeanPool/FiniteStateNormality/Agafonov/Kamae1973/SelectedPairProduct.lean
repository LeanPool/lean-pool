/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SelectedPairMarginals
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.ZeroEntropyDisjoint

/-!
# Product structure of selected-letter and capped-gap profiles

A selected-pair limit profile has the Bernoulli law as its first marginal and,
after restriction to an infinite subset, an actual capped-gap profile as its
second marginal.  The capped-gap profile has entropy rate zero, so finite-block
disjointness identifies every joint law with the product law.  This is the
selected-clock disjointness step in Kamae (1973), statement (4.9), pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open scoped BigOperators

noncomputable section

/-- Every selected-clock limit profile is the product of the Bernoulli letter
law and an actual zero-entropy capped-gap limit profile.  The retained infinite
subset and profile witness are the data used after Kamae (1973), statement
(4.9), pp. 142–147. -/
theorem selectedPair_limit_product
    {b : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (hgrowth : HasLinearGrowth τ) (hcd : ConditionFour τ)
    {q : ℕ} (hq : 0 < q) (y : ℕ → Fin b)
    (hy : IsWeightedNormal P y)
    {S : Set ℕ} {ν : BlockFamily (Fin b × Fin (q + 1))}
    (hν : IsLimitProfile (selectedPair τ q y) S ν) :
    ∃ S' : Set ℕ, S' ⊆ S ∧ S'.Infinite ∧
      ∃ μ : BlockFamily (Fin (q + 1)),
        IsLimitProfile (cappedGap τ q) S' μ ∧
        μ.entropyRate = 0 ∧
        ∀ n : ℕ, ν.law n = BlockFamily.prod P μ n := by
  obtain ⟨S', hsub, hinfinite, μ, hμ, hsnd⟩ :=
    selectedPair_profile_snd τ q y hν
  have hfst :
      ∀ n : ℕ, ν.fst n = fun w : Fin n → Fin b =>
        ∏ i : Fin n, P.prob (w i) :=
    selectedPair_profile_fst P τ q y hy hν
  have hzero : μ.entropyRate = 0 :=
    cappedGap_limit_entropy_zero τ hτ hgrowth hcd hq hμ
  have hproduct :
      ∀ n : ℕ, ν.law n = BlockFamily.prod P μ n :=
    zeroEntropy_disjoint P μ ν hfst hsnd hzero
  exact ⟨S', hsub, hinfinite, μ, hμ, hzero, hproduct⟩

end

end Agafonov.Kamae1973
