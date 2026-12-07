/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.EntropyIncrements
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteEntropy
public import Mathlib.Tactic.Linarith

/-!
# One-site masses of positive-entropy binary block families

Positive entropy rate forces both Boolean symbols to have nonzero one-site
mass.  This is the one-site entropy step in Kamae (1973), Theorem 3, p. 139.
-/

@[expose] public section



namespace Agafonov
namespace Kamae1973

open scoped BigOperators

/-- The one-letter word whose unique coordinate is `true`. -/
def boolTrueWord : Fin 1 → Bool :=
  fun _ => true

/-- The one-letter word whose unique coordinate is `false`. -/
def boolFalseWord : Fin 1 → Bool :=
  fun _ => false

private def boolOneWordEquiv : Bool ≃ (Fin 1 → Bool) where
  toFun b := fun _ => b
  invFun w := w 0
  left_inv b := rfl
  right_inv w := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl

private theorem binaryOneSite_mass_sum (μ : BlockFamily Bool) :
    μ.law 1 boolTrueWord + μ.law 1 boolFalseWord = 1 := by
  classical
  calc
    μ.law 1 boolTrueWord + μ.law 1 boolFalseWord =
        ∑ b : Bool, μ.law 1 (boolOneWordEquiv b) := by
      rw [Fintype.sum_bool]
      rfl
    _ = ∑ w : Fin 1 → Bool, μ.law 1 w :=
      boolOneWordEquiv.sum_comp (μ.law 1)
    _ = 1 := μ.normalized 1

private theorem binaryOneSite_blockEntropy_eq (μ : BlockFamily Bool) :
    μ.blockEntropy 1 =
      Real.negMulLog (μ.law 1 boolTrueWord) +
        Real.negMulLog (μ.law 1 boolFalseWord) := by
  classical
  unfold BlockFamily.blockEntropy finiteLawEntropy
  calc
    (∑ w : Fin 1 → Bool, Real.negMulLog (μ.law 1 w)) =
        ∑ b : Bool,
          Real.negMulLog (μ.law 1 (boolOneWordEquiv b)) := by
      exact (boolOneWordEquiv.sum_comp
        (fun w : Fin 1 → Bool => Real.negMulLog (μ.law 1 w))).symm
    _ = Real.negMulLog (μ.law 1 boolTrueWord) +
        Real.negMulLog (μ.law 1 boolFalseWord) := by
      rw [Fintype.sum_bool]
      rfl

private theorem binaryBlockEntropy_zero (μ : BlockFamily Bool) :
    μ.blockEntropy 0 = 0 := by
  classical
  have hmass (w : Fin 0 → Bool) : μ.law 0 w = 1 := by
    have hnormalized := μ.normalized 0
    rw [Fintype.sum_unique] at hnormalized
    obtain ⟨u, hu⟩ : ∃ u : Fin 0 → Bool, μ.law 0 u = 1 := ⟨_, hnormalized⟩
    rwa [Subsingleton.elim w u]
  unfold BlockFamily.blockEntropy finiteLawEntropy
  rw [Fintype.sum_unique, hmass]
  simp

private theorem oneSiteEntropy_zero_of_true_mass_zero
    (μ : BlockFamily Bool)
    (htrue : μ.law 1 boolTrueWord = 0) :
    μ.blockEntropy 1 = 0 := by
  have hsum := binaryOneSite_mass_sum μ
  have hfalse : μ.law 1 boolFalseWord = 1 := by
    linarith
  rw [binaryOneSite_blockEntropy_eq μ, htrue, hfalse]
  simp

private theorem oneSiteEntropy_zero_of_true_mass_one
    (μ : BlockFamily Bool)
    (htrue : μ.law 1 boolTrueWord = 1) :
    μ.blockEntropy 1 = 0 := by
  have hsum := binaryOneSite_mass_sum μ
  have hfalse : μ.law 1 boolFalseWord = 0 := by
    linarith
  rw [binaryOneSite_blockEntropy_eq μ, htrue, hfalse]
  simp

private theorem entropyRate_le_zero_of_oneSiteEntropy_zero
    (μ : BlockFamily Bool) (hone : μ.blockEntropy 1 = 0) :
    μ.entropyRate ≤ 0 := by
  calc
    μ.entropyRate ≤ μ.blockEntropy (0 + 1) - μ.blockEntropy 0 :=
      entropyRate_le_increment μ 0
    _ = 0 := by
      simp [hone, binaryBlockEntropy_zero μ]

/-- Positive entropy rate forces positive one-site mass on `true`.  This is
Kamae (1973), Theorem 3, p. 139, one-site entropy step. -/
theorem binary_true_mass_pos_of_entropyRate_pos
    (μ : BlockFamily Bool) (hμ : 0 < μ.entropyRate) :
    0 < μ.law 1 boolTrueWord := by
  have hnonneg : 0 ≤ μ.law 1 boolTrueWord :=
    μ.nonneg 1 boolTrueWord
  by_contra hpos
  have hzero : μ.law 1 boolTrueWord = 0 :=
    le_antisymm (le_of_not_gt hpos) hnonneg
  have hone := oneSiteEntropy_zero_of_true_mass_zero μ hzero
  have hrate := entropyRate_le_zero_of_oneSiteEntropy_zero μ hone
  exact (not_lt_of_ge hrate) hμ

/-- Positive entropy rate forces the one-site mass on `true` to be strictly
less than one.  This is Kamae (1973), Theorem 3, p. 139, one-site entropy
step. -/
theorem binary_true_mass_lt_one_of_entropyRate_pos
    (μ : BlockFamily Bool) (hμ : 0 < μ.entropyRate) :
    μ.law 1 boolTrueWord < 1 := by
  have hsum := binaryOneSite_mass_sum μ
  have hfalseNonneg : 0 ≤ μ.law 1 boolFalseWord :=
    μ.nonneg 1 boolFalseWord
  have htrueLe : μ.law 1 boolTrueWord ≤ 1 := by
    linarith
  by_contra hlt
  have htrueGe : 1 ≤ μ.law 1 boolTrueWord :=
    le_of_not_gt hlt
  have honeMass : μ.law 1 boolTrueWord = 1 :=
    le_antisymm htrueLe htrueGe
  have honeEntropy := oneSiteEntropy_zero_of_true_mass_one μ honeMass
  have hrate := entropyRate_le_zero_of_oneSiteEntropy_zero μ honeEntropy
  exact (not_lt_of_ge hrate) hμ

/-- A positive-entropy binary block family has nontrivial one-site true mass.
This is Kamae (1973), Theorem 3, p. 139, one-site entropy step. -/
theorem positiveEntropy_binary_oneMass
    (μ : BlockFamily Bool) (hμ : 0 < μ.entropyRate) :
    0 < μ.law 1 boolTrueWord ∧ μ.law 1 boolTrueWord < 1 := by
  exact ⟨binary_true_mass_pos_of_entropyRate_pos μ hμ,
    binary_true_mass_lt_one_of_entropyRate_pos μ hμ⟩

end Kamae1973
end Agafonov
