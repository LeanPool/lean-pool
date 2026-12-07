/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.ADSDBoundaryGamblerCode
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Data.Sigma.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Countable bounded codes for the ADSD boundary counterexample

This file completes Module II, gap 4, of the P06 boundary-counterexample
design. It encodes each finite supported-face transition table and rational
wager table together with a natural upper bound for the multiplier on the
zero-mass letter. The construction belongs to the setting of Huang, Lutz,
Mayordomo, and Stull, “Asymptotic divergences and strong dichotomy,”
IEEE Transactions on Information Theory (2021).
-/

@[expose] public section



namespace Agafonov

open scoped BigOperators

noncomputable section

/-- The finite data retained by a boundary code. The proposition-valued
invariants are omitted because proofs of the same proposition are equal. -/
def adsdBoundaryCodeData (C : ADSDBoundaryGamblerCode) :
    Σ n : ℕ, (Fin n → Fin 2 → Fin n) ×
      (Fin n → Fin n) × (Fin n → Fin 2 → ℚ) × ℕ :=
  ⟨C.states, (C.step, (C.thirdStep, (C.wager, C.factorBound)))⟩

/-- The finite-data encoding determines the complete code. -/
theorem adsdBoundaryCodeData_injective :
    Function.Injective adsdBoundaryCodeData := by
  intro C D h
  cases C with
  | mk states _ step thirdStep wager _ _ factorBound _ _ =>
    cases D with
    | mk states' _ step' thirdStep' wager' _ _ factorBound' _ _ =>
      change
        (⟨states, (step, (thirdStep, (wager, factorBound)))⟩ :
          Σ n : ℕ, (Fin n → Fin 2 → Fin n) ×
            (Fin n → Fin n) × (Fin n → Fin 2 → ℚ) × ℕ) =
          ⟨states', (step', (thirdStep', (wager', factorBound')))⟩ at h
      rcases Sigma.mk.inj_iff.mp h with ⟨hstates, hdata⟩
      cases hstates
      simp only [heq_eq_eq, Prod.mk.injEq] at hdata
      obtain ⟨h1, h2, h3, h4⟩ := hdata
      cases h1
      cases h2
      cases h3
      cases h4
      rfl

/-- Every finite transition/rational-wager table with a natural factor
bound belongs to a countable family. -/
instance adsdBoundaryGamblerCode_countable :
    Countable ADSDBoundaryGamblerCode := by
  let : Countable
      (Σ n : ℕ, (Fin n → Fin 2 → Fin n) ×
        (Fin n → Fin n) × (Fin n → Fin 2 → ℚ) × ℕ) := inferInstance
  exact Function.Injective.countable adsdBoundaryCodeData_injective

/-- The boundary probability of the first supported letter is at least
one half, since it is the square root of two divided by two. -/
theorem adsdBoundaryP_half_le :
    (1 : ℝ) / 2 ≤ adsdBoundaryP := by
  unfold adsdBoundaryP
  have hroot : Real.sqrt 1 ≤ Real.sqrt 2 :=
    Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)
  rw [Real.sqrt_one] at hroot
  linarith

/-- A one-state code with supported wagers (1, 0) and factor bound two. -/
def defaultADSDBoundaryGamblerCode : ADSDBoundaryGamblerCode where
  states := 1
  states_pos := by decide
  step := fun _ _ => 0
  thirdStep := fun _ => 0
  wager := fun _ a => if a.val = 0 then 1 else 0
  wager_nonneg := by
    intro _q a
    fin_cases a <;> norm_num
  wager_sum_one := by
    intro _q
    rw [Fin.sum_univ_two]
    norm_num
  factorBound := 2
  factorBound_pos := by norm_num
  support_factor_le := by
    intro _q a
    fin_cases a
    · change ((1 : ℚ) : ℝ) / adsdBoundaryP ≤ (2 : ℝ)
      apply (div_le_iff₀ adsdBoundaryP_pos).2
      norm_num
      linarith [adsdBoundaryP_half_le]
    · change ((0 : ℚ) : ℝ) / (1 - adsdBoundaryP) ≤ (2 : ℝ)
      norm_num

/-- The code space is inhabited by the explicit one-state code. -/
instance adsdBoundaryGamblerCode_nonempty :
    Nonempty ADSDBoundaryGamblerCode :=
  ⟨defaultADSDBoundaryGamblerCode⟩

/-- A surjective enumeration of all bounded finite boundary codes. -/
noncomputable def adsdBoundaryCodeEnumeration :
    ℕ → ADSDBoundaryGamblerCode :=
  Classical.choose (exists_surjective_nat ADSDBoundaryGamblerCode)

/-- Every bounded finite boundary code occurs in the enumeration. -/
theorem adsdBoundaryCodeEnumeration_surjective :
    Function.Surjective adsdBoundaryCodeEnumeration :=
  Classical.choose_spec (exists_surjective_nat ADSDBoundaryGamblerCode)

end
end Agafonov
