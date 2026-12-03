/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.FiniteCoordinateCheck
public import LeanPool.Freely290.CheckedWitnessBlocks
public import LeanPool.Freely290.OneOneTwoCrossTail

/-! # Finite certificates for truant-twenty-one extensions

The initial slots interleave residues twenty-one, thirty-five and forty-two
modulo forty-nine. Each slot checks an integer witness or an exact square
multiple of thirty-five or forty-two. A checked integer orthogonal subform
supplies the full infinite squarefree tail.
-/


@[expose] public section

namespace Freely290

/-- The finite indices used in the one one two cross upgrade table. -/
abbrev OneOneTwoCrossUpgradeCode :=
  Fin 19 × Fin 19 × Fin 25

/-- The one one two cross upgrade a data used in the quadratic-form certificates. -/
def oneOneTwoCrossUpgradeA (c : OneOneTwoCrossUpgradeCode) : Fin 3 → ℤ :=
  ![(c.1.val : ℤ) - 9, (c.2.1.val : ℤ) - 9, (c.2.2.val : ℤ) - 12]

/-- The one one two cross upgrade adjugate cross data used in the quadratic-form certificates. -/
def oneOneTwoCrossUpgradeAdjugateCross (c : OneOneTwoCrossUpgradeCode) : Fin 3 → ℤ :=
  ![7 * oneOneTwoCrossUpgradeA c 0,
    8 * oneOneTwoCrossUpgradeA c 1 - 2 * oneOneTwoCrossUpgradeA c 2,
    -2 * oneOneTwoCrossUpgradeA c 1 + 4 * oneOneTwoCrossUpgradeA c 2]

/-- The one one two cross upgrade delta data used in the quadratic-form certificates. -/
def oneOneTwoCrossUpgradeDelta (c : OneOneTwoCrossUpgradeCode) : ℤ :=
  588 - oneOneTwoCrossUpgradeA c 0 * oneOneTwoCrossUpgradeAdjugateCross c 0 -
      oneOneTwoCrossUpgradeA c 1 * oneOneTwoCrossUpgradeAdjugateCross c 1 -
    oneOneTwoCrossUpgradeA c 2 * oneOneTwoCrossUpgradeAdjugateCross c 2

/-- The condition checked during replay of the one one two cross upgrade certificate. -/
def OneOneTwoCrossUpgradeValid (c : OneOneTwoCrossUpgradeCode) : Prop :=
  0 < oneOneTwoCrossUpgradeDelta c

instance (c : OneOneTwoCrossUpgradeCode) : Decidable (OneOneTwoCrossUpgradeValid c) :=
  inferInstanceAs (Decidable (0 < oneOneTwoCrossUpgradeDelta c))

/-- The finite indices used in the valid one one two cross upgrade table. -/
abbrev ValidOneOneTwoCrossUpgradeCode :=
  { c : OneOneTwoCrossUpgradeCode // OneOneTwoCrossUpgradeValid c }

theorem oneOneTwoCrossUpgradeCode_card : Fintype.card OneOneTwoCrossUpgradeCode = 9025 := by
  norm_num [OneOneTwoCrossUpgradeCode, Fintype.card_prod]

private def oneOneTwoCrossUpgradeCount (first : Fin 19) : ℕ :=
  naturalCoordinateSum (fun second : Fin 19 ↦ naturalCoordinateSum (fun third : Fin 25 ↦
    if OneOneTwoCrossUpgradeValid (first, second, third) then 1 else 0))

private def oneOneTwoCrossUpgradeCounts : Fin 19 → ℕ :=
  ![13, 83, 143, 193, 243, 285, 315, 327, 345, 345, 345, 327, 315, 285, 243, 193, 143, 83, 13]

private theorem oneOneTwoCrossUpgradeCountAt00 :
    oneOneTwoCrossUpgradeCount 0 = 13 := by decide +kernel

private theorem oneOneTwoCrossUpgradeCountAt01 :
    oneOneTwoCrossUpgradeCount 1 = 83 := by decide +kernel

private theorem oneOneTwoCrossUpgradeCountAt02 :
    oneOneTwoCrossUpgradeCount 2 = 143 := by decide +kernel

private theorem oneOneTwoCrossUpgradeCountAt03 :
    oneOneTwoCrossUpgradeCount 3 = 193 := by decide +kernel

private theorem oneOneTwoCrossUpgradeCountAt04 :
    oneOneTwoCrossUpgradeCount 4 = 243 := by decide +kernel

private theorem oneOneTwoCrossUpgradeCountAt05 :
    oneOneTwoCrossUpgradeCount 5 = 285 := by decide +kernel

private theorem oneOneTwoCrossUpgradeCountAt06 :
    oneOneTwoCrossUpgradeCount 6 = 315 := by decide +kernel

private theorem oneOneTwoCrossUpgradeCountAt07 :
    oneOneTwoCrossUpgradeCount 7 = 327 := by decide +kernel

private theorem oneOneTwoCrossUpgradeCountAt08 :
    oneOneTwoCrossUpgradeCount 8 = 345 := by decide +kernel

private theorem oneOneTwoCrossUpgradeCountAt09 :
    oneOneTwoCrossUpgradeCount 9 = 345 := by decide +kernel

private theorem oneOneTwoCrossUpgradeCountAt10 :
    oneOneTwoCrossUpgradeCount 10 = 345 := by decide +kernel

private theorem oneOneTwoCrossUpgradeCountAt11 :
    oneOneTwoCrossUpgradeCount 11 = 327 := by decide +kernel

private theorem oneOneTwoCrossUpgradeCountAt12 :
    oneOneTwoCrossUpgradeCount 12 = 315 := by decide +kernel

private theorem oneOneTwoCrossUpgradeCountAt13 :
    oneOneTwoCrossUpgradeCount 13 = 285 := by decide +kernel

private theorem oneOneTwoCrossUpgradeCountAt14 :
    oneOneTwoCrossUpgradeCount 14 = 243 := by decide +kernel

private theorem oneOneTwoCrossUpgradeCountAt15 :
    oneOneTwoCrossUpgradeCount 15 = 193 := by decide +kernel

private theorem oneOneTwoCrossUpgradeCountAt16 :
    oneOneTwoCrossUpgradeCount 16 = 143 := by decide +kernel

private theorem oneOneTwoCrossUpgradeCountAt17 :
    oneOneTwoCrossUpgradeCount 17 = 83 := by decide +kernel

private theorem oneOneTwoCrossUpgradeCountAt18 :
    oneOneTwoCrossUpgradeCount 18 = 13 := by decide +kernel

private theorem oneOneTwoCrossUpgradeCounts_checked (first : Fin 19) :
    oneOneTwoCrossUpgradeCount first =
      oneOneTwoCrossUpgradeCounts first := by
  fin_cases first
  · exact oneOneTwoCrossUpgradeCountAt00
  · exact oneOneTwoCrossUpgradeCountAt01
  · exact oneOneTwoCrossUpgradeCountAt02
  · exact oneOneTwoCrossUpgradeCountAt03
  · exact oneOneTwoCrossUpgradeCountAt04
  · exact oneOneTwoCrossUpgradeCountAt05
  · exact oneOneTwoCrossUpgradeCountAt06
  · exact oneOneTwoCrossUpgradeCountAt07
  · exact oneOneTwoCrossUpgradeCountAt08
  · exact oneOneTwoCrossUpgradeCountAt09
  · exact oneOneTwoCrossUpgradeCountAt10
  · exact oneOneTwoCrossUpgradeCountAt11
  · exact oneOneTwoCrossUpgradeCountAt12
  · exact oneOneTwoCrossUpgradeCountAt13
  · exact oneOneTwoCrossUpgradeCountAt14
  · exact oneOneTwoCrossUpgradeCountAt15
  · exact oneOneTwoCrossUpgradeCountAt16
  · exact oneOneTwoCrossUpgradeCountAt17
  · exact oneOneTwoCrossUpgradeCountAt18

theorem validOneOneTwoCrossUpgradeCode_card :
    Fintype.card ValidOneOneTwoCrossUpgradeCode = 4239 := by
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, ← naturalCoordinateSum_eq_sum]
  change naturalCoordinateSum oneOneTwoCrossUpgradeCount = 4239
  have equal := funext oneOneTwoCrossUpgradeCounts_checked
  rw [equal]
  decide +kernel

/-- The integral matrix for the one one two cross upgrade computation. -/
def oneOneTwoCrossUpgradeMatrix (c : OneOneTwoCrossUpgradeCode) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, oneOneTwoCrossUpgradeA c 0], ![0, 1, 1, oneOneTwoCrossUpgradeA c 1],
    ![0, 0, 2, oneOneTwoCrossUpgradeA c 2], ![0, 0, 0, 21]]

/-- The integral quadratic form used for one one two cross upgrade form. -/
def oneOneTwoCrossUpgradeForm (c : OneOneTwoCrossUpgradeCode) :
    QuadraticForm ℤ (Fin 4 → ℤ) :=
  (oneOneTwoCrossUpgradeMatrix c).toQuadraticForm'

theorem oneOneTwoCrossUpgradeForm_apply (c : OneOneTwoCrossUpgradeCode) (x : Fin 4 → ℤ) :
    oneOneTwoCrossUpgradeForm c x =
      x 0 ^ 2 + x 1 ^ 2 + x 1 * x 2 + 2 * x 2 ^ 2 + 21 * x 3 ^ 2 +
            oneOneTwoCrossUpgradeA c 0 * x 0 * x 3 +
          oneOneTwoCrossUpgradeA c 1 * x 1 * x 3 +
        oneOneTwoCrossUpgradeA c 2 * x 2 * x 3 :=
  by
  rw [oneOneTwoCrossUpgradeForm, ← matrixValue_eq_form]
  simp [matrixValue, oneOneTwoCrossUpgradeMatrix, Fin.sum_univ_succ, pow_two]
  ring

theorem oneOneTwoCrossUpgrade_represents_of_seed {c : OneOneTwoCrossUpgradeCode} {n : ℕ}
    (h : Represents oneOneTwoCross n) : Represents (oneOneTwoCrossUpgradeForm c) n :=
  by
  obtain ⟨x, hx⟩ := h
  refine ⟨![x 0, x 1, x 2, 0], ?_⟩
  rw [oneOneTwoCrossUpgradeForm_apply]
  simpa [oneOneTwoCross_apply] using hx

/-- The orthogonal-tail input or witness data for one one two cross upgrade orthogonal step. -/
def oneOneTwoCrossUpgradeOrthogonalStep (c : OneOneTwoCrossUpgradeCode) : ℕ :=
  Nat.lcm (14 / Nat.gcd 14 (oneOneTwoCrossUpgradeAdjugateCross c 0).natAbs)
    (Nat.lcm (14 / Nat.gcd 14 (oneOneTwoCrossUpgradeAdjugateCross c 1).natAbs)
      (14 / Nat.gcd 14 (oneOneTwoCrossUpgradeAdjugateCross c 2).natAbs))

/-- The one one two cross upgrade tail coefficient data used in the quadratic-form certificates.
-/
def oneOneTwoCrossUpgradeTailCoefficient (c : OneOneTwoCrossUpgradeCode) : ℕ :=
  (oneOneTwoCrossUpgradeDelta c * (oneOneTwoCrossUpgradeOrthogonalStep c : ℤ) ^ 2 /
      28).toNat

/-- The orthogonal-tail input or witness data for one one two cross upgrade orthogonal change. -/
def oneOneTwoCrossUpgradeOrthogonalChange (c : OneOneTwoCrossUpgradeCode) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0,
      -((oneOneTwoCrossUpgradeOrthogonalStep c : ℤ) *
            oneOneTwoCrossUpgradeAdjugateCross c 0) /
        14],
    ![0, 1, 0,
      -((oneOneTwoCrossUpgradeOrthogonalStep c : ℤ) *
            oneOneTwoCrossUpgradeAdjugateCross c 1) /
        14],
    ![0, 0, 1,
      -((oneOneTwoCrossUpgradeOrthogonalStep c : ℤ) *
            oneOneTwoCrossUpgradeAdjugateCross c 2) /
        14],
    ![0, 0, 0, (oneOneTwoCrossUpgradeOrthogonalStep c : ℤ)]]

/-- The condition checked during replay of the one one two cross upgrade tail certificate. -/
def oneOneTwoCrossUpgradeTailCheck (c : OneOneTwoCrossUpgradeCode) : Bool :=
  decide
    (0 < oneOneTwoCrossUpgradeTailCoefficient c ∧
      ¬49 ∣ oneOneTwoCrossUpgradeTailCoefficient c ∧
        oneOneTwoCrossUpgradeTailCoefficient c ≤ 4039 ∧
          matrixSubformCheck (oneOneTwoCrossUpgradeMatrix c)
              (oneOneTwoCrossPlusMatrix (oneOneTwoCrossUpgradeTailCoefficient c))
              (oneOneTwoCrossUpgradeOrthogonalChange c) =
            true)

/-- The supplied integer witnesses for one one two cross upgrade. -/
abbrev OneOneTwoCrossUpgradeWitness :=
  (Fin 4 → ℤ) × ℕ

/-- The one one two cross upgrade initial bound used to set the finite verification range. -/
def oneOneTwoCrossUpgradeInitialBound (c : OneOneTwoCrossUpgradeCode) : ℕ :=
  oneOneTwoCrossTailBound (oneOneTwoCrossUpgradeTailCoefficient c)

/-- The one one two cross upgrade test value data used in the quadratic-form certificates. -/
def oneOneTwoCrossUpgradeTestValue (k : ℕ) : ℕ :=
  49 * (k / 3) + if k % 3 = 0 then 21 else if k % 3 = 1 then 35 else 42

theorem oneOneTwoCrossUpgradeTestValue_first (k : ℕ) :
    oneOneTwoCrossUpgradeTestValue (3 * k) = 49 * k + 21 :=
  by
  unfold oneOneTwoCrossUpgradeTestValue
  split_ifs <;> omega

theorem oneOneTwoCrossUpgradeTestValue_second (k : ℕ) :
    oneOneTwoCrossUpgradeTestValue (3 * k + 1) = 49 * k + 35 :=
  by
  unfold oneOneTwoCrossUpgradeTestValue
  split_ifs <;> omega

theorem oneOneTwoCrossUpgradeTestValue_third (k : ℕ) :
    oneOneTwoCrossUpgradeTestValue (3 * k + 2) = 49 * k + 42 :=
  by
  unfold oneOneTwoCrossUpgradeTestValue
  split_ifs <;> omega

/-- The one one two cross upgrade block count used to set the finite verification range. -/
def oneOneTwoCrossUpgradeBlockCount (c : OneOneTwoCrossUpgradeCode) : ℕ :=
  (3 * (oneOneTwoCrossUpgradeInitialBound c / 49) + 2) / 32 + 1

/-- The condition checked during replay of the one one two cross upgrade block certificate. -/
def oneOneTwoCrossUpgradeBlockCheck (c : OneOneTwoCrossUpgradeCode) (b : ℕ)
    (w : Fin 32 → OneOneTwoCrossUpgradeWitness) : Bool :=
  coordinateAllDecision fun r : Fin 32 ↦
    decide (oneOneTwoCrossUpgradeTestValue (32 * b + r.val) ≤
          oneOneTwoCrossUpgradeInitialBound c →
        matrixValueForReplay (oneOneTwoCrossUpgradeMatrix c) (w r).1 =
            (oneOneTwoCrossUpgradeTestValue (32 * b + r.val) : ℤ) ∨
          oneOneTwoCrossUpgradeTestValue (32 * b + r.val) = 35 * (w r).2 ^ 2 ∨
            oneOneTwoCrossUpgradeTestValue (32 * b + r.val) = 42 * (w r).2 ^ 2)

theorem oneOneTwoCrossUpgradeBlockCheck_sound {c : OneOneTwoCrossUpgradeCode} {b : ℕ}
    {w : Fin 32 → OneOneTwoCrossUpgradeWitness}
    (h : oneOneTwoCrossUpgradeBlockCheck c b w = true) :
    ∀ r : Fin 32,
      oneOneTwoCrossUpgradeTestValue (32 * b + r.val) ≤
          oneOneTwoCrossUpgradeInitialBound c →
        matrixValue (oneOneTwoCrossUpgradeMatrix c) (w r).1 =
            (oneOneTwoCrossUpgradeTestValue (32 * b + r.val) : ℤ) ∨
          oneOneTwoCrossUpgradeTestValue (32 * b + r.val) = 35 * (w r).2 ^ 2 ∨
            oneOneTwoCrossUpgradeTestValue (32 * b + r.val) = 42 * (w r).2 ^ 2 :=
  by
  have hw := of_coordinateAllDecision_eq_true h
  simpa only [matrixValueForReplay_eq_value] using hw

/-- The data used to verify one one two cross upgrade certificate. -/
abbrev OneOneTwoCrossUpgradeCertificate :=
  CheckedWitnessBlocks OneOneTwoCrossUpgradeCode
    (Fin 32 → OneOneTwoCrossUpgradeWitness) OneOneTwoCrossUpgradeValid
    oneOneTwoCrossUpgradeTailCheck oneOneTwoCrossUpgradeBlockCount
    oneOneTwoCrossUpgradeBlockCheck

theorem OneOneTwoCrossUpgradeCertificate.represents_squarefree_or_critical_square
    (C : OneOneTwoCrossUpgradeCertificate) {n : ℕ} (_hn : 0 < n) (hs : Squarefree n) :
    Represents (oneOneTwoCrossUpgradeForm C.code) n ∨
      (∃ d : ℕ, n = 35 * d ^ 2) ∨ ∃ d : ℕ, n = 42 * d ^ 2 :=
  by
  by_cases hle : n ≤ oneOneTwoCrossUpgradeInitialBound C.code
  · by_cases hbad : n % 49 = 21 ∨ n % 49 = 35 ∨ n % 49 = 42
    · have hind : ∃ k : ℕ, k ≤ 3 * (n / 49) + 2 ∧ oneOneTwoCrossUpgradeTestValue k = n :=
        by
        rcases hbad with h21 | h35 | h42
        · refine ⟨3 * (n / 49), by omega, ?_⟩
          rw [oneOneTwoCrossUpgradeTestValue_first]
          omega
        · refine ⟨3 * (n / 49) + 1, by omega, ?_⟩
          rw [oneOneTwoCrossUpgradeTestValue_second]
          omega
        · refine ⟨3 * (n / 49) + 2, by omega, ?_⟩
          rw [oneOneTwoCrossUpgradeTestValue_third]
          omega
      obtain ⟨k, hk, hkn⟩ := hind
      let b : Fin (oneOneTwoCrossUpgradeBlockCount C.code) :=
        ⟨k / 32, by dsimp [oneOneTwoCrossUpgradeBlockCount]; omega⟩
      let r : Fin 32 := ⟨k % 32, Nat.mod_lt _ (by decide)⟩
      have heq : oneOneTwoCrossUpgradeTestValue (32 * b.val + r.val) = n :=
        by
        have he : 32 * b.val + r.val = k := by dsimp [b, r]; omega
        rw [he, hkn]
      have hw := oneOneTwoCrossUpgradeBlockCheck_sound (C.checked b)
      rcases hw r (by omega) with hval | h35 | h42
      · left
        refine
          ⟨(C.witnesses b r).1,
            (matrixValue_eq_form (oneOneTwoCrossUpgradeMatrix C.code)
                  (C.witnesses b r).1).symm.trans
              ?_⟩
        simpa only [heq] using hval
      · exact Or.inr (Or.inl ⟨(C.witnesses b r).2, by simpa only [heq] using h35⟩)
      · exact Or.inr (Or.inr ⟨(C.witnesses b r).2, by simpa only [heq] using h42⟩)
    · exact
        Or.inl
          (oneOneTwoCrossUpgrade_represents_of_seed
            (squarefree_oneOneTwoCross_of_mod_fortyNine_good hs (by tauto) (by tauto)
              (by tauto)))
  · have hc := C.tail_checked
    unfold oneOneTwoCrossUpgradeTailCheck at hc
    have h := of_decide_eq_true hc
    left
    apply matrixSubformCheck_represents h.2.2.2
    rw [oneOneTwoCrossPlusMatrix_form_eq]
    exact
      oneOneTwoCrossPlus_represents_squarefree_tail h.1 h.2.1 hs
        (by
          change oneOneTwoCrossUpgradeInitialBound C.code < n
          omega)

end Freely290
