/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.FiniteCoordinateCheck
public import LeanPool.Freely290.CheckedWitnessBlocks
public import LeanPool.Freely290.ThreeSquaresTail

/-! # Universal positive truant-seven extensions of the three-square seed

There are 619 positive raw codes in the stated finite coefficient box.
Signed permutations cover them by 31 representatives. Each representative
has a checked `diag(1,1,1,m)` subform and checked finite initial witnesses;
the three-square tail theorem then proves its full universality.
-/


@[expose] public section

namespace Freely290

/-- The finite indices used in the three squares upgrade table. -/
abbrev ThreeSquaresUpgradeCode :=
  Fin 11 × Fin 11 × Fin 11

/-- The three squares upgrade a data used in the quadratic-form certificates. -/
def threeSquaresUpgradeA (c : ThreeSquaresUpgradeCode) : Fin 3 → ℤ :=
  ![(c.1.val : ℤ) - 5, (c.2.1.val : ℤ) - 5, (c.2.2.val : ℤ) - 5]

/-- The three squares upgrade delta data used in the quadratic-form certificates. -/
def threeSquaresUpgradeDelta (c : ThreeSquaresUpgradeCode) : ℤ :=
  28 -
    (threeSquaresUpgradeA c 0 ^ 2 + threeSquaresUpgradeA c 1 ^ 2 +
      threeSquaresUpgradeA c 2 ^ 2)

/-- The condition checked during replay of the three squares upgrade certificate. -/
def ThreeSquaresUpgradeValid (c : ThreeSquaresUpgradeCode) : Prop :=
  0 < threeSquaresUpgradeDelta c

instance (c : ThreeSquaresUpgradeCode) : Decidable (ThreeSquaresUpgradeValid c) :=
  inferInstanceAs (Decidable (0 < threeSquaresUpgradeDelta c))

/-- The finite indices used in the valid three squares upgrade table. -/
abbrev ValidThreeSquaresUpgradeCode :=
  { c : ThreeSquaresUpgradeCode // ThreeSquaresUpgradeValid c }

theorem threeSquaresUpgradeCode_card : Fintype.card ThreeSquaresUpgradeCode = 1331 := by
  norm_num [ThreeSquaresUpgradeCode, Fintype.card_prod]

theorem validThreeSquaresUpgradeCode_card :
    Fintype.card ValidThreeSquaresUpgradeCode = 619 := by
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  decide +kernel

/-- The integral matrix for the three squares upgrade computation. -/
def threeSquaresUpgradeMatrix (c : ThreeSquaresUpgradeCode) : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, threeSquaresUpgradeA c 0], ![0, 1, 0, threeSquaresUpgradeA c 1],
    ![0, 0, 1, threeSquaresUpgradeA c 2], ![0, 0, 0, 7]]

/-- The integral quadratic form used for three squares upgrade form. -/
def threeSquaresUpgradeForm (c : ThreeSquaresUpgradeCode) : QuadraticForm ℤ (Fin 4 → ℤ) :=
  (threeSquaresUpgradeMatrix c).toQuadraticForm'

theorem threeSquaresUpgradeForm_apply (c : ThreeSquaresUpgradeCode) (u : Fin 4 → ℤ) :
    threeSquaresUpgradeForm c u =
      u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + 7 * u 3 ^ 2 + threeSquaresUpgradeA c 0 * u 0 * u 3 +
          threeSquaresUpgradeA c 1 * u 1 * u 3 +
        threeSquaresUpgradeA c 2 * u 2 * u 3 :=
  by
  rw [threeSquaresUpgradeForm, ← matrixValue_eq_form]
  simp [matrixValue, threeSquaresUpgradeMatrix, Fin.sum_univ_succ, pow_two]
  ring

/-- The proposition expressing three squares upgrade even for the 290 theorem. -/
def ThreeSquaresUpgradeEven (c : ThreeSquaresUpgradeCode) : Prop :=
  ∀ i : Fin 3, threeSquaresUpgradeA c i % 2 = 0

instance (c : ThreeSquaresUpgradeCode) : Decidable (ThreeSquaresUpgradeEven c) :=
  inferInstanceAs (Decidable (∀ i : Fin 3, threeSquaresUpgradeA c i % 2 = 0))

/-- Use a primitive fourth column when all three cross coefficients are even. -/
def threeSquaresUpgradeTailCoefficient (c : ThreeSquaresUpgradeCode) : ℕ :=
  if ThreeSquaresUpgradeEven c then (threeSquaresUpgradeDelta c / 4).toNat
  else (threeSquaresUpgradeDelta c).toNat

/-- The orthogonal-tail input or witness data for three squares upgrade orthogonal change. -/
def threeSquaresUpgradeOrthogonalChange (c : ThreeSquaresUpgradeCode) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0,
      if ThreeSquaresUpgradeEven c then -(threeSquaresUpgradeA c 0) / 2
      else -(threeSquaresUpgradeA c 0)],
    ![0, 1, 0,
      if ThreeSquaresUpgradeEven c then -(threeSquaresUpgradeA c 1) / 2
      else -(threeSquaresUpgradeA c 1)],
    ![0, 0, 1,
      if ThreeSquaresUpgradeEven c then -(threeSquaresUpgradeA c 2) / 2
      else -(threeSquaresUpgradeA c 2)],
    ![0, 0, 0, if ThreeSquaresUpgradeEven c then 1 else 2]]

/-- All required positivity, divisibility and coefficient identities are finite checks. -/
theorem threeSquaresUpgrade_tail_checked :
    ∀ c : ThreeSquaresUpgradeCode,
      ThreeSquaresUpgradeValid c →
        0 < threeSquaresUpgradeTailCoefficient c ∧
          threeSquaresUpgradeTailCoefficient c ≤ 28 ∧
            ¬8 ∣ threeSquaresUpgradeTailCoefficient c ∧
              matrixSubformCheck (threeSquaresUpgradeMatrix c)
                  (threeSquaresPlusMatrix (threeSquaresUpgradeTailCoefficient c))
                  (threeSquaresUpgradeOrthogonalChange c) =
                true :=
  by
  rintro ⟨first, second, third⟩
  fin_cases first <;> revert second third <;> decide +kernel

/-- An explicit finite positive-witness checker; no search or global bound is needed. -/
def threeSquaresUpgradeWitnessCheck (c : ThreeSquaresUpgradeCode)
    (w : Fin (4 * threeSquaresUpgradeTailCoefficient c + 1) → (Fin 4 → ℤ)) : Bool :=
  coordinateAllDecision fun n : Fin (4 * threeSquaresUpgradeTailCoefficient c + 1) ↦
    decide (matrixValueForReplay (threeSquaresUpgradeMatrix c) (w n) = (n.val : ℤ))

theorem threeSquaresUpgradeWitnessCheck_sound {c : ThreeSquaresUpgradeCode}
    {w : Fin (4 * threeSquaresUpgradeTailCoefficient c + 1) → (Fin 4 → ℤ)}
    (h : threeSquaresUpgradeWitnessCheck c w = true) :
    Checks (threeSquaresUpgradeForm c)
      (squarefreeTests (4 * threeSquaresUpgradeTailCoefficient c)) :=
  by
  have hw :
    ∀ n : Fin (4 * threeSquaresUpgradeTailCoefficient c + 1),
      matrixValue (threeSquaresUpgradeMatrix c) (w n) = (n.val : ℤ) :=
    by
      have checked := of_coordinateAllDecision_eq_true h
      simpa only [matrixValueForReplay_eq_value] using checked
  intro n hn
  obtain ⟨hmem, _⟩ := Finset.mem_filter.mp hn
  have hle := (Finset.mem_Icc.mp hmem).2
  let j : Fin (4 * threeSquaresUpgradeTailCoefficient c + 1) := ⟨n, by omega⟩
  exact ⟨w j, (matrixValue_eq_form (threeSquaresUpgradeMatrix c) (w j)).symm.trans (hw j)⟩

/-- The data used to verify three squares upgrade certificate. -/
abbrev ThreeSquaresUpgradeCertificate :=
  CheckedWitnessVector ThreeSquaresUpgradeCode (Fin 4 → ℤ)
    ThreeSquaresUpgradeValid
    (fun code => 4 * threeSquaresUpgradeTailCoefficient code + 1) threeSquaresUpgradeWitnessCheck

theorem ThreeSquaresUpgradeCertificate.universal (C : ThreeSquaresUpgradeCertificate) :
    Universal (threeSquaresUpgradeForm C.code) :=
  by
  have h := threeSquaresUpgrade_tail_checked C.code C.valid
  exact
    universal_of_threeSquaresPlus_matrix_subform h.1 h.2.2.1 h.2.2.2
      (threeSquaresUpgradeWitnessCheck_sound C.checked)

-- BEGIN GENERATED CERTIFICATES
/-- Escalation code for representative 00. -/
def threeSquaresUpgradeRepresentative00Code : ThreeSquaresUpgradeCode :=
  (5, 5, 5)

/-- Finite witness vectors for representative 00. -/
def threeSquaresUpgradeRepresentative00Witnesses : Fin 29 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0],
    ![0, 1, 2, 0], ![1, 1, 2, 0], ![0, 0, 0, 1], ![0, 2, 2, 0], ![0, 0, 3, 0],
    ![0, 1, 3, 0], ![1, 1, 3, 0], ![2, 2, 2, 0], ![0, 2, 3, 0], ![1, 2, 3, 0],
    ![0, 2, 2, 1], ![0, 0, 4, 0], ![0, 1, 4, 0], ![0, 3, 3, 0], ![1, 3, 3, 0],
    ![0, 2, 4, 0], ![1, 2, 4, 0], ![2, 3, 3, 0], ![0, 0, 4, 1], ![2, 2, 4, 0],
    ![0, 0, 5, 0], ![0, 1, 5, 0], ![1, 1, 5, 0], ![1, 2, 4, 1]]

theorem threeSquaresUpgradeRepresentative00_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative00Code
        threeSquaresUpgradeRepresentative00Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 00. -/
def threeSquaresUpgradeRepresentative00 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative00Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative00Witnesses
  checked := threeSquaresUpgradeRepresentative00_checked

/-- Escalation code for representative 01. -/
def threeSquaresUpgradeRepresentative01Code : ThreeSquaresUpgradeCode :=
  (5, 5, 6)

/-- Finite witness vectors for representative 01. -/
def threeSquaresUpgradeRepresentative01Witnesses : Fin 109 → (Fin 4 → ℤ) :=
  Fin.append
    (Fin.append
      (Fin.append
        (![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0],
          ![0, 1, 2, 0], ![1, 1, 2, 0], ![0, 0, 0, 1], ![0, 2, 2, 0], ![0, 0, 3, 0], ![0, 1, 3, 0],
          ![1, 1, 3, 0], ![2, 2, 2, 0]])
        (![![0, 2, 3, 0], ![1, 2, 3, 0], ![1, 1, 2, 1], ![0, 0, 4, 0], ![0, 1, 4, 0],
          ![0, 3, 3, 0], ![1, 3, 3, 0], ![0, 2, 4, 0], ![1, 2, 4, 0], ![2, 3, 3, 0], ![0, 2, 3, 1],
          ![2, 2, 4, 0], ![0, 0, 5, 0], ![0, 1, 5, 0]]))
      (Fin.append
        (![![1, 1, 5, 0], ![0, 1, 4, 1], ![0, 2, 5, 0], ![1, 2, 5, 0], ![0, 2, 4, 1],
          ![0, 4, 4, 0], ![1, 4, 4, 0], ![0, 3, 5, 0], ![1, 3, 5, 0], ![0, 0, 6, 0], ![0, 1, 6, 0],
          ![1, 1, 6, 0], ![1, 1, 5, 1]])
        (![![0, 2, 6, 0], ![0, 4, 5, 0], ![1, 4, 5, 0], ![3, 3, 5, 0], ![2, 2, 6, 0],
          ![0, 3, 6, 0], ![1, 3, 6, 0], ![1, 3, 5, 1], ![4, 4, 4, 0], ![0, 0, 7, 0], ![0, 1, 7, 0],
          ![1, 1, 7, 0], ![0, 4, 6, 0], ![0, 2, 7, 0]])))
    (Fin.append
      (Fin.append
        (![![1, 2, 7, 0], ![0, 6, 3, 1], ![2, 4, 6, 0], ![2, 2, 7, 0], ![0, 3, 7, 0],
          ![1, 3, 7, 0], ![2, 7, 0, 1], ![0, 5, 6, 0], ![1, 5, 6, 0], ![0, 0, 7, 1], ![0, 0, 8, 0],
          ![0, 1, 8, 0], ![1, 1, 8, 0]])
        (![![3, 3, 7, 0], ![0, 2, 8, 0], ![1, 2, 8, 0], ![3, 5, 6, 0], ![0, 8, 0, 1],
          ![0, 6, 6, 0], ![0, 3, 8, 0], ![0, 5, 7, 0], ![1, 5, 7, 0], ![2, 6, 6, 0], ![2, 3, 8, 0],
          ![2, 5, 7, 0], ![0, 0, 8, 1], ![0, 4, 8, 0]]))
      (Fin.append
        (![![0, 0, 9, 0], ![0, 1, 9, 0], ![1, 1, 9, 0], ![2, 4, 8, 0], ![0, 2, 9, 0],
          ![1, 2, 9, 0], ![1, 7, 5, 1], ![4, 6, 6, 0], ![0, 5, 8, 0], ![0, 3, 9, 0], ![1, 3, 9, 0],
          ![1, 8, 4, 1], ![2, 5, 8, 0], ![2, 3, 9, 0]])
        (![![0, 4, 8, 1], ![4, 4, 8, 0], ![0, 4, 9, 0], ![0, 7, 7, 0], ![1, 7, 7, 0],
          ![0, 0, 10, 0], ![0, 1, 10, 0], ![1, 1, 10, 0], ![2, 6, 7, 1], ![0, 2, 10, 0],
          ![1, 2, 10, 0], ![0, 5, 9, 0], ![1, 5, 9, 0], ![2, 2, 10, 0]])))

theorem threeSquaresUpgradeRepresentative01_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative01Code
        threeSquaresUpgradeRepresentative01Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 01. -/
def threeSquaresUpgradeRepresentative01 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative01Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative01Witnesses
  checked := threeSquaresUpgradeRepresentative01_checked

/-- Escalation code for representative 02. -/
def threeSquaresUpgradeRepresentative02Code : ThreeSquaresUpgradeCode :=
  (5, 5, 7)

/-- Finite witness vectors for representative 02. -/
def threeSquaresUpgradeRepresentative02Witnesses : Fin 25 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0],
    ![0, 1, 2, 0], ![1, 1, 2, 0], ![0, 0, 0, 1], ![0, 2, 2, 0], ![0, 0, 3, 0],
    ![0, 1, 3, 0], ![1, 1, 3, 0], ![2, 2, 2, 0], ![0, 2, 3, 0], ![1, 2, 3, 0],
    ![0, 0, 2, 1], ![0, 0, 4, 0], ![0, 1, 4, 0], ![0, 3, 3, 0], ![1, 3, 3, 0],
    ![0, 2, 4, 0], ![1, 2, 4, 0], ![2, 3, 3, 0], ![0, 1, 3, 1], ![2, 2, 4, 0]]

theorem threeSquaresUpgradeRepresentative02_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative02Code
        threeSquaresUpgradeRepresentative02Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 02. -/
def threeSquaresUpgradeRepresentative02 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative02Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative02Witnesses
  checked := threeSquaresUpgradeRepresentative02_checked

/-- Escalation code for representative 03. -/
def threeSquaresUpgradeRepresentative03Code : ThreeSquaresUpgradeCode :=
  (5, 5, 8)

/-- Finite witness vectors for representative 03. -/
def threeSquaresUpgradeRepresentative03Witnesses : Fin 77 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0],
    ![0, 1, 2, 0], ![1, 1, 2, 0], ![0, 0, 0, 1], ![0, 2, 2, 0], ![0, 0, 3, 0],
    ![0, 1, 3, 0], ![1, 1, 3, 0], ![2, 2, 2, 0], ![0, 2, 3, 0], ![1, 2, 3, 0],
    ![0, 2, 1, 1], ![0, 0, 4, 0], ![0, 1, 4, 0], ![0, 3, 3, 0], ![1, 3, 3, 0],
    ![0, 2, 4, 0], ![1, 2, 4, 0], ![2, 3, 3, 0], ![0, 4, 0, 1], ![2, 2, 4, 0],
    ![0, 0, 5, 0], ![0, 1, 5, 0], ![1, 1, 5, 0], ![1, 4, 1, 1], ![0, 2, 5, 0],
    ![1, 2, 5, 0], ![1, 5, -1, 1], ![0, 4, 4, 0], ![1, 4, 4, 0], ![0, 3, 5, 0],
    ![1, 3, 5, 0], ![0, 0, 6, 0], ![0, 1, 6, 0], ![1, 1, 6, 0], ![0, 2, 4, 1],
    ![0, 2, 6, 0], ![0, 4, 5, 0], ![1, 4, 5, 0], ![3, 3, 5, 0], ![2, 2, 6, 0],
    ![0, 3, 6, 0], ![1, 3, 6, 0], ![0, 0, 5, 1], ![4, 4, 4, 0], ![0, 0, 7, 0],
    ![0, 1, 7, 0], ![1, 1, 7, 0], ![0, 4, 6, 0], ![0, 2, 7, 0], ![1, 2, 7, 0],
    ![1, 7, -1, 1], ![2, 4, 6, 0], ![2, 2, 7, 0], ![0, 3, 7, 0], ![1, 3, 7, 0],
    ![0, 5, 4, 1], ![0, 5, 6, 0], ![1, 5, 6, 0], ![0, 4, 5, 1], ![0, 0, 8, 0],
    ![0, 1, 8, 0], ![1, 1, 8, 0], ![3, 3, 7, 0], ![0, 2, 8, 0], ![1, 2, 8, 0],
    ![3, 5, 6, 0], ![0, 6, 4, 1], ![0, 6, 6, 0], ![0, 3, 8, 0], ![0, 5, 7, 0],
    ![1, 5, 7, 0], ![2, 6, 6, 0]]

theorem threeSquaresUpgradeRepresentative03_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative03Code
        threeSquaresUpgradeRepresentative03Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 03. -/
def threeSquaresUpgradeRepresentative03 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative03Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative03Witnesses
  checked := threeSquaresUpgradeRepresentative03_checked

/-- Escalation code for representative 04. -/
def threeSquaresUpgradeRepresentative04Code : ThreeSquaresUpgradeCode :=
  (5, 5, 9)

/-- Finite witness vectors for representative 04. -/
def threeSquaresUpgradeRepresentative04Witnesses : Fin 13 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0],
    ![0, 1, 2, 0], ![1, 1, 2, 0], ![0, 0, 0, 1], ![0, 2, 2, 0], ![0, 0, 3, 0],
    ![0, 1, 3, 0], ![1, 1, 3, 0], ![2, 2, 2, 0]]

theorem threeSquaresUpgradeRepresentative04_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative04Code
        threeSquaresUpgradeRepresentative04Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 04. -/
def threeSquaresUpgradeRepresentative04 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative04Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative04Witnesses
  checked := threeSquaresUpgradeRepresentative04_checked

/-- Escalation code for representative 05. -/
def threeSquaresUpgradeRepresentative05Code : ThreeSquaresUpgradeCode :=
  (5, 5, 10)

/-- Finite witness vectors for representative 05. -/
def threeSquaresUpgradeRepresentative05Witnesses : Fin 13 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0],
    ![0, 1, 2, 0], ![1, 1, 2, 0], ![0, 0, 0, 1], ![0, 2, 2, 0], ![0, 0, 3, 0],
    ![0, 1, 3, 0], ![1, 1, 3, 0], ![2, 2, 2, 0]]

theorem threeSquaresUpgradeRepresentative05_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative05Code
        threeSquaresUpgradeRepresentative05Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 05. -/
def threeSquaresUpgradeRepresentative05 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative05Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative05Witnesses
  checked := threeSquaresUpgradeRepresentative05_checked

/-- Escalation code for representative 06. -/
def threeSquaresUpgradeRepresentative06Code : ThreeSquaresUpgradeCode :=
  (5, 6, 6)

/-- Finite witness vectors for representative 06. -/
def threeSquaresUpgradeRepresentative06Witnesses : Fin 105 → (Fin 4 → ℤ) :=
  Fin.append
    (Fin.append
      (Fin.append
        (![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0],
          ![0, 1, 2, 0], ![1, 1, 2, 0], ![0, 0, 0, 1], ![0, 2, 2, 0], ![0, 0, 3, 0], ![0, 1, 3, 0],
          ![1, 1, 3, 0], ![2, 2, 2, 0]])
        (![![0, 2, 3, 0], ![1, 2, 3, 0], ![0, 1, 2, 1], ![0, 0, 4, 0], ![0, 1, 4, 0],
          ![0, 3, 3, 0], ![1, 3, 3, 0], ![0, 2, 4, 0], ![1, 2, 4, 0], ![2, 3, 3, 0], ![2, 0, 3, 1],
          ![2, 2, 4, 0], ![0, 0, 5, 0]]))
      (Fin.append
        (![![0, 1, 5, 0], ![1, 1, 5, 0], ![1, 0, 4, 1], ![0, 2, 5, 0], ![1, 2, 5, 0],
          ![0, 3, 3, 1], ![0, 4, 4, 0], ![1, 4, 4, 0], ![0, 3, 5, 0], ![1, 3, 5, 0], ![0, 0, 6, 0],
          ![0, 1, 6, 0], ![1, 1, 6, 0]])
        (![![0, 1, 5, 1], ![0, 2, 6, 0], ![0, 4, 5, 0], ![1, 4, 5, 0], ![3, 3, 5, 0],
          ![2, 2, 6, 0], ![0, 3, 6, 0], ![1, 3, 6, 0], ![0, 4, 4, 1], ![4, 4, 4, 0], ![0, 0, 7, 0],
          ![0, 1, 7, 0], ![1, 1, 7, 0]])))
    (Fin.append
      (Fin.append
        (![![0, 4, 6, 0], ![0, 2, 7, 0], ![1, 2, 7, 0], ![0, 2, 6, 1], ![2, 4, 6, 0],
          ![2, 2, 7, 0], ![0, 3, 7, 0], ![1, 3, 7, 0], ![3, 1, 6, 1], ![0, 5, 6, 0], ![1, 5, 6, 0],
          ![0, 0, 7, 1], ![0, 0, 8, 0]])
        (![![0, 1, 8, 0], ![1, 1, 8, 0], ![3, 3, 7, 0], ![0, 2, 8, 0], ![1, 2, 8, 0],
          ![3, 5, 6, 0], ![2, 5, 5, 1], ![0, 6, 6, 0], ![0, 3, 8, 0], ![0, 5, 7, 0], ![1, 5, 7, 0],
          ![2, 6, 6, 0], ![2, 3, 8, 0]]))
      (Fin.append
        (![![2, 5, 7, 0], ![0, 0, 8, 1], ![0, 4, 8, 0], ![0, 0, 9, 0], ![0, 1, 9, 0],
          ![1, 1, 9, 0], ![2, 4, 8, 0], ![0, 2, 9, 0], ![1, 2, 9, 0], ![2, 4, 7, 1], ![4, 6, 6, 0],
          ![0, 5, 8, 0], ![0, 3, 9, 0]])
        (![![1, 3, 9, 0], ![1, 3, 8, 1], ![2, 5, 8, 0], ![2, 3, 9, 0], ![2, 3, 8, 1],
          ![4, 4, 8, 0], ![0, 4, 9, 0], ![0, 7, 7, 0], ![1, 7, 7, 0], ![0, 0, 10, 0],
          ![0, 1, 10, 0], ![1, 1, 10, 0], ![0, 2, 9, 1], ![0, 2, 10, 0]])))

theorem threeSquaresUpgradeRepresentative06_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative06Code
        threeSquaresUpgradeRepresentative06Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 06. -/
def threeSquaresUpgradeRepresentative06 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative06Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative06Witnesses
  checked := threeSquaresUpgradeRepresentative06_checked

/-- Escalation code for representative 07. -/
def threeSquaresUpgradeRepresentative07Code : ThreeSquaresUpgradeCode :=
  (5, 6, 7)

/-- Finite witness vectors for representative 07. -/
def threeSquaresUpgradeRepresentative07Witnesses : Fin 93 → (Fin 4 → ℤ) :=
  Fin.append
    (Fin.append
      (Fin.append
        (![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0],
          ![0, 1, 2, 0], ![1, 1, 2, 0], ![0, 0, 0, 1], ![0, 2, 2, 0], ![0, 0, 3, 0], ![0, 1, 3, 0]])
        (![![1, 1, 3, 0], ![2, 2, 2, 0], ![0, 2, 3, 0], ![1, 2, 3, 0], ![0, 0, 2, 1],
          ![0, 0, 4, 0], ![0, 1, 4, 0], ![0, 3, 3, 0], ![1, 3, 3, 0], ![0, 2, 4, 0], ![1, 2, 4, 0],
          ![2, 3, 3, 0]]))
      (Fin.append
        (![![1, 0, 3, 1], ![2, 2, 4, 0], ![0, 0, 5, 0], ![0, 1, 5, 0], ![1, 1, 5, 0],
          ![0, 2, 3, 1], ![0, 2, 5, 0], ![1, 2, 5, 0], ![0, 0, 4, 1], ![0, 4, 4, 0], ![1, 4, 4, 0]])
        (![![0, 3, 5, 0], ![1, 3, 5, 0], ![0, 0, 6, 0], ![0, 1, 6, 0], ![1, 1, 6, 0],
          ![2, 4, 2, 1], ![0, 2, 6, 0], ![0, 4, 5, 0], ![1, 4, 5, 0], ![3, 3, 5, 0], ![2, 2, 6, 0],
          ![0, 3, 6, 0]])))
    (Fin.append
      (Fin.append
        (![![1, 3, 6, 0], ![2, 3, 4, 1], ![4, 4, 4, 0], ![0, 0, 7, 0], ![0, 1, 7, 0],
          ![1, 1, 7, 0], ![0, 4, 6, 0], ![0, 2, 7, 0], ![1, 2, 7, 0], ![0, 0, 6, 1], ![2, 4, 6, 0]])
        (![![2, 2, 7, 0], ![0, 3, 7, 0], ![1, 3, 7, 0], ![3, 4, 4, 1], ![0, 5, 6, 0],
          ![1, 5, 6, 0], ![0, 7, 0, 1], ![0, 0, 8, 0], ![0, 1, 8, 0], ![1, 1, 8, 0], ![3, 3, 7, 0],
          ![0, 2, 8, 0]]))
      (Fin.append
        (![![1, 2, 8, 0], ![3, 5, 6, 0], ![0, 7, 2, 1], ![0, 6, 6, 0], ![0, 3, 8, 0],
          ![0, 5, 7, 0], ![1, 5, 7, 0], ![2, 6, 6, 0], ![2, 3, 8, 0], ![2, 5, 7, 0], ![0, 8, 0, 1],
          ![0, 4, 8, 0]])
        (![![0, 0, 9, 0], ![0, 1, 9, 0], ![1, 1, 9, 0], ![2, 4, 8, 0], ![0, 2, 9, 0],
          ![1, 2, 9, 0], ![0, 0, 8, 1], ![4, 6, 6, 0], ![0, 5, 8, 0], ![0, 3, 9, 0], ![1, 3, 9, 0],
          ![4, 2, 7, 1]])))

theorem threeSquaresUpgradeRepresentative07_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative07Code
        threeSquaresUpgradeRepresentative07Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 07. -/
def threeSquaresUpgradeRepresentative07 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative07Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative07Witnesses
  checked := threeSquaresUpgradeRepresentative07_checked

/-- Escalation code for representative 08. -/
def threeSquaresUpgradeRepresentative08Code : ThreeSquaresUpgradeCode :=
  (5, 6, 8)

/-- Finite witness vectors for representative 08. -/
def threeSquaresUpgradeRepresentative08Witnesses : Fin 73 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0],
    ![0, 1, 2, 0], ![1, 1, 2, 0], ![0, 0, 0, 1], ![0, 2, 2, 0], ![0, 0, 3, 0],
    ![0, 1, 3, 0], ![1, 1, 3, 0], ![2, 2, 2, 0], ![0, 2, 3, 0], ![1, 2, 3, 0],
    ![2, 0, 1, 1], ![0, 0, 4, 0], ![0, 1, 4, 0], ![0, 3, 3, 0], ![1, 3, 3, 0],
    ![0, 2, 4, 0], ![1, 2, 4, 0], ![2, 3, 3, 0], ![0, 2, 2, 1], ![2, 2, 4, 0],
    ![0, 0, 5, 0], ![0, 1, 5, 0], ![1, 1, 5, 0], ![1, 1, 3, 1], ![0, 2, 5, 0],
    ![1, 2, 5, 0], ![0, 2, 3, 1], ![0, 4, 4, 0], ![1, 4, 4, 0], ![0, 3, 5, 0],
    ![1, 3, 5, 0], ![0, 0, 6, 0], ![0, 1, 6, 0], ![1, 1, 6, 0], ![2, 0, 4, 1],
    ![0, 2, 6, 0], ![0, 4, 5, 0], ![1, 4, 5, 0], ![3, 3, 5, 0], ![2, 2, 6, 0],
    ![0, 3, 6, 0], ![1, 3, 6, 0], ![0, 0, 5, 1], ![4, 4, 4, 0], ![0, 0, 7, 0],
    ![0, 1, 7, 0], ![1, 1, 7, 0], ![0, 4, 6, 0], ![0, 2, 7, 0], ![1, 2, 7, 0],
    ![0, 4, 4, 1], ![2, 4, 6, 0], ![2, 2, 7, 0], ![0, 3, 7, 0], ![1, 3, 7, 0],
    ![1, 3, 5, 1], ![0, 5, 6, 0], ![1, 5, 6, 0], ![0, 1, 6, 1], ![0, 0, 8, 0],
    ![0, 1, 8, 0], ![1, 1, 8, 0], ![3, 3, 7, 0], ![0, 2, 8, 0], ![1, 2, 8, 0],
    ![3, 5, 6, 0], ![2, 2, 6, 1], ![0, 6, 6, 0]]

theorem threeSquaresUpgradeRepresentative08_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative08Code
        threeSquaresUpgradeRepresentative08Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 08. -/
def threeSquaresUpgradeRepresentative08 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative08Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative08Witnesses
  checked := threeSquaresUpgradeRepresentative08_checked

/-- Escalation code for representative 09. -/
def threeSquaresUpgradeRepresentative09Code : ThreeSquaresUpgradeCode :=
  (5, 6, 9)

/-- Finite witness vectors for representative 09. -/
def threeSquaresUpgradeRepresentative09Witnesses : Fin 45 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0],
    ![0, 1, 2, 0], ![1, 1, 2, 0], ![0, 0, 0, 1], ![0, 2, 2, 0], ![0, 0, 3, 0],
    ![0, 1, 3, 0], ![1, 1, 3, 0], ![2, 2, 2, 0], ![0, 2, 3, 0], ![1, 2, 3, 0],
    ![0, 3, -2, 1], ![0, 0, 4, 0], ![0, 1, 4, 0], ![0, 3, 3, 0], ![1, 3, 3, 0],
    ![0, 2, 4, 0], ![1, 2, 4, 0], ![2, 3, 3, 0], ![0, 4, -2, 1], ![2, 2, 4, 0],
    ![0, 0, 5, 0], ![0, 1, 5, 0], ![1, 1, 5, 0], ![0, 0, 3, 1], ![0, 2, 5, 0],
    ![1, 2, 5, 0], ![0, 3, 2, 1], ![0, 4, 4, 0], ![1, 4, 4, 0], ![0, 3, 5, 0],
    ![1, 3, 5, 0], ![0, 0, 6, 0], ![0, 1, 6, 0], ![1, 1, 6, 0], ![0, 0, 4, 1],
    ![0, 2, 6, 0], ![0, 4, 5, 0], ![1, 4, 5, 0], ![3, 3, 5, 0], ![2, 2, 6, 0]]

theorem threeSquaresUpgradeRepresentative09_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative09Code
        threeSquaresUpgradeRepresentative09Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 09. -/
def threeSquaresUpgradeRepresentative09 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative09Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative09Witnesses
  checked := threeSquaresUpgradeRepresentative09_checked

/-- Escalation code for representative 10. -/
def threeSquaresUpgradeRepresentative10Code : ThreeSquaresUpgradeCode :=
  (5, 6, 10)

/-- Finite witness vectors for representative 10. -/
def threeSquaresUpgradeRepresentative10Witnesses : Fin 9 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0],
    ![0, 1, 2, 0], ![1, 1, 2, 0], ![0, 0, 0, 1], ![0, 2, 2, 0]]

theorem threeSquaresUpgradeRepresentative10_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative10Code
        threeSquaresUpgradeRepresentative10Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 10. -/
def threeSquaresUpgradeRepresentative10 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative10Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative10Witnesses
  checked := threeSquaresUpgradeRepresentative10_checked

/-- Escalation code for representative 11. -/
def threeSquaresUpgradeRepresentative11Code : ThreeSquaresUpgradeCode :=
  (5, 7, 7)

/-- Finite witness vectors for representative 11. -/
def threeSquaresUpgradeRepresentative11Witnesses : Fin 21 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0],
    ![0, 1, 2, 0], ![1, 1, 2, 0], ![0, 0, 0, 1], ![0, 2, 2, 0], ![0, 0, 3, 0],
    ![0, 1, 3, 0], ![1, 1, 3, 0], ![2, 2, 2, 0], ![0, 2, 3, 0], ![1, 2, 3, 0],
    ![0, 0, 2, 1], ![0, 0, 4, 0], ![0, 1, 4, 0], ![0, 3, 3, 0], ![1, 3, 3, 0],
    ![0, 2, 4, 0]]

theorem threeSquaresUpgradeRepresentative11_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative11Code
        threeSquaresUpgradeRepresentative11Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 11. -/
def threeSquaresUpgradeRepresentative11 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative11Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative11Witnesses
  checked := threeSquaresUpgradeRepresentative11_checked

/-- Escalation code for representative 12. -/
def threeSquaresUpgradeRepresentative12Code : ThreeSquaresUpgradeCode :=
  (5, 7, 8)

/-- Finite witness vectors for representative 12. -/
def threeSquaresUpgradeRepresentative12Witnesses : Fin 61 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0],
    ![0, 1, 2, 0], ![1, 1, 2, 0], ![0, 0, 0, 1], ![0, 2, 2, 0], ![0, 0, 3, 0],
    ![0, 1, 3, 0], ![1, 1, 3, 0], ![2, 2, 2, 0], ![0, 2, 3, 0], ![1, 2, 3, 0],
    ![0, 2, 0, 1], ![0, 0, 4, 0], ![0, 1, 4, 0], ![0, 3, 3, 0], ![1, 3, 3, 0],
    ![0, 2, 4, 0], ![1, 2, 4, 0], ![2, 3, 3, 0], ![1, 3, 0, 1], ![2, 2, 4, 0],
    ![0, 0, 5, 0], ![0, 1, 5, 0], ![1, 1, 5, 0], ![0, 1, 3, 1], ![0, 2, 5, 0],
    ![1, 2, 5, 0], ![0, 4, 0, 1], ![0, 4, 4, 0], ![1, 4, 4, 0], ![0, 3, 5, 0],
    ![1, 3, 5, 0], ![0, 0, 6, 0], ![0, 1, 6, 0], ![1, 1, 6, 0], ![1, 1, 4, 1],
    ![0, 2, 6, 0], ![0, 4, 5, 0], ![1, 4, 5, 0], ![3, 3, 5, 0], ![2, 2, 6, 0],
    ![0, 3, 6, 0], ![1, 3, 6, 0], ![0, 0, 5, 1], ![4, 4, 4, 0], ![0, 0, 7, 0],
    ![0, 1, 7, 0], ![1, 1, 7, 0], ![0, 4, 6, 0], ![0, 2, 7, 0], ![1, 2, 7, 0],
    ![0, 2, 5, 1], ![2, 4, 6, 0], ![2, 2, 7, 0], ![0, 3, 7, 0], ![1, 3, 7, 0],
    ![0, -1, 6, 1]]

theorem threeSquaresUpgradeRepresentative12_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative12Code
        threeSquaresUpgradeRepresentative12Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 12. -/
def threeSquaresUpgradeRepresentative12 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative12Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative12Witnesses
  checked := threeSquaresUpgradeRepresentative12_checked

/-- Escalation code for representative 13. -/
def threeSquaresUpgradeRepresentative13Code : ThreeSquaresUpgradeCode :=
  (5, 7, 9)

/-- Finite witness vectors for representative 13. -/
def threeSquaresUpgradeRepresentative13Witnesses : Fin 9 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0],
    ![0, 1, 2, 0], ![1, 1, 2, 0], ![0, 0, 0, 1], ![0, 2, 2, 0]]

theorem threeSquaresUpgradeRepresentative13_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative13Code
        threeSquaresUpgradeRepresentative13Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 13. -/
def threeSquaresUpgradeRepresentative13 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative13Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative13Witnesses
  checked := threeSquaresUpgradeRepresentative13_checked

/-- Escalation code for representative 14. -/
def threeSquaresUpgradeRepresentative14Code : ThreeSquaresUpgradeCode :=
  (5, 8, 8)

/-- Finite witness vectors for representative 14. -/
def threeSquaresUpgradeRepresentative14Witnesses : Fin 41 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0],
    ![0, 1, 2, 0], ![1, 1, 2, 0], ![0, 0, 0, 1], ![0, 2, 2, 0], ![0, 0, 3, 0],
    ![0, 1, 3, 0], ![1, 1, 3, 0], ![2, 2, 2, 0], ![0, 2, 3, 0], ![1, 2, 3, 0],
    ![0, -1, 2, 1], ![0, 0, 4, 0], ![0, 1, 4, 0], ![0, 3, 3, 0], ![1, 3, 3, 0],
    ![0, 2, 4, 0], ![1, 2, 4, 0], ![2, 3, 3, 0], ![0, -1, 3, 1], ![2, 2, 4, 0],
    ![0, 0, 5, 0], ![0, 1, 5, 0], ![1, 1, 5, 0], ![1, 2, 2, 1], ![0, 2, 5, 0],
    ![1, 2, 5, 0], ![2, 2, 2, 1], ![0, 4, 4, 0], ![1, 4, 4, 0], ![0, 3, 5, 0],
    ![1, 3, 5, 0], ![0, 0, 6, 0], ![0, 1, 6, 0], ![1, 1, 6, 0], ![0, 1, 4, 1],
    ![0, 2, 6, 0]]

theorem threeSquaresUpgradeRepresentative14_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative14Code
        threeSquaresUpgradeRepresentative14Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 14. -/
def threeSquaresUpgradeRepresentative14 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative14Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative14Witnesses
  checked := threeSquaresUpgradeRepresentative14_checked

/-- Escalation code for representative 15. -/
def threeSquaresUpgradeRepresentative15Code : ThreeSquaresUpgradeCode :=
  (5, 8, 9)

/-- Finite witness vectors for representative 15. -/
def threeSquaresUpgradeRepresentative15Witnesses : Fin 13 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0],
    ![0, 1, 2, 0], ![1, 1, 2, 0], ![0, 0, 0, 1], ![0, 2, 2, 0], ![0, 0, 3, 0],
    ![0, 1, 3, 0], ![1, 1, 3, 0], ![2, 2, 2, 0]]

theorem threeSquaresUpgradeRepresentative15_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative15Code
        threeSquaresUpgradeRepresentative15Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 15. -/
def threeSquaresUpgradeRepresentative15 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative15Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative15Witnesses
  checked := threeSquaresUpgradeRepresentative15_checked

/-- Escalation code for representative 16. -/
def threeSquaresUpgradeRepresentative16Code : ThreeSquaresUpgradeCode :=
  (6, 6, 6)

/-- Finite witness vectors for representative 16. -/
def threeSquaresUpgradeRepresentative16Witnesses : Fin 101 → (Fin 4 → ℤ) :=
  Fin.append
    (Fin.append
      (Fin.append
        (![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0],
          ![0, 1, 2, 0], ![1, 1, 2, 0], ![0, 0, 0, 1], ![0, 2, 2, 0], ![0, 0, 3, 0], ![0, 1, 3, 0],
          ![1, 1, 3, 0]])
        (![![2, 2, 2, 0], ![0, 2, 3, 0], ![1, 2, 3, 0], ![0, 1, 2, 1], ![0, 0, 4, 0],
          ![0, 1, 4, 0], ![0, 3, 3, 0], ![1, 3, 3, 0], ![0, 2, 4, 0], ![1, 2, 4, 0], ![2, 3, 3, 0],
          ![1, 1, 3, 1], ![2, 2, 4, 0]]))
      (Fin.append
        (![![0, 0, 5, 0], ![0, 1, 5, 0], ![1, 1, 5, 0], ![0, 0, 0, 2], ![0, 2, 5, 0],
          ![1, 2, 5, 0], ![0, 3, 3, 1], ![0, 4, 4, 0], ![1, 4, 4, 0], ![0, 3, 5, 0], ![1, 3, 5, 0],
          ![0, 0, 6, 0]])
        (![![0, 1, 6, 0], ![1, 1, 6, 0], ![0, 1, 5, 1], ![0, 2, 6, 0], ![0, 4, 5, 0],
          ![1, 4, 5, 0], ![3, 3, 5, 0], ![2, 2, 6, 0], ![0, 3, 6, 0], ![1, 3, 6, 0], ![0, 4, 4, 1],
          ![4, 4, 4, 0], ![0, 0, 7, 0]])))
    (Fin.append
      (Fin.append
        (![![0, 1, 7, 0], ![1, 1, 7, 0], ![0, 4, 6, 0], ![0, 2, 7, 0], ![1, 2, 7, 0],
          ![0, 2, 6, 1], ![2, 4, 6, 0], ![2, 2, 7, 0], ![0, 3, 7, 0], ![1, 3, 7, 0], ![0, 2, 4, 2],
          ![0, 5, 6, 0]])
        (![![1, 5, 6, 0], ![0, 0, 7, 1], ![0, 0, 8, 0], ![0, 1, 8, 0], ![1, 1, 8, 0],
          ![3, 3, 7, 0], ![0, 2, 8, 0], ![1, 2, 8, 0], ![3, 5, 6, 0], ![1, 2, 7, 1], ![0, 6, 6, 0],
          ![0, 3, 8, 0], ![0, 5, 7, 0]]))
      (Fin.append
        (![![1, 5, 7, 0], ![2, 6, 6, 0], ![2, 3, 8, 0], ![2, 5, 7, 0], ![0, 0, 8, 1],
          ![0, 4, 8, 0], ![0, 0, 9, 0], ![0, 1, 9, 0], ![1, 1, 9, 0], ![2, 4, 8, 0], ![0, 2, 9, 0],
          ![1, 2, 9, 0], ![1, 2, 8, 1]])
        (![![4, 6, 6, 0], ![0, 5, 8, 0], ![0, 3, 9, 0], ![1, 3, 9, 0], ![2, 2, 6, 2],
          ![2, 5, 8, 0], ![2, 3, 9, 0], ![1, 5, 7, 1], ![4, 4, 8, 0], ![0, 4, 9, 0], ![0, 7, 7, 0],
          ![1, 7, 7, 0], ![0, 0, 10, 0]])))

theorem threeSquaresUpgradeRepresentative16_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative16Code
        threeSquaresUpgradeRepresentative16Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 16. -/
def threeSquaresUpgradeRepresentative16 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative16Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative16Witnesses
  checked := threeSquaresUpgradeRepresentative16_checked

/-- Escalation code for representative 17. -/
def threeSquaresUpgradeRepresentative17Code : ThreeSquaresUpgradeCode :=
  (6, 6, 7)

/-- Finite witness vectors for representative 17. -/
def threeSquaresUpgradeRepresentative17Witnesses : Fin 89 → (Fin 4 → ℤ) :=
  Fin.append
    (Fin.append
      (Fin.append
        (![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0],
          ![0, 1, 2, 0], ![1, 1, 2, 0], ![0, 0, 0, 1], ![0, 2, 2, 0], ![0, 0, 3, 0], ![0, 1, 3, 0]])
        (![![1, 1, 3, 0], ![2, 2, 2, 0], ![0, 2, 3, 0], ![1, 2, 3, 0], ![0, 0, 2, 1],
          ![0, 0, 4, 0], ![0, 1, 4, 0], ![0, 3, 3, 0], ![1, 3, 3, 0], ![0, 2, 4, 0],
          ![1, 2, 4, 0]]))
      (Fin.append
        (![![2, 3, 3, 0], ![1, 2, 2, 1], ![2, 2, 4, 0], ![0, 0, 5, 0], ![0, 1, 5, 0],
          ![1, 1, 5, 0], ![0, 2, 3, 1], ![0, 2, 5, 0], ![1, 2, 5, 0], ![0, 0, 4, 1], ![0, 4, 4, 0]])
        (![![1, 4, 4, 0], ![0, 3, 5, 0], ![1, 3, 5, 0], ![0, 0, 6, 0], ![0, 1, 6, 0],
          ![1, 1, 6, 0], ![1, 2, 4, 1], ![0, 2, 6, 0], ![0, 4, 5, 0], ![1, 4, 5, 0],
          ![3, 3, 5, 0]])))
    (Fin.append
      (Fin.append
        (![![2, 2, 6, 0], ![0, 3, 6, 0], ![1, 3, 6, 0], ![1, 5, 2, 1], ![4, 4, 4, 0],
          ![0, 0, 7, 0], ![0, 1, 7, 0], ![1, 1, 7, 0], ![0, 4, 6, 0], ![0, 2, 7, 0], ![1, 2, 7, 0]])
        (![![0, 0, 6, 1], ![2, 4, 6, 0], ![2, 2, 7, 0], ![0, 3, 7, 0], ![1, 3, 7, 0],
          ![2, 3, 5, 1], ![0, 5, 6, 0], ![1, 5, 6, 0], ![0, 7, 0, 1], ![0, 0, 8, 0],
          ![0, 1, 8, 0]]))
      (Fin.append
        (![![1, 1, 8, 0], ![3, 3, 7, 0], ![0, 2, 8, 0], ![1, 2, 8, 0], ![3, 5, 6, 0],
          ![0, 7, 2, 1], ![0, 6, 6, 0], ![0, 3, 8, 0], ![0, 5, 7, 0], ![1, 5, 7, 0], ![2, 6, 6, 0]])
        (![![2, 3, 8, 0], ![2, 5, 7, 0], ![0, 8, 0, 1], ![0, 4, 8, 0], ![0, 0, 9, 0],
          ![0, 1, 9, 0], ![1, 1, 9, 0], ![2, 4, 8, 0], ![0, 2, 9, 0], ![1, 2, 9, 0], ![0, 0, 8, 1],
          ![4, 6, 6, 0]])))

theorem threeSquaresUpgradeRepresentative17_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative17Code
        threeSquaresUpgradeRepresentative17Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 17. -/
def threeSquaresUpgradeRepresentative17 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative17Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative17Witnesses
  checked := threeSquaresUpgradeRepresentative17_checked

/-- Escalation code for representative 18. -/
def threeSquaresUpgradeRepresentative18Code : ThreeSquaresUpgradeCode :=
  (6, 6, 8)

/-- Finite witness vectors for representative 18. -/
def threeSquaresUpgradeRepresentative18Witnesses : Fin 69 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0],
    ![0, 1, 2, 0], ![1, 1, 2, 0], ![0, 0, 0, 1], ![0, 2, 2, 0], ![0, 0, 3, 0],
    ![0, 1, 3, 0], ![1, 1, 3, 0], ![2, 2, 2, 0], ![0, 2, 3, 0], ![1, 2, 3, 0],
    ![1, 1, 1, 1], ![0, 0, 4, 0], ![0, 1, 4, 0], ![0, 3, 3, 0], ![1, 3, 3, 0],
    ![0, 2, 4, 0], ![1, 2, 4, 0], ![2, 3, 3, 0], ![0, 2, 2, 1], ![2, 2, 4, 0],
    ![0, 0, 5, 0], ![0, 1, 5, 0], ![1, 1, 5, 0], ![0, 0, 0, 2], ![0, 2, 5, 0],
    ![1, 2, 5, 0], ![0, 2, 3, 1], ![0, 4, 4, 0], ![1, 4, 4, 0], ![0, 3, 5, 0],
    ![1, 3, 5, 0], ![0, 0, 6, 0], ![0, 1, 6, 0], ![1, 1, 6, 0], ![1, 1, 4, 1],
    ![0, 2, 6, 0], ![0, 4, 5, 0], ![1, 4, 5, 0], ![3, 3, 5, 0], ![2, 2, 6, 0],
    ![0, 3, 6, 0], ![1, 3, 6, 0], ![0, 0, 5, 1], ![4, 4, 4, 0], ![0, 0, 7, 0],
    ![0, 1, 7, 0], ![1, 1, 7, 0], ![0, 4, 6, 0], ![0, 2, 7, 0], ![1, 2, 7, 0],
    ![0, 4, 4, 1], ![2, 4, 6, 0], ![2, 2, 7, 0], ![0, 3, 7, 0], ![1, 3, 7, 0],
    ![2, 2, 2, 2], ![0, 5, 6, 0], ![1, 5, 6, 0], ![0, 1, 6, 1], ![0, 0, 8, 0],
    ![0, 1, 8, 0], ![1, 1, 8, 0], ![3, 3, 7, 0], ![0, 2, 8, 0]]

theorem threeSquaresUpgradeRepresentative18_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative18Code
        threeSquaresUpgradeRepresentative18Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 18. -/
def threeSquaresUpgradeRepresentative18 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative18Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative18Witnesses
  checked := threeSquaresUpgradeRepresentative18_checked

/-- Escalation code for representative 19. -/
def threeSquaresUpgradeRepresentative19Code : ThreeSquaresUpgradeCode :=
  (6, 6, 9)

/-- Finite witness vectors for representative 19. -/
def threeSquaresUpgradeRepresentative19Witnesses : Fin 41 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0],
    ![0, 1, 2, 0], ![1, 1, 2, 0], ![0, 0, 0, 1], ![0, 2, 2, 0], ![0, 0, 3, 0],
    ![0, 1, 3, 0], ![1, 1, 3, 0], ![2, 2, 2, 0], ![0, 2, 3, 0], ![1, 2, 3, 0],
    ![0, 3, -2, 1], ![0, 0, 4, 0], ![0, 1, 4, 0], ![0, 3, 3, 0], ![1, 3, 3, 0],
    ![0, 2, 4, 0], ![1, 2, 4, 0], ![2, 3, 3, 0], ![0, 4, -2, 1], ![2, 2, 4, 0],
    ![0, 0, 5, 0], ![0, 1, 5, 0], ![1, 1, 5, 0], ![0, 0, 3, 1], ![0, 2, 5, 0],
    ![1, 2, 5, 0], ![0, 3, 2, 1], ![0, 4, 4, 0], ![1, 4, 4, 0], ![0, 3, 5, 0],
    ![1, 3, 5, 0], ![0, 0, 6, 0], ![0, 1, 6, 0], ![1, 1, 6, 0], ![0, 0, 4, 1],
    ![0, 2, 6, 0]]

theorem threeSquaresUpgradeRepresentative19_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative19Code
        threeSquaresUpgradeRepresentative19Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 19. -/
def threeSquaresUpgradeRepresentative19 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative19Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative19Witnesses
  checked := threeSquaresUpgradeRepresentative19_checked

/-- Escalation code for representative 20. -/
def threeSquaresUpgradeRepresentative20Code : ThreeSquaresUpgradeCode :=
  (6, 6, 10)

/-- Finite witness vectors for representative 20. -/
def threeSquaresUpgradeRepresentative20Witnesses : Fin 5 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0]]

theorem threeSquaresUpgradeRepresentative20_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative20Code
        threeSquaresUpgradeRepresentative20Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 20. -/
def threeSquaresUpgradeRepresentative20 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative20Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative20Witnesses
  checked := threeSquaresUpgradeRepresentative20_checked

/-- Escalation code for representative 21. -/
def threeSquaresUpgradeRepresentative21Code : ThreeSquaresUpgradeCode :=
  (6, 7, 7)

/-- Finite witness vectors for representative 21. -/
def threeSquaresUpgradeRepresentative21Witnesses : Fin 77 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0],
    ![0, 1, 2, 0], ![1, 1, 2, 0], ![0, 0, 0, 1], ![0, 2, 2, 0], ![0, 0, 3, 0],
    ![0, 1, 3, 0], ![1, 1, 3, 0], ![2, 2, 2, 0], ![0, 2, 3, 0], ![1, 2, 3, 0],
    ![0, 0, 2, 1], ![0, 0, 4, 0], ![0, 1, 4, 0], ![0, 3, 3, 0], ![1, 3, 3, 0],
    ![0, 2, 4, 0], ![1, 2, 4, 0], ![2, 3, 3, 0], ![0, 2, 2, 1], ![2, 2, 4, 0],
    ![0, 0, 5, 0], ![0, 1, 5, 0], ![1, 1, 5, 0], ![2, 0, 3, 1], ![0, 2, 5, 0],
    ![1, 2, 5, 0], ![0, 0, 4, 1], ![0, 4, 4, 0], ![1, 4, 4, 0], ![0, 3, 5, 0],
    ![1, 3, 5, 0], ![0, 0, 6, 0], ![0, 1, 6, 0], ![1, 1, 6, 0], ![0, 2, 4, 1],
    ![0, 2, 6, 0], ![0, 4, 5, 0], ![1, 4, 5, 0], ![3, 3, 5, 0], ![2, 2, 6, 0],
    ![0, 3, 6, 0], ![1, 3, 6, 0], ![1, 1, 5, 1], ![4, 4, 4, 0], ![0, 0, 7, 0],
    ![0, 1, 7, 0], ![1, 1, 7, 0], ![0, 4, 6, 0], ![0, 2, 7, 0], ![1, 2, 7, 0],
    ![0, 0, 6, 1], ![2, 4, 6, 0], ![2, 2, 7, 0], ![0, 3, 7, 0], ![1, 3, 7, 0],
    ![1, 1, 6, 1], ![0, 5, 6, 0], ![1, 5, 6, 0], ![0, 2, 6, 1], ![0, 0, 8, 0],
    ![0, 1, 8, 0], ![1, 1, 8, 0], ![3, 3, 7, 0], ![0, 2, 8, 0], ![1, 2, 8, 0],
    ![3, 5, 6, 0], ![1, -1, 7, 1], ![0, 6, 6, 0], ![0, 3, 8, 0], ![0, 5, 7, 0],
    ![1, 5, 7, 0], ![2, 6, 6, 0]]

theorem threeSquaresUpgradeRepresentative21_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative21Code
        threeSquaresUpgradeRepresentative21Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 21. -/
def threeSquaresUpgradeRepresentative21 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative21Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative21Witnesses
  checked := threeSquaresUpgradeRepresentative21_checked

/-- Escalation code for representative 22. -/
def threeSquaresUpgradeRepresentative22Code : ThreeSquaresUpgradeCode :=
  (6, 7, 8)

/-- Finite witness vectors for representative 22. -/
def threeSquaresUpgradeRepresentative22Witnesses : Fin 57 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0],
    ![0, 1, 2, 0], ![1, 1, 2, 0], ![0, 0, 0, 1], ![0, 2, 2, 0], ![0, 0, 3, 0],
    ![0, 1, 3, 0], ![1, 1, 3, 0], ![2, 2, 2, 0], ![0, 2, 3, 0], ![1, 2, 3, 0],
    ![0, 2, 0, 1], ![0, 0, 4, 0], ![0, 1, 4, 0], ![0, 3, 3, 0], ![1, 3, 3, 0],
    ![0, 2, 4, 0], ![1, 2, 4, 0], ![2, 3, 3, 0], ![2, 0, 2, 1], ![2, 2, 4, 0],
    ![0, 0, 5, 0], ![0, 1, 5, 0], ![1, 1, 5, 0], ![0, 1, 3, 1], ![0, 2, 5, 0],
    ![1, 2, 5, 0], ![0, 4, 0, 1], ![0, 4, 4, 0], ![1, 4, 4, 0], ![0, 3, 5, 0],
    ![1, 3, 5, 0], ![0, 0, 6, 0], ![0, 1, 6, 0], ![1, 1, 6, 0], ![2, 2, 3, 1],
    ![0, 2, 6, 0], ![0, 4, 5, 0], ![1, 4, 5, 0], ![3, 3, 5, 0], ![2, 2, 6, 0],
    ![0, 3, 6, 0], ![1, 3, 6, 0], ![0, 0, 5, 1], ![4, 4, 4, 0], ![0, 0, 7, 0],
    ![0, 1, 7, 0], ![1, 1, 7, 0], ![0, 4, 6, 0], ![0, 2, 7, 0], ![1, 2, 7, 0],
    ![0, 2, 5, 1], ![2, 4, 6, 0]]

theorem threeSquaresUpgradeRepresentative22_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative22Code
        threeSquaresUpgradeRepresentative22Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 22. -/
def threeSquaresUpgradeRepresentative22 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative22Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative22Witnesses
  checked := threeSquaresUpgradeRepresentative22_checked

/-- Escalation code for representative 23. -/
def threeSquaresUpgradeRepresentative23Code : ThreeSquaresUpgradeCode :=
  (6, 7, 9)

/-- Finite witness vectors for representative 23. -/
def threeSquaresUpgradeRepresentative23Witnesses : Fin 29 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0],
    ![0, 1, 2, 0], ![1, 1, 2, 0], ![0, 0, 0, 1], ![0, 2, 2, 0], ![0, 0, 3, 0],
    ![0, 1, 3, 0], ![1, 1, 3, 0], ![2, 2, 2, 0], ![0, 2, 3, 0], ![1, 2, 3, 0],
    ![0, 1, 1, 1], ![0, 0, 4, 0], ![0, 1, 4, 0], ![0, 3, 3, 0], ![1, 3, 3, 0],
    ![0, 2, 4, 0], ![1, 2, 4, 0], ![2, 3, 3, 0], ![3, -1, 1, 1], ![2, 2, 4, 0],
    ![0, 0, 5, 0], ![0, 1, 5, 0], ![1, 1, 5, 0], ![0, 0, 3, 1]]

theorem threeSquaresUpgradeRepresentative23_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative23Code
        threeSquaresUpgradeRepresentative23Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 23. -/
def threeSquaresUpgradeRepresentative23 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative23Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative23Witnesses
  checked := threeSquaresUpgradeRepresentative23_checked

/-- Escalation code for representative 24. -/
def threeSquaresUpgradeRepresentative24Code : ThreeSquaresUpgradeCode :=
  (6, 8, 8)

/-- Finite witness vectors for representative 24. -/
def threeSquaresUpgradeRepresentative24Witnesses : Fin 37 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0],
    ![0, 1, 2, 0], ![1, 1, 2, 0], ![0, 0, 0, 1], ![0, 2, 2, 0], ![0, 0, 3, 0],
    ![0, 1, 3, 0], ![1, 1, 3, 0], ![2, 2, 2, 0], ![0, 2, 3, 0], ![1, 2, 3, 0],
    ![0, -1, 2, 1], ![0, 0, 4, 0], ![0, 1, 4, 0], ![0, 3, 3, 0], ![1, 3, 3, 0],
    ![0, 2, 4, 0], ![1, 2, 4, 0], ![2, 3, 3, 0], ![0, -1, 3, 1], ![2, 2, 4, 0],
    ![0, 0, 5, 0], ![0, 1, 5, 0], ![1, 1, 5, 0], ![0, 0, 0, 2], ![0, 2, 5, 0],
    ![1, 2, 5, 0], ![1, 1, 3, 1], ![0, 4, 4, 0], ![1, 4, 4, 0], ![0, 3, 5, 0],
    ![1, 3, 5, 0], ![0, 0, 6, 0]]

theorem threeSquaresUpgradeRepresentative24_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative24Code
        threeSquaresUpgradeRepresentative24Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 24. -/
def threeSquaresUpgradeRepresentative24 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative24Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative24Witnesses
  checked := threeSquaresUpgradeRepresentative24_checked

/-- Escalation code for representative 25. -/
def threeSquaresUpgradeRepresentative25Code : ThreeSquaresUpgradeCode :=
  (6, 8, 9)

/-- Finite witness vectors for representative 25. -/
def threeSquaresUpgradeRepresentative25Witnesses : Fin 9 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0],
    ![0, 1, 2, 0], ![1, 1, 2, 0], ![0, 0, 0, 1], ![0, 2, 2, 0]]

theorem threeSquaresUpgradeRepresentative25_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative25Code
        threeSquaresUpgradeRepresentative25Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 25. -/
def threeSquaresUpgradeRepresentative25 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative25Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative25Witnesses
  checked := threeSquaresUpgradeRepresentative25_checked

/-- Escalation code for representative 26. -/
def threeSquaresUpgradeRepresentative26Code : ThreeSquaresUpgradeCode :=
  (7, 7, 7)

/-- Finite witness vectors for representative 26. -/
def threeSquaresUpgradeRepresentative26Witnesses : Fin 17 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0],
    ![0, 1, 2, 0], ![1, 1, 2, 0], ![0, 0, 0, 1], ![0, 2, 2, 0], ![0, 0, 3, 0],
    ![0, 1, 3, 0], ![1, 1, 3, 0], ![2, 2, 2, 0], ![0, 2, 3, 0], ![1, 2, 3, 0],
    ![0, 0, 2, 1], ![0, 0, 4, 0]]

theorem threeSquaresUpgradeRepresentative26_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative26Code
        threeSquaresUpgradeRepresentative26Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 26. -/
def threeSquaresUpgradeRepresentative26 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative26Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative26Witnesses
  checked := threeSquaresUpgradeRepresentative26_checked

/-- Escalation code for representative 27. -/
def threeSquaresUpgradeRepresentative27Code : ThreeSquaresUpgradeCode :=
  (7, 7, 8)

/-- Finite witness vectors for representative 27. -/
def threeSquaresUpgradeRepresentative27Witnesses : Fin 45 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0],
    ![0, 1, 2, 0], ![1, 1, 2, 0], ![-1, 1, -1, 1], ![0, 2, 2, 0], ![0, 0, 3, 0],
    ![0, 1, 3, 0], ![1, 1, 3, 0], ![2, 2, 2, 0], ![0, 2, 3, 0], ![1, 2, 3, 0],
    ![-1, -1, 2, 1], ![0, 0, 4, 0], ![0, 1, 4, 0], ![0, 3, 3, 0], ![1, 3, 3, 0],
    ![0, 2, 4, 0], ![1, 2, 4, 0], ![2, 3, 3, 0], ![-1, -1, 3, 1], ![2, 2, 4, 0],
    ![0, 0, 5, 0], ![0, 1, 5, 0], ![1, 1, 5, 0], ![-1, 4, -1, 1], ![0, 2, 5, 0],
    ![1, 2, 5, 0], ![-1, 3, 2, 1], ![0, 4, 4, 0], ![1, 4, 4, 0], ![0, 3, 5, 0],
    ![1, 3, 5, 0], ![0, 0, 6, 0], ![0, 1, 6, 0], ![1, 1, 6, 0], ![-1, 3, 3, 1],
    ![0, 2, 6, 0], ![0, 4, 5, 0], ![1, 4, 5, 0], ![3, 3, 5, 0], ![2, 2, 6, 0]]

theorem threeSquaresUpgradeRepresentative27_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative27Code
        threeSquaresUpgradeRepresentative27Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 27. -/
def threeSquaresUpgradeRepresentative27 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative27Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative27Witnesses
  checked := threeSquaresUpgradeRepresentative27_checked

/-- Escalation code for representative 28. -/
def threeSquaresUpgradeRepresentative28Code : ThreeSquaresUpgradeCode :=
  (7, 7, 9)

/-- Finite witness vectors for representative 28. -/
def threeSquaresUpgradeRepresentative28Witnesses : Fin 5 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0]]

theorem threeSquaresUpgradeRepresentative28_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative28Code
        threeSquaresUpgradeRepresentative28Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 28. -/
def threeSquaresUpgradeRepresentative28 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative28Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative28Witnesses
  checked := threeSquaresUpgradeRepresentative28_checked

/-- Escalation code for representative 29. -/
def threeSquaresUpgradeRepresentative29Code : ThreeSquaresUpgradeCode :=
  (7, 8, 8)

/-- Finite witness vectors for representative 29. -/
def threeSquaresUpgradeRepresentative29Witnesses : Fin 25 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0],
    ![0, 1, 2, 0], ![1, 1, 2, 0], ![0, 0, 0, 1], ![0, 2, 2, 0], ![0, 0, 3, 0],
    ![0, 1, 3, 0], ![1, 1, 3, 0], ![2, 2, 2, 0], ![0, 2, 3, 0], ![1, 2, 3, 0],
    ![0, -1, 2, 1], ![0, 0, 4, 0], ![0, 1, 4, 0], ![0, 3, 3, 0], ![1, 3, 3, 0],
    ![0, 2, 4, 0], ![1, 2, 4, 0], ![2, 3, 3, 0], ![0, -1, 3, 1], ![2, 2, 4, 0]]

theorem threeSquaresUpgradeRepresentative29_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative29Code
        threeSquaresUpgradeRepresentative29Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 29. -/
def threeSquaresUpgradeRepresentative29 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative29Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative29Witnesses
  checked := threeSquaresUpgradeRepresentative29_checked

/-- Escalation code for representative 30. -/
def threeSquaresUpgradeRepresentative30Code : ThreeSquaresUpgradeCode :=
  (8, 8, 8)

/-- Finite witness vectors for representative 30. -/
def threeSquaresUpgradeRepresentative30Witnesses : Fin 5 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 2, 0]]

theorem threeSquaresUpgradeRepresentative30_checked :
    threeSquaresUpgradeWitnessCheck threeSquaresUpgradeRepresentative30Code
        threeSquaresUpgradeRepresentative30Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 30. -/
def threeSquaresUpgradeRepresentative30 : ThreeSquaresUpgradeCertificate
    where
  code := threeSquaresUpgradeRepresentative30Code
  valid := by decide +kernel
  witnesses := threeSquaresUpgradeRepresentative30Witnesses
  checked := threeSquaresUpgradeRepresentative30_checked

/-- The three squares upgrade representatives data used in the quadratic-form certificates. -/
def threeSquaresUpgradeRepresentatives : Fin 31 → ThreeSquaresUpgradeCertificate :=
  ![threeSquaresUpgradeRepresentative00, threeSquaresUpgradeRepresentative01,
    threeSquaresUpgradeRepresentative02, threeSquaresUpgradeRepresentative03,
    threeSquaresUpgradeRepresentative04, threeSquaresUpgradeRepresentative05,
    threeSquaresUpgradeRepresentative06, threeSquaresUpgradeRepresentative07,
    threeSquaresUpgradeRepresentative08, threeSquaresUpgradeRepresentative09,
    threeSquaresUpgradeRepresentative10, threeSquaresUpgradeRepresentative11,
    threeSquaresUpgradeRepresentative12, threeSquaresUpgradeRepresentative13,
    threeSquaresUpgradeRepresentative14, threeSquaresUpgradeRepresentative15,
    threeSquaresUpgradeRepresentative16, threeSquaresUpgradeRepresentative17,
    threeSquaresUpgradeRepresentative18, threeSquaresUpgradeRepresentative19,
    threeSquaresUpgradeRepresentative20, threeSquaresUpgradeRepresentative21,
    threeSquaresUpgradeRepresentative22, threeSquaresUpgradeRepresentative23,
    threeSquaresUpgradeRepresentative24, threeSquaresUpgradeRepresentative25,
    threeSquaresUpgradeRepresentative26, threeSquaresUpgradeRepresentative27,
    threeSquaresUpgradeRepresentative28, threeSquaresUpgradeRepresentative29,
    threeSquaresUpgradeRepresentative30]

/-- Inputs and verification conditions for the three squares upgrade isometry certificate. -/
structure ThreeSquaresUpgradeIsometryCertificate where
  /-- The target of the certified substitution or lookup. -/
  target : ThreeSquaresUpgradeCode
  /-- The selected representative in the finite classification. -/
  representative : Fin 31
  /-- The integral change of basis used for the substitution. -/
  change : Matrix (Fin 4) (Fin 4) ℤ
  checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix
          (threeSquaresUpgradeRepresentatives representative).code)
        (threeSquaresUpgradeMatrix target) change =
      true

theorem ThreeSquaresUpgradeIsometryCertificate.universal
    (C : ThreeSquaresUpgradeIsometryCertificate) :
    Universal (threeSquaresUpgradeForm C.target) :=
  (matrixChangeOfBasisCheck_universal_iff C.checked).mpr
    (threeSquaresUpgradeRepresentatives C.representative).universal

/-- The integral matrix for the three squares upgrade isometry 000 change computation. -/
def threeSquaresUpgradeIsometry000Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry000_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 20).code)
        (threeSquaresUpgradeMatrix (0, 4, 4)) threeSquaresUpgradeIsometry000Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 000 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry000 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (0, 4, 4)
  representative := 20
  change := threeSquaresUpgradeIsometry000Change
  checked := threeSquaresUpgradeIsometry000_checked

/-- The integral matrix for the three squares upgrade isometry 001 change computation. -/
def threeSquaresUpgradeIsometry001Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry001_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 10).code)
        (threeSquaresUpgradeMatrix (0, 4, 5)) threeSquaresUpgradeIsometry001Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 001 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry001 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (0, 4, 5)
  representative := 10
  change := threeSquaresUpgradeIsometry001Change
  checked := threeSquaresUpgradeIsometry001_checked

/-- The integral matrix for the three squares upgrade isometry 002 change computation. -/
def threeSquaresUpgradeIsometry002Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry002_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 20).code)
        (threeSquaresUpgradeMatrix (0, 4, 6)) threeSquaresUpgradeIsometry002Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 002 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry002 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (0, 4, 6)
  representative := 20
  change := threeSquaresUpgradeIsometry002Change
  checked := threeSquaresUpgradeIsometry002_checked

/-- The integral matrix for the three squares upgrade isometry 003 change computation. -/
def threeSquaresUpgradeIsometry003Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry003_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 10).code)
        (threeSquaresUpgradeMatrix (0, 5, 4)) threeSquaresUpgradeIsometry003Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 003 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry003 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (0, 5, 4)
  representative := 10
  change := threeSquaresUpgradeIsometry003Change
  checked := threeSquaresUpgradeIsometry003_checked

/-- The integral matrix for the three squares upgrade isometry 004 change computation. -/
def threeSquaresUpgradeIsometry004Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry004_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 5).code)
        (threeSquaresUpgradeMatrix (0, 5, 5)) threeSquaresUpgradeIsometry004Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 004 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry004 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (0, 5, 5)
  representative := 5
  change := threeSquaresUpgradeIsometry004Change
  checked := threeSquaresUpgradeIsometry004_checked

/-- The integral matrix for the three squares upgrade isometry 005 change computation. -/
def threeSquaresUpgradeIsometry005Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry005_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 10).code)
        (threeSquaresUpgradeMatrix (0, 5, 6)) threeSquaresUpgradeIsometry005Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 005 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry005 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (0, 5, 6)
  representative := 10
  change := threeSquaresUpgradeIsometry005Change
  checked := threeSquaresUpgradeIsometry005_checked

/-- The integral matrix for the three squares upgrade isometry 006 change computation. -/
def threeSquaresUpgradeIsometry006Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, -1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry006_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 20).code)
        (threeSquaresUpgradeMatrix (0, 6, 4)) threeSquaresUpgradeIsometry006Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 006 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry006 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (0, 6, 4)
  representative := 20
  change := threeSquaresUpgradeIsometry006Change
  checked := threeSquaresUpgradeIsometry006_checked

/-- The integral matrix for the three squares upgrade isometry 007 change computation. -/
def threeSquaresUpgradeIsometry007Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0], ![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry007_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 10).code)
        (threeSquaresUpgradeMatrix (0, 6, 5)) threeSquaresUpgradeIsometry007Change =
      true :=
  by decide +kernel

/-- The three squares upgrade isometry 007 entry in the finite verification table. -/
def threeSquaresUpgradeIsometry007 : ThreeSquaresUpgradeIsometryCertificate
    where
  target := (0, 6, 5)
  representative := 10
  change := threeSquaresUpgradeIsometry007Change
  checked := threeSquaresUpgradeIsometry007_checked

/-- The integral matrix for the three squares upgrade isometry 008 change computation. -/
def threeSquaresUpgradeIsometry008Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1]]

theorem threeSquaresUpgradeIsometry008_checked :
    matrixChangeOfBasisCheck
        (threeSquaresUpgradeMatrix (threeSquaresUpgradeRepresentatives 20).code)
        (threeSquaresUpgradeMatrix (0, 6, 6)) threeSquaresUpgradeIsometry008Change =
      true :=
  by decide +kernel

end Freely290
