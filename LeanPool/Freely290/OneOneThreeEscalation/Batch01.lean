/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.FiniteCoordinateCheck
public import LeanPool.Freely290.CheckedWitnessBlocks
public import LeanPool.Freely290.OneOneThreeTail

/-! # Positive truant-six extensions of the 113 seed with one possible missing test

The positive coefficient box has 829 raw codes and 89 signed representatives.
Every representative has a diagonal 113 tail with fourth coefficient not
divisible by nine. The finite initial witnesses cover all squarefree values
except possibly 15. An ambient form containing any such extension is therefore
universal as soon as the ambient form itself represents 15.
-/


@[expose] public section

namespace Freely290

/-- The finite indices used in the one one three upgrade table. -/
abbrev OneOneThreeUpgradeCode :=
  Fin 9 × Fin 9 × Fin 17

/-- The one one three upgrade a data used in the quadratic-form certificates. -/
def oneOneThreeUpgradeA (c : OneOneThreeUpgradeCode) : Fin 3 → ℤ :=
  ![(c.1.val : ℤ) - 4, (c.2.1.val : ℤ) - 4, (c.2.2.val : ℤ) - 8]

/-- The one one three upgrade delta data used in the quadratic-form certificates. -/
def oneOneThreeUpgradeDelta (c : OneOneThreeUpgradeCode) : ℤ :=
  72 - 3 * oneOneThreeUpgradeA c 0 ^ 2 - 3 * oneOneThreeUpgradeA c 1 ^ 2 -
    oneOneThreeUpgradeA c 2 ^ 2

/-- The condition checked during replay of the one one three upgrade certificate. -/
def OneOneThreeUpgradeValid (c : OneOneThreeUpgradeCode) : Prop :=
  0 < oneOneThreeUpgradeDelta c

instance (c : OneOneThreeUpgradeCode) : Decidable (OneOneThreeUpgradeValid c) :=
  inferInstanceAs (Decidable (0 < oneOneThreeUpgradeDelta c))

/-- The finite indices used in the valid one one three upgrade table. -/
abbrev ValidOneOneThreeUpgradeCode :=
  { c : OneOneThreeUpgradeCode // OneOneThreeUpgradeValid c }

theorem oneOneThreeUpgradeCode_card : Fintype.card OneOneThreeUpgradeCode = 1377 := by
  norm_num [OneOneThreeUpgradeCode, Fintype.card_prod]

theorem validOneOneThreeUpgradeCode_card :
    Fintype.card ValidOneOneThreeUpgradeCode = 829 := by
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  decide +kernel

/-- The integral matrix for the one one three upgrade computation. -/
def oneOneThreeUpgradeMatrix (c : OneOneThreeUpgradeCode) : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, oneOneThreeUpgradeA c 0], ![0, 1, 0, oneOneThreeUpgradeA c 1],
    ![0, 0, 3, oneOneThreeUpgradeA c 2], ![0, 0, 0, 6]]

/-- The integral quadratic form used for one one three upgrade form. -/
def oneOneThreeUpgradeForm (c : OneOneThreeUpgradeCode) : QuadraticForm ℤ (Fin 4 → ℤ) :=
  (oneOneThreeUpgradeMatrix c).toQuadraticForm'

theorem oneOneThreeUpgradeForm_apply (c : OneOneThreeUpgradeCode) (u : Fin 4 → ℤ) :
    oneOneThreeUpgradeForm c u =
      u 0 ^ 2 + u 1 ^ 2 + 3 * u 2 ^ 2 + 6 * u 3 ^ 2 +
            oneOneThreeUpgradeA c 0 * u 0 * u 3 +
          oneOneThreeUpgradeA c 1 * u 1 * u 3 +
        oneOneThreeUpgradeA c 2 * u 2 * u 3 :=
  by
  rw [oneOneThreeUpgradeForm, ← matrixValue_eq_form]
  simp [matrixValue, oneOneThreeUpgradeMatrix, Fin.sum_univ_succ, pow_two]
  ring

theorem oneOneThreeUpgrade_represents_of_seed {c : OneOneThreeUpgradeCode} {n : ℕ}
    (h : Represents oneOneThree n) : Represents (oneOneThreeUpgradeForm c) n :=
  by
  obtain ⟨x, hx⟩ := h
  refine ⟨![x 0, x 1, x 2, 0], ?_⟩
  rw [oneOneThreeUpgradeForm_apply]
  simpa [oneOneThree_apply] using hx

/-- The orthogonal-tail input or witness data for one one three upgrade orthogonal step. -/
def oneOneThreeUpgradeOrthogonalStep (c : OneOneThreeUpgradeCode) : ℤ :=
  if
      oneOneThreeUpgradeA c 0 % 2 = 0 ∧
        oneOneThreeUpgradeA c 1 % 2 = 0 ∧ oneOneThreeUpgradeA c 2 % 6 = 0 then
    1
  else
    if oneOneThreeUpgradeA c 2 % 3 = 0 then 2
    else
      if
          oneOneThreeUpgradeA c 0 % 2 = 0 ∧
            oneOneThreeUpgradeA c 1 % 2 = 0 ∧ oneOneThreeUpgradeA c 2 % 2 = 0 then
        3
      else 6

/-- The one one three upgrade tail coefficient data used in the quadratic-form certificates. -/
def oneOneThreeUpgradeTailCoefficient (c : OneOneThreeUpgradeCode) : ℕ :=
  (oneOneThreeUpgradeDelta c * oneOneThreeUpgradeOrthogonalStep c ^ 2 / 12).toNat

/-- The orthogonal-tail input or witness data for one one three upgrade orthogonal change. -/
def oneOneThreeUpgradeOrthogonalChange (c : OneOneThreeUpgradeCode) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -(oneOneThreeUpgradeA c 0 * oneOneThreeUpgradeOrthogonalStep c) / 2],
    ![0, 1, 0, -(oneOneThreeUpgradeA c 1 * oneOneThreeUpgradeOrthogonalStep c) / 2],
    ![0, 0, 1, -(oneOneThreeUpgradeA c 2 * oneOneThreeUpgradeOrthogonalStep c) / 6],
    ![0, 0, 0, oneOneThreeUpgradeOrthogonalStep c]]

/-- The condition checked during replay of the one one three upgrade tail certificate. -/
def oneOneThreeUpgradeTailCheck (c : OneOneThreeUpgradeCode) : Bool :=
  decide
    (0 < oneOneThreeUpgradeTailCoefficient c ∧
      oneOneThreeUpgradeTailCoefficient c ≤ 213 ∧
        ¬9 ∣ oneOneThreeUpgradeTailCoefficient c ∧
          matrixSubformCheck (oneOneThreeUpgradeMatrix c)
              (oneOneThreePlusMatrix (oneOneThreeUpgradeTailCoefficient c))
              (oneOneThreeUpgradeOrthogonalChange c) =
            true)

/-- Every needed residue-six witness except 15 is checked explicitly. -/
def oneOneThreeUpgradeWitnessCheck (c : OneOneThreeUpgradeCode)
    (w : Fin (4 * oneOneThreeUpgradeTailCoefficient c / 9 + 1) → (Fin 4 → ℤ)) : Bool :=
  coordinateAllDecision fun k : Fin (4 * oneOneThreeUpgradeTailCoefficient c / 9 + 1) ↦
    decide (9 * k.val + 6 ≤ 4 * oneOneThreeUpgradeTailCoefficient c →
        9 * k.val + 6 ≠ 15 →
          matrixValueForReplay (oneOneThreeUpgradeMatrix c) (w k) = ((9 * k.val + 6 : ℕ) : ℤ))

theorem oneOneThreeUpgradeWitnessCheck_sound {c : OneOneThreeUpgradeCode}
    {w : Fin (4 * oneOneThreeUpgradeTailCoefficient c / 9 + 1) → (Fin 4 → ℤ)}
    (h : oneOneThreeUpgradeWitnessCheck c w = true) :
    Checks (oneOneThreeUpgradeForm c)
      ((squarefreeTests (4 * oneOneThreeUpgradeTailCoefficient c)).erase 15) := by
  have hw : ∀ k : Fin (4 * oneOneThreeUpgradeTailCoefficient c / 9 + 1),
      9 * k.val + 6 ≤ 4 * oneOneThreeUpgradeTailCoefficient c → 9 * k.val + 6 ≠ 15 →
        matrixValue (oneOneThreeUpgradeMatrix c) (w k) = ((9 * k.val + 6 : ℕ) : ℤ) :=
    by
      have checked := of_coordinateAllDecision_eq_true h
      simpa only [matrixValueForReplay_eq_value] using checked
  intro n hn
  obtain ⟨hn15, hmem⟩ := Finset.mem_erase.mp hn
  obtain ⟨hIcc, hs⟩ := Finset.mem_filter.mp hmem
  have hle := (Finset.mem_Icc.mp hIcc).2
  by_cases h6 : n % 9 = 6
  · let k : Fin (4 * oneOneThreeUpgradeTailCoefficient c / 9 + 1) := ⟨n / 9, by omega⟩
    have hb : 9 * k.val + 6 ≤ 4 * oneOneThreeUpgradeTailCoefficient c := by dsimp [k]; omega
    have heq : 9 * k.val + 6 = n := by dsimp [k]; omega
    have hne : 9 * k.val + 6 ≠ 15 := by omega
    refine ⟨w k, (matrixValue_eq_form (oneOneThreeUpgradeMatrix c) (w k)).symm.trans ?_⟩
    rw [hw k hb hne, heq]
  · exact oneOneThreeUpgrade_represents_of_seed
      (squarefree_oneOneThree_of_mod_nine_ne_six hs h6)

/-- The data used to verify one one three upgrade certificate. -/
abbrev OneOneThreeUpgradeCertificate :=
  CheckedTailWitnessVector OneOneThreeUpgradeCode (Fin 4 → ℤ)
    OneOneThreeUpgradeValid oneOneThreeUpgradeTailCheck
    (fun code => 4 * oneOneThreeUpgradeTailCoefficient code / 9 + 1) oneOneThreeUpgradeWitnessCheck

theorem OneOneThreeUpgradeCertificate.represents_squarefree_of_ne_fifteen
    (C : OneOneThreeUpgradeCertificate) {n : ℕ} (hn : 0 < n) (hs : Squarefree n)
    (hn15 : n ≠ 15) : Represents (oneOneThreeUpgradeForm C.code) n :=
  by
  by_cases hle : n ≤ 4 * oneOneThreeUpgradeTailCoefficient C.code
  · exact
      oneOneThreeUpgradeWitnessCheck_sound C.checked n
        (Finset.mem_erase.mpr
          ⟨hn15, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, hle⟩, hs⟩⟩)
  · have h :
      0 < oneOneThreeUpgradeTailCoefficient C.code ∧
        oneOneThreeUpgradeTailCoefficient C.code ≤ 213 ∧
          ¬9 ∣ oneOneThreeUpgradeTailCoefficient C.code ∧
            matrixSubformCheck (oneOneThreeUpgradeMatrix C.code)
                (oneOneThreePlusMatrix (oneOneThreeUpgradeTailCoefficient C.code))
                (oneOneThreeUpgradeOrthogonalChange C.code) =
              true :=
      of_decide_eq_true C.tail_checked
    apply matrixSubformCheck_represents h.2.2.2
    rw [oneOneThreePlusMatrix_form_eq]
    exact oneOneThreePlus_represents_squarefree_tail h.1 h.2.2.1 hs (by omega)

theorem OneOneThreeUpgradeCertificate.universal_of_fifteen
    (C : OneOneThreeUpgradeCertificate)
    (h15 : Represents (oneOneThreeUpgradeForm C.code) 15) :
    Universal (oneOneThreeUpgradeForm C.code) :=
  by
  apply universal_iff_squarefree_representation.mpr
  intro n hn hs
  by_cases h : n = 15
  · simpa only [h] using h15
  · exact C.represents_squarefree_of_ne_fifteen hn hs h

-- BEGIN GENERATED CERTIFICATES

/-- Escalation code for representative 000. -/
def oneOneThreeUpgradeRepresentative000Code : OneOneThreeUpgradeCode :=
  (4, 4, 8)

/-- Finite witness vectors for representative 000. -/
def oneOneThreeUpgradeRepresentative000Witnesses : Fin 3 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![3, 3, 0, 1]]

theorem oneOneThreeUpgradeRepresentative000_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative000Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative000_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative000Code
        oneOneThreeUpgradeRepresentative000Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 000. -/
def oneOneThreeUpgradeRepresentative000 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative000Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative000_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative000Witnesses
  checked := oneOneThreeUpgradeRepresentative000_checked

theorem oneOneThreeUpgradeRepresentative000_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative000Code)
        ![0, 3, 0, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative000_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative000Code) :=
  oneOneThreeUpgradeRepresentative000.universal_of_fifteen
    ⟨![0, 3, 0, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative000Code)
            ![0, 3, 0, 1]).symm.trans
        oneOneThreeUpgradeRepresentative000_fifteen_checked⟩

/-- Escalation code for representative 001. -/
def oneOneThreeUpgradeRepresentative001Code : OneOneThreeUpgradeCode :=
  (4, 4, 9)

/-- Finite witness vectors for representative 001. -/
def oneOneThreeUpgradeRepresentative001Witnesses : Fin 95 → (Fin 4 → ℤ) :=
  Fin.append
    (Fin.append
      (Fin.append
        (![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 2, 2, 1], ![0, 5, -1, 1], ![0, 6, 0, 1],
          ![0, 1, -4, 1], ![1, 1, 4, 1], ![0, 7, 2, 1], ![1, 1, -5, 1], ![0, 1, 5, 1],
          ![1, 3, 5, 1]])
        (![![2, 5, -5, 1], ![0, 8, -4, 1], ![1, 6, 5, 1], ![1, 9, -4, 1], ![0, 11, 2, 1],
          ![0, 2, -7, 1], ![1, 10, 4, 1], ![1, 9, 5, 1], ![0, 13, -1, 1], ![0, 10, 5, 1],
          ![0, 7, -7, 1], ![0, 14, -1, 1]]))
      (Fin.append
        (![![1, 14, -2, 1], ![0, 4, 8, 1], ![0, 5, 8, 1], ![0, 0, -9, 1], ![0, 3, -9, 1],
          ![0, 0, 9, 1], ![0, 3, 9, 1], ![0, 6, -9, 1], ![2, 11, 7, 1], ![0, 6, 9, 1],
          ![2, 17, 1, 1], ![0, 4, -10, 1]])
        (![![0, 5, -10, 1], ![0, 18, 0, 1], ![0, 9, 9, 1], ![1, 17, 4, 1], ![1, 14, 7, 1],
          ![1, 7, 10, 1], ![0, 13, 8, 1], ![0, 2, 11, 1], ![2, 3, 11, 1], ![0, 12, 9, 1],
          ![0, 19, -4, 1], ![0, 20, 2, 1]])))
    (Fin.append
      (Fin.append
        (![![0, 7, 11, 1], ![1, 11, 10, 1], ![0, 19, 5, 1], ![3, 19, 5, 1], ![0, 13, -10, 1],
          ![2, 18, -7, 1], ![0, 15, 9, 1], ![0, 14, -10, 1], ![0, 1, -13, 1], ![1, 3, -13, 1],
          ![5, 22, 1, 1], ![1, 1, 13, 1]])
        (![![0, 23, -1, 1], ![0, 20, -7, 1], ![1, 14, -11, 1], ![0, 8, -13, 1], ![1, 16, 10, 1],
          ![0, 18, 9, 1], ![1, 8, 13, 1], ![0, 10, -13, 1], ![0, 1, 14, 1], ![1, 3, 14, 1],
          ![1, 10, 13, 1], ![0, 16, 11, 1]]))
      (Fin.append
        (![![0, 25, 2, 1], ![3, 25, 2, 1], ![1, 24, 5, 1], ![0, 8, 14, 1], ![0, 21, -9, 1],
          ![0, 22, 8, 1], ![0, 21, 9, 1], ![0, 10, 14, 1], ![1, 20, 10, 1], ![0, 26, -4, 1],
          ![0, 23, 8, 1], ![3, 23, 8, 1]])
        (![![1, 12, 14, 1], ![0, 2, -16, 1], ![0, 25, -7, 1], ![0, 20, 11, 1], ![0, 17, -13, 1],
          ![2, 2, 16, 1], ![0, 7, -16, 1], ![0, 24, -9, 1], ![0, 23, -10, 1], ![0, 24, 9, 1],
          ![1, 22, -11, 1], ![1, 29, 1, 1]])))

theorem oneOneThreeUpgradeRepresentative001_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative001Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative001_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative001Code
        oneOneThreeUpgradeRepresentative001Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 001. -/
def oneOneThreeUpgradeRepresentative001 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative001Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative001_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative001Witnesses
  checked := oneOneThreeUpgradeRepresentative001_checked

theorem oneOneThreeUpgradeRepresentative001_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative001Code)
        ![0, 3, 0, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative001_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative001Code) :=
  oneOneThreeUpgradeRepresentative001.universal_of_fifteen
    ⟨![0, 3, 0, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative001Code)
            ![0, 3, 0, 1]).symm.trans
        oneOneThreeUpgradeRepresentative001_fifteen_checked⟩

/-- Escalation code for representative 002. -/
def oneOneThreeUpgradeRepresentative002Code : OneOneThreeUpgradeCode :=
  (4, 4, 10)

/-- Finite witness vectors for representative 002. -/
def oneOneThreeUpgradeRepresentative002Witnesses : Fin 23 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![1, 1, 2, 1], ![1, 5, -1, 1], ![0, 6, 0, 1],
    ![1, 2, -4, 1], ![0, 7, 1, 1], ![3, 7, 1, 1], ![0, 4, 4, 1], ![0, 4, -5, 1],
    ![0, 5, -5, 1], ![3, 5, -5, 1], ![0, 10, -2, 1], ![1, 10, 2, 1], ![0, 11, 1, 1],
    ![1, 1, -7, 1], ![0, 12, 0, 1], ![1, 12, -2, 1], ![0, 1, 7, 1], ![1, 3, 7, 1],
    ![0, 2, -8, 1], ![2, 3, -8, 1], ![1, 6, 7, 1]]

theorem oneOneThreeUpgradeRepresentative002_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative002Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative002_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative002Code
        oneOneThreeUpgradeRepresentative002Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 002. -/
def oneOneThreeUpgradeRepresentative002 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative002Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative002_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative002Witnesses
  checked := oneOneThreeUpgradeRepresentative002_checked

theorem oneOneThreeUpgradeRepresentative002_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative002Code)
        ![0, 1, -2, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative002_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative002Code) :=
  oneOneThreeUpgradeRepresentative002.universal_of_fifteen
    ⟨![0, 1, -2, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative002Code)
            ![0, 1, -2, 1]).symm.trans
        oneOneThreeUpgradeRepresentative002_fifteen_checked⟩

/-- Escalation code for representative 003. -/
def oneOneThreeUpgradeRepresentative003Code : OneOneThreeUpgradeCode :=
  (4, 4, 11)

/-- Finite witness vectors for representative 003. -/
def oneOneThreeUpgradeRepresentative003Witnesses : Fin 10 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, -3, 1], ![0, 3, -3, 1], ![0, 0, -4, 1],
    ![0, 3, -4, 1], ![0, 6, -3, 1], ![3, 6, -3, 1], ![0, 6, -4, 1], ![0, 0, 0, 0]]

theorem oneOneThreeUpgradeRepresentative003_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative003Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative003_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative003Code
        oneOneThreeUpgradeRepresentative003Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 003. -/
def oneOneThreeUpgradeRepresentative003 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative003Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative003_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative003Witnesses
  checked := oneOneThreeUpgradeRepresentative003_checked

theorem oneOneThreeUpgradeRepresentative003_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative003Code)
        ![0, 3, 0, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative003_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative003Code) :=
  oneOneThreeUpgradeRepresentative003.universal_of_fifteen
    ⟨![0, 3, 0, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative003Code)
            ![0, 3, 0, 1]).symm.trans
        oneOneThreeUpgradeRepresentative003_fifteen_checked⟩

/-- Escalation code for representative 004. -/
def oneOneThreeUpgradeRepresentative004Code : OneOneThreeUpgradeCode :=
  (4, 4, 12)

/-- Finite witness vectors for representative 004. -/
def oneOneThreeUpgradeRepresentative004Witnesses : Fin 19 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![3, 3, 0, 1], ![2, 4, 1, 1], ![0, 2, -4, 1],
    ![0, 5, 2, 1], ![1, 7, -2, 1], ![0, 8, -1, 1], ![1, 4, -5, 1], ![0, 7, -4, 1],
    ![1, 5, 4, 1], ![0, 2, 5, 1], ![1, 10, 1, 1], ![2, 7, 4, 1], ![1, 11, -2, 1],
    ![0, 4, -7, 1], ![0, 5, -7, 1], ![0, 11, -4, 1], ![1, 1, -8, 1]]

theorem oneOneThreeUpgradeRepresentative004_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative004Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative004_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative004Code
        oneOneThreeUpgradeRepresentative004Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 004. -/
def oneOneThreeUpgradeRepresentative004 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative004Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative004_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative004Witnesses
  checked := oneOneThreeUpgradeRepresentative004_checked

theorem oneOneThreeUpgradeRepresentative004_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative004Code)
        ![0, 3, 0, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative004_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative004Code) :=
  oneOneThreeUpgradeRepresentative004.universal_of_fifteen
    ⟨![0, 3, 0, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative004Code)
            ![0, 3, 0, 1]).symm.trans
        oneOneThreeUpgradeRepresentative004_fifteen_checked⟩

/-- Escalation code for representative 005. -/
def oneOneThreeUpgradeRepresentative005Code : OneOneThreeUpgradeCode :=
  (4, 4, 13)

/-- Finite witness vectors for representative 005. -/
def oneOneThreeUpgradeRepresentative005Witnesses : Fin 63 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 4, -2, 1], ![0, 5, -2, 1], ![0, 6, 0, 1],
    ![1, 4, -4, 1], ![0, 2, -5, 1], ![1, 8, -1, 1], ![0, 2, 4, 1], ![0, 9, 0, 1],
    ![1, 9, 1, 1], ![0, 7, -5, 1], ![0, 10, 1, 1], ![0, 7, 4, 1], ![1, 5, 5, 1],
    ![2, 9, -5, 1], ![0, 12, 0, 1], ![0, 1, -8, 1], ![1, 3, -8, 1], ![0, 11, -5, 1],
    ![2, 8, -7, 1], ![0, 11, 4, 1], ![0, 0, -9, 1], ![0, 3, -9, 1], ![0, 8, -8, 1],
    ![0, 15, 0, 1], ![0, 6, -9, 1], ![3, 6, -9, 1], ![0, 10, -8, 1], ![2, 5, 8, 1],
    ![1, 13, 5, 1], ![0, 9, -9, 1], ![0, 0, 9, 1], ![0, 3, 9, 1], ![0, 16, -5, 1],
    ![1, 8, -10, 1], ![0, 4, -11, 1], ![0, 5, -11, 1], ![0, 12, -9, 1], ![0, 1, 10, 1],
    ![1, 3, 10, 1], ![0, 9, 9, 1], ![0, 14, 7, 1], ![1, 6, 10, 1], ![2, 18, 4, 1],
    ![2, 13, 8, 1], ![0, 8, 10, 1], ![0, 15, -9, 1], ![0, 12, 9, 1], ![0, 17, -8, 1],
    ![0, 10, 10, 1], ![1, 4, -13, 1], ![0, 20, 4, 1], ![0, 13, -11, 1], ![0, 22, -2, 1],
    ![1, 12, 10, 1], ![0, 14, -11, 1], ![0, 15, 9, 1], ![0, 2, -14, 1], ![0, 23, -2, 1],
    ![1, 11, 11, 1], ![4, 15, -11, 1], ![1, 23, -4, 1]]

theorem oneOneThreeUpgradeRepresentative005_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative005Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative005_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative005Code
        oneOneThreeUpgradeRepresentative005Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 005. -/
def oneOneThreeUpgradeRepresentative005 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative005Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative005_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative005Witnesses
  checked := oneOneThreeUpgradeRepresentative005_checked

theorem oneOneThreeUpgradeRepresentative005_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative005Code)
        ![0, 1, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative005_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative005Code) :=
  oneOneThreeUpgradeRepresentative005.universal_of_fifteen
    ⟨![0, 1, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative005Code)
            ![0, 1, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative005_fifteen_checked⟩

/-- Escalation code for representative 006. -/
def oneOneThreeUpgradeRepresentative006Code : OneOneThreeUpgradeCode :=
  (4, 4, 14)

/-- Finite witness vectors for representative 006. -/
def oneOneThreeUpgradeRepresentative006Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![0, 0, -2, 1], ![0, 0, 0, 0]]

theorem oneOneThreeUpgradeRepresentative006_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative006Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative006_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative006Code
        oneOneThreeUpgradeRepresentative006Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 006. -/
def oneOneThreeUpgradeRepresentative006 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative006Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative006_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative006Witnesses
  checked := oneOneThreeUpgradeRepresentative006_checked

theorem oneOneThreeUpgradeRepresentative006_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative006Code)
        ![0, 0, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative006_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative006Code) :=
  oneOneThreeUpgradeRepresentative006.universal_of_fifteen
    ⟨![0, 0, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative006Code)
            ![0, 0, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative006_fifteen_checked⟩

/-- Escalation code for representative 007. -/
def oneOneThreeUpgradeRepresentative007Code : OneOneThreeUpgradeCode :=
  (4, 4, 15)

/-- Finite witness vectors for representative 007. -/
def oneOneThreeUpgradeRepresentative007Witnesses : Fin 31 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![2, 2, 1, 1], ![0, 1, 2, 1], ![0, 4, -4, 1],
    ![0, 5, -4, 1], ![3, 5, -4, 1], ![1, 6, 2, 1], ![4, 4, -5, 1], ![0, 9, 0, 1],
    ![0, 8, 2, 1], ![0, 1, -7, 1], ![1, 3, -7, 1], ![0, 11, -1, 1], ![0, 4, 5, 1],
    ![0, 5, 5, 1], ![0, 12, 0, 1], ![1, 4, -8, 1], ![0, 8, -7, 1], ![1, 12, 2, 1],
    ![0, 0, -9, 1], ![0, 3, -9, 1], ![0, 10, -7, 1], ![1, 14, 1, 1], ![0, 6, -9, 1],
    ![0, 15, 0, 1], ![0, 2, -10, 1], ![1, 12, -7, 1], ![0, 2, 8, 1], ![0, 9, -9, 1],
    ![2, 6, -10, 1]]

theorem oneOneThreeUpgradeRepresentative007_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative007Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative007_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative007Code
        oneOneThreeUpgradeRepresentative007Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 007. -/
def oneOneThreeUpgradeRepresentative007 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative007Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative007_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative007Witnesses
  checked := oneOneThreeUpgradeRepresentative007_checked

theorem oneOneThreeUpgradeRepresentative007_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative007Code)
        ![0, 3, 0, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative007_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative007Code) :=
  oneOneThreeUpgradeRepresentative007.universal_of_fifteen
    ⟨![0, 3, 0, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative007Code)
            ![0, 3, 0, 1]).symm.trans
        oneOneThreeUpgradeRepresentative007_fifteen_checked⟩

/-- Escalation code for representative 008. -/
def oneOneThreeUpgradeRepresentative008Code : OneOneThreeUpgradeCode :=
  (4, 4, 16)

/-- Finite witness vectors for representative 008. -/
def oneOneThreeUpgradeRepresentative008Witnesses : Fin 3 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![1, 1, -4, 1]]

theorem oneOneThreeUpgradeRepresentative008_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative008Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative008_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative008Code
        oneOneThreeUpgradeRepresentative008Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 008. -/
def oneOneThreeUpgradeRepresentative008 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative008Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative008_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative008Witnesses
  checked := oneOneThreeUpgradeRepresentative008_checked

theorem oneOneThreeUpgradeRepresentative008_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative008Code)
        ![0, 3, 0, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative008_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative008Code) :=
  oneOneThreeUpgradeRepresentative008.universal_of_fifteen
    ⟨![0, 3, 0, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative008Code)
            ![0, 3, 0, 1]).symm.trans
        oneOneThreeUpgradeRepresentative008_fifteen_checked⟩

/-- Escalation code for representative 009. -/
def oneOneThreeUpgradeRepresentative009Code : OneOneThreeUpgradeCode :=
  (4, 5, 8)

/-- Finite witness vectors for representative 009. -/
def oneOneThreeUpgradeRepresentative009Witnesses : Fin 11 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 2, 2, 1], ![0, 0, 3, 1], ![2, 4, 2, 1],
    ![0, 6, -1, 1], ![0, 2, 4, 1], ![2, 7, -1, 1], ![0, 8, 0, 1], ![0, 2, -5, 1],
    ![0, 0, 0, 0]]

theorem oneOneThreeUpgradeRepresentative009_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative009Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative009_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative009Code
        oneOneThreeUpgradeRepresentative009Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 009. -/
def oneOneThreeUpgradeRepresentative009 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative009Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative009_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative009Witnesses
  checked := oneOneThreeUpgradeRepresentative009_checked

theorem oneOneThreeUpgradeRepresentative009_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative009Code)
        ![0, 2, -1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative009_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative009Code) :=
  oneOneThreeUpgradeRepresentative009.universal_of_fifteen
    ⟨![0, 2, -1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative009Code)
            ![0, 2, -1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative009_fifteen_checked⟩

/-- Escalation code for representative 010. -/
def oneOneThreeUpgradeRepresentative010Code : OneOneThreeUpgradeCode :=
  (4, 5, 9)

/-- Finite witness vectors for representative 010. -/
def oneOneThreeUpgradeRepresentative010Witnesses : Fin 91 → (Fin 4 → ℤ) :=
  Fin.append
    (Fin.append
      (Fin.append
        (![![0, 0, 0, 1], ![0, 0, 0, 0], ![2, 0, 2, 1], ![1, 1, -3, 1], ![0, 2, 3, 1],
          ![1, 0, -4, 1], ![0, 1, 4, 1], ![3, 1, 4, 1], ![0, 1, -5, 1], ![1, 0, 5, 1],
          ![0, 4, -5, 1]])
        (![![3, 4, -5, 1], ![0, 2, -6, 1], ![1, 1, 6, 1], ![0, 3, 6, 1], ![1, 4, 6, 1],
          ![0, 5, 6, 1], ![1, 3, -7, 1], ![0, 10, 4, 1], ![1, 5, -7, 1], ![0, 10, -5, 1],
          ![3, 10, -5, 1]]))
      (Fin.append
        (![![4, 6, -7, 1], ![1, 2, 8, 1], ![2, 3, 8, 1], ![1, 10, 6, 1], ![0, 0, -9, 1],
          ![1, 6, 8, 1], ![0, 0, 9, 1], ![3, 0, 9, 1], ![0, 12, 6, 1], ![3, 12, 6, 1],
          ![2, 13, -6, 1]])
        (![![1, 2, -10, 1], ![0, 8, -9, 1], ![3, 8, -9, 1], ![0, 8, 9, 1], ![1, 6, -10, 1],
          ![0, 9, 9, 1], ![1, 14, -7, 1], ![2, 12, 8, 1], ![5, 10, -9, 1], ![2, 0, 11, 1],
          ![1, 3, 11, 1], ![4, 2, 11, 1]])))
    (Fin.append
      (Fin.append
        (![![1, 5, 11, 1], ![2, 14, 8, 1], ![1, 1, -12, 1], ![0, 3, -12, 1], ![1, 4, -12, 1],
          ![0, 2, 12, 1], ![3, 2, 12, 1], ![2, 4, 12, 1], ![1, 7, -12, 1], ![0, 6, 12, 1],
          ![1, 0, -13, 1]])
        (![![2, 2, -13, 1], ![7, 4, 12, 1], ![0, 1, 13, 1], ![1, 10, -12, 1], ![0, 4, 13, 1],
          ![3, 4, 13, 1], ![0, 17, 9, 1], ![1, 8, -13, 1], ![0, 1, -14, 1], ![1, 9, -13, 1],
          ![0, 4, -14, 1], ![1, 0, 14, 1]]))
      (Fin.append
        (![![2, 2, 14, 1], ![1, 20, 8, 1], ![0, 7, -14, 1], ![3, 7, -14, 1], ![2, 6, 14, 1],
          ![5, 5, 14, 1], ![0, 2, -15, 1], ![1, 8, 14, 1], ![0, 10, -14, 1], ![1, 1, 15, 1],
          ![0, 3, 15, 1]])
        (![![1, 4, 15, 1], ![0, 5, 15, 1], ![3, 5, 15, 1], ![2, 11, 14, 1], ![1, 7, 15, 1],
          ![0, 13, -14, 1], ![1, 3, -16, 1], ![2, 10, -15, 1], ![1, 5, -16, 1], ![0, 11, -15, 1],
          ![1, 10, 15, 1], ![4, 6, -16, 1]])))

theorem oneOneThreeUpgradeRepresentative010_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative010Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative010_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative010Code
        oneOneThreeUpgradeRepresentative010Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 010. -/
def oneOneThreeUpgradeRepresentative010 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative010Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative010_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative010Witnesses
  checked := oneOneThreeUpgradeRepresentative010_checked

theorem oneOneThreeUpgradeRepresentative010_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative010Code)
        ![1, 2, -1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative010_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative010Code) :=
  oneOneThreeUpgradeRepresentative010.universal_of_fifteen
    ⟨![1, 2, -1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative010Code)
            ![1, 2, -1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative010_fifteen_checked⟩

/-- Escalation code for representative 011. -/
def oneOneThreeUpgradeRepresentative011Code : OneOneThreeUpgradeCode :=
  (4, 5, 10)

/-- Finite witness vectors for representative 011. -/
def oneOneThreeUpgradeRepresentative011Witnesses : Fin 87 → (Fin 4 → ℤ) :=
  Fin.append
    (Fin.append
      (Fin.append
        (![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 1, 2, 1], ![0, 2, -3, 1], ![0, 4, 2, 1],
          ![0, 3, 3, 1], ![1, 4, 3, 1], ![0, 5, 3, 1], ![0, 7, 2, 1], ![1, 8, -2, 1]])
        (![![0, 9, 0, 1], ![1, 1, -6, 1], ![0, 3, -6, 1], ![1, 4, -6, 1], ![0, 2, 6, 1],
          ![0, 1, -7, 1], ![1, 10, 3, 1], ![0, 4, -7, 1], ![0, 6, 6, 1], ![2, 2, 7, 1],
          ![2, 0, -8, 1]]))
      (Fin.append
        (![![0, 7, -7, 1], ![0, 13, 2, 1], ![1, 5, -8, 1], ![1, 13, 3, 1], ![0, 0, -9, 1],
          ![1, 8, 7, 1], ![0, 10, -7, 1], ![0, 11, 6, 1], ![0, 0, 9, 1], ![2, 9, -8, 1],
          ![1, 13, -6, 1]])
        (![![0, 16, 2, 1], ![0, 8, -9, 1], ![0, 14, -6, 1], ![0, 9, -9, 1], ![2, 0, 10, 1],
          ![0, 8, 9, 1], ![0, 18, 0, 1], ![0, 9, 9, 1], ![0, 15, 6, 1], ![1, 16, -6, 1],
          ![4, 6, 10, 1]])))
    (Fin.append
      (Fin.append
        (![![0, 1, 11, 1], ![0, 19, 2, 1], ![0, 4, 11, 1], ![0, 2, -12, 1], ![3, 2, -12, 1],
          ![1, 9, -11, 1], ![0, 7, 11, 1], ![0, 6, -12, 1], ![1, 1, 12, 1], ![0, 3, 12, 1],
          ![1, 4, 12, 1]])
        (![![0, 5, 12, 1], ![0, 10, 11, 1], ![1, 18, 7, 1], ![0, 19, -7, 1], ![0, 22, 2, 1],
          ![0, 17, -9, 1], ![0, 11, -12, 1], ![2, 3, 13, 1], ![0, 21, -6, 1], ![0, 13, 11, 1],
          ![1, 6, 13, 1]]))
      (Fin.append
        (![![0, 23, 3, 1], ![2, 5, -14, 1], ![0, 18, 9, 1], ![0, 12, 12, 1], ![0, 24, -3, 1],
          ![2, 17, 10, 1], ![0, 22, -7, 1], ![0, 15, -12, 1], ![0, 3, -15, 1], ![0, 14, 12, 1],
          ![0, 5, -15, 1]])
        (![![1, 18, -11, 1], ![1, 11, -14, 1], ![0, 26, 0, 1], ![0, 2, 15, 1], ![0, 24, 6, 1],
          ![1, 16, 12, 1], ![0, 1, -16, 1], ![0, 6, 15, 1], ![0, 4, -16, 1], ![0, 19, 11, 1],
          ![1, 15, 13, 1]])))

theorem oneOneThreeUpgradeRepresentative011_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative011Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative011_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative011Code
        oneOneThreeUpgradeRepresentative011Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 011. -/
def oneOneThreeUpgradeRepresentative011 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative011Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative011_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative011Witnesses
  checked := oneOneThreeUpgradeRepresentative011_checked

theorem oneOneThreeUpgradeRepresentative011_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative011Code)
        ![1, 0, -2, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative011_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative011Code) :=
  oneOneThreeUpgradeRepresentative011.universal_of_fifteen
    ⟨![1, 0, -2, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative011Code)
            ![1, 0, -2, 1]).symm.trans
        oneOneThreeUpgradeRepresentative011_fifteen_checked⟩

/-- Escalation code for representative 012. -/
def oneOneThreeUpgradeRepresentative012Code : OneOneThreeUpgradeCode :=
  (4, 5, 11)

/-- Finite witness vectors for representative 012. -/
def oneOneThreeUpgradeRepresentative012Witnesses : Fin 9 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, -3, 1], ![1, 4, 1, 1], ![0, 0, -4, 1],
    ![3, 0, -4, 1], ![4, 1, -4, 1], ![1, 1, 4, 1], ![0, 3, 4, 1]]

theorem oneOneThreeUpgradeRepresentative012_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative012Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative012_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative012Code
        oneOneThreeUpgradeRepresentative012Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 012. -/
def oneOneThreeUpgradeRepresentative012 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative012Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative012_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative012Witnesses
  checked := oneOneThreeUpgradeRepresentative012_checked

theorem oneOneThreeUpgradeRepresentative012_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative012Code)
        ![1, 1, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative012_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative012Code) :=
  oneOneThreeUpgradeRepresentative012.universal_of_fifteen
    ⟨![1, 1, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative012Code)
            ![1, 1, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative012_fifteen_checked⟩

/-- Escalation code for representative 013. -/
def oneOneThreeUpgradeRepresentative013Code : OneOneThreeUpgradeCode :=
  (4, 5, 12)

/-- Finite witness vectors for representative 013. -/
def oneOneThreeUpgradeRepresentative013Witnesses : Fin 71 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![1, 1, -3, 1], ![0, 3, -3, 1], ![1, 4, -3, 1],
    ![0, 2, 3, 1], ![2, 5, 2, 1], ![0, 7, 1, 1], ![0, 8, 0, 1], ![0, 6, 3, 1],
    ![0, 2, -6, 1], ![2, 0, 5, 1], ![1, 3, 5, 1], ![0, 10, 1, 1], ![0, 6, -6, 1],
    ![1, 1, 6, 1], ![0, 3, 6, 1], ![1, 4, 6, 1], ![0, 1, -8, 1], ![0, 11, 3, 1],
    ![0, 4, -8, 1], ![0, 13, 1, 1], ![1, 13, -3, 1], ![0, 0, -9, 1], ![0, 7, -8, 1],
    ![0, 14, -3, 1], ![2, 2, 8, 1], ![1, 10, 6, 1], ![1, 11, -7, 1], ![1, 0, -10, 1],
    ![0, 10, -8, 1], ![0, 0, 9, 1], ![0, 12, 6, 1], ![0, 9, -9, 1], ![0, 17, 0, 1],
    ![1, 9, 8, 1], ![0, 15, -6, 1], ![1, 8, -10, 1], ![0, 1, 10, 1], ![0, 8, 9, 1],
    ![0, 4, 10, 1], ![0, 9, 9, 1], ![2, 18, -4, 1], ![0, 19, 1, 1], ![0, 3, -12, 1],
    ![1, 4, -12, 1], ![0, 5, -12, 1], ![2, 3, 11, 1], ![0, 16, -8, 1], ![1, 7, -12, 1],
    ![0, 10, 10, 1], ![0, 20, 3, 1], ![1, 3, -13, 1], ![0, 21, -3, 1], ![0, 2, 12, 1],
    ![1, 10, -12, 1], ![0, 20, -6, 1], ![0, 17, -9, 1], ![0, 6, 12, 1], ![1, 17, 8, 1],
    ![0, 12, -12, 1], ![0, 18, -9, 1], ![1, 21, 5, 1], ![0, 23, -3, 1], ![2, 23, 2, 1],
    ![0, 17, 9, 1], ![0, 14, -12, 1], ![1, 18, -10, 1], ![0, 11, 12, 1], ![0, 2, -15, 1],
    ![3, 2, -15, 1]]

theorem oneOneThreeUpgradeRepresentative013_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative013Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative013_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative013Code
        oneOneThreeUpgradeRepresentative013Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 013. -/
def oneOneThreeUpgradeRepresentative013 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative013Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative013_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative013Witnesses
  checked := oneOneThreeUpgradeRepresentative013_checked

theorem oneOneThreeUpgradeRepresentative013_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative013Code)
        ![0, 1, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative013_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative013Code) :=
  oneOneThreeUpgradeRepresentative013.universal_of_fifteen
    ⟨![0, 1, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative013Code)
            ![0, 1, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative013_fifteen_checked⟩

/-- Escalation code for representative 014. -/
def oneOneThreeUpgradeRepresentative014Code : OneOneThreeUpgradeCode :=
  (4, 5, 13)

/-- Finite witness vectors for representative 014. -/
def oneOneThreeUpgradeRepresentative014Witnesses : Fin 59 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 2, -3, 1], ![3, 2, -3, 1], ![2, 4, -3, 1],
    ![1, 1, 3, 1], ![0, 3, 3, 1], ![1, 3, -5, 1], ![0, 5, 3, 1], ![1, 1, -6, 1],
    ![0, 3, -6, 1], ![1, 4, -6, 1], ![0, 5, -6, 1], ![3, 5, -6, 1], ![2, 8, -5, 1],
    ![1, 7, -6, 1], ![0, 2, 6, 1], ![1, 0, -8, 1], ![2, 2, -8, 1], ![7, 8, -5, 1],
    ![0, 6, 6, 1], ![1, 2, 7, 1], ![0, 0, -9, 1], ![1, 12, -5, 1], ![2, 5, 7, 1],
    ![1, 6, 7, 1], ![0, 1, 8, 1], ![1, 9, -8, 1], ![0, 1, -10, 1], ![1, 13, -6, 1],
    ![0, 4, -10, 1], ![1, 14, 4, 1], ![0, 0, 9, 1], ![3, 0, 9, 1], ![0, 7, -10, 1],
    ![1, 2, -11, 1], ![2, 3, -11, 1], ![5, 0, -11, 1], ![0, 10, 8, 1], ![1, 0, 10, 1],
    ![0, 8, 9, 1], ![3, 8, 9, 1], ![0, 2, -12, 1], ![3, 2, -12, 1], ![2, 4, -12, 1],
    ![5, 5, 10, 1], ![0, 6, -12, 1], ![1, 8, 10, 1], ![0, 13, -10, 1], ![1, 9, 10, 1],
    ![6, 6, -12, 1], ![1, 17, -8, 1], ![2, 12, -11, 1], ![7, 7, -12, 1], ![2, 10, -12, 1],
    ![1, 1, 12, 1], ![0, 3, 12, 1], ![1, 4, 12, 1], ![0, 5, 12, 1]]

theorem oneOneThreeUpgradeRepresentative014_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative014Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative014_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative014Code
        oneOneThreeUpgradeRepresentative014Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 014. -/
def oneOneThreeUpgradeRepresentative014 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative014Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative014_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative014Witnesses
  checked := oneOneThreeUpgradeRepresentative014_checked

theorem oneOneThreeUpgradeRepresentative014_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative014Code)
        ![1, 0, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative014_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative014Code) :=
  oneOneThreeUpgradeRepresentative014.universal_of_fifteen
    ⟨![1, 0, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative014Code)
            ![1, 0, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative014_fifteen_checked⟩

/-- Escalation code for representative 015. -/
def oneOneThreeUpgradeRepresentative015Code : OneOneThreeUpgradeCode :=
  (4, 5, 14)

/-- Finite witness vectors for representative 015. -/
def oneOneThreeUpgradeRepresentative015Witnesses : Fin 5 → (Fin 4 → ℤ) :=
  ![![0, 0, -2, 1], ![0, 0, 0, 0], ![1, 4, -1, 1], ![0, 5, -1, 1], ![0, 3, 2, 1]]

theorem oneOneThreeUpgradeRepresentative015_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative015Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative015_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative015Code
        oneOneThreeUpgradeRepresentative015Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 015. -/
def oneOneThreeUpgradeRepresentative015 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative015Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative015_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative015Witnesses
  checked := oneOneThreeUpgradeRepresentative015_checked

theorem oneOneThreeUpgradeRepresentative015_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative015Code)
        ![0, 0, 1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative015_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative015Code) :=
  oneOneThreeUpgradeRepresentative015.universal_of_fifteen
    ⟨![0, 0, 1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative015Code)
            ![0, 0, 1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative015_fifteen_checked⟩

/-- Escalation code for representative 016. -/
def oneOneThreeUpgradeRepresentative016Code : OneOneThreeUpgradeCode :=
  (4, 5, 15)

/-- Finite witness vectors for representative 016. -/
def oneOneThreeUpgradeRepresentative016Witnesses : Fin 27 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 3, -3, 1], ![1, 0, 2, 1], ![0, 5, -3, 1],
    ![3, 5, -3, 1], ![0, 2, 3, 1], ![1, 6, -4, 1], ![0, 2, -6, 1], ![3, 2, -6, 1],
    ![0, 6, 3, 1], ![1, 0, -7, 1], ![0, 6, -6, 1], ![1, 2, 5, 1], ![2, 3, 5, 1],
    ![5, 0, 5, 1], ![2, 5, 5, 1], ![1, 1, 6, 1], ![0, 3, 6, 1], ![1, 4, 6, 1],
    ![0, 0, -9, 1], ![1, 9, -7, 1], ![0, 1, 7, 1], ![1, 7, 6, 1], ![0, 4, 7, 1],
    ![3, 4, 7, 1], ![2, 0, -10, 1]]

theorem oneOneThreeUpgradeRepresentative016_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative016Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative016_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative016Code
        oneOneThreeUpgradeRepresentative016Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 016. -/
def oneOneThreeUpgradeRepresentative016 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative016Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative016_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative016Witnesses
  checked := oneOneThreeUpgradeRepresentative016_checked

theorem oneOneThreeUpgradeRepresentative016_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative016Code)
        ![1, 1, -3, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative016_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative016Code) :=
  oneOneThreeUpgradeRepresentative016.universal_of_fifteen
    ⟨![1, 1, -3, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative016Code)
            ![1, 1, -3, 1]).symm.trans
        oneOneThreeUpgradeRepresentative016_fifteen_checked⟩

/-- Escalation code for representative 017. -/
def oneOneThreeUpgradeRepresentative017Code : OneOneThreeUpgradeCode :=
  (4, 5, 16)

/-- Finite witness vectors for representative 017. -/
def oneOneThreeUpgradeRepresentative017Witnesses : Fin 7 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 1, -4, 1], ![1, 5, -2, 1], ![0, 4, -4, 1],
    ![0, 6, -3, 1], ![1, 1, 3, 1]]

theorem oneOneThreeUpgradeRepresentative017_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative017Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative017_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative017Code
        oneOneThreeUpgradeRepresentative017Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 017. -/
def oneOneThreeUpgradeRepresentative017 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative017Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative017_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative017Witnesses
  checked := oneOneThreeUpgradeRepresentative017_checked

theorem oneOneThreeUpgradeRepresentative017_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative017Code)
        ![0, 2, -3, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative017_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative017Code) :=
  oneOneThreeUpgradeRepresentative017.universal_of_fifteen
    ⟨![0, 2, -3, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative017Code)
            ![0, 2, -3, 1]).symm.trans
        oneOneThreeUpgradeRepresentative017_fifteen_checked⟩

/-- Escalation code for representative 018. -/
def oneOneThreeUpgradeRepresentative018Code : OneOneThreeUpgradeCode :=
  (4, 6, 8)

/-- Finite witness vectors for representative 018. -/
def oneOneThreeUpgradeRepresentative018Witnesses : Fin 3 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]]

theorem oneOneThreeUpgradeRepresentative018_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative018Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative018_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative018Code
        oneOneThreeUpgradeRepresentative018Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 018. -/
def oneOneThreeUpgradeRepresentative018 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative018Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative018_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative018Witnesses
  checked := oneOneThreeUpgradeRepresentative018_checked

theorem oneOneThreeUpgradeRepresentative018_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative018Code)
        ![1, 2, 0, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative018_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative018Code) :=
  oneOneThreeUpgradeRepresentative018.universal_of_fifteen
    ⟨![1, 2, 0, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative018Code)
            ![1, 2, 0, 1]).symm.trans
        oneOneThreeUpgradeRepresentative018_fifteen_checked⟩

/-- Escalation code for representative 019. -/
def oneOneThreeUpgradeRepresentative019Code : OneOneThreeUpgradeCode :=
  (4, 6, 9)

/-- Finite witness vectors for representative 019. -/
def oneOneThreeUpgradeRepresentative019Witnesses : Fin 79 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 2, -2, 1], ![0, 1, -3, 1], ![1, 5, 0, 1],
    ![0, 3, 3, 1], ![0, 4, 3, 1], ![0, 7, 0, 1], ![0, 6, -3, 1], ![1, 0, 5, 1],
    ![0, 8, -2, 1], ![0, 9, 0, 1], ![1, 7, -4, 1], ![0, 1, 6, 1], ![0, 4, -6, 1],
    ![1, 10, 2, 1], ![0, 10, -3, 1], ![0, -1, 7, 1], ![0, 2, 7, 1], ![1, 12, -1, 1],
    ![1, 9, 5, 1], ![0, 5, 7, 1], ![0, 12, 3, 1], ![2, 1, 8, 1], ![1, 3, 8, 1],
    ![0, 13, 3, 1], ![0, 0, -9, 1], ![1, 2, -9, 1], ![0, 0, 9, 1], ![1, 2, 9, 1],
    ![0, 12, -6, 1], ![0, 15, -3, 1], ![0, 16, 0, 1], ![0, 7, -9, 1], ![1, 3, -10, 1],
    ![0, 7, 9, 1], ![1, 17, 0, 1], ![0, 9, -9, 1], ![2, 6, -10, 1], ![0, -1, -11, 1],
    ![0, 2, -11, 1], ![0, 15, 6, 1], ![0, 14, 7, 1], ![0, 5, -11, 1], ![1, 11, 9, 1],
    ![1, 18, -4, 1], ![1, 19, 2, 1], ![0, 1, -12, 1], ![0, 8, -11, 1], ![1, 18, 5, 1],
    ![0, 20, -2, 1], ![0, 3, 12, 1], ![0, 4, 12, 1], ![0, 17, 7, 1], ![1, 13, -10, 1],
    ![0, 11, -11, 1], ![2, 8, -12, 1], ![0, 19, 6, 1], ![0, 16, -9, 1], ![1, 22, -1, 1],
    ![0, 10, -12, 1], ![2, 15, -10, 1], ![0, 22, 3, 1], ![2, 11, -12, 1],
    ![0, 14, -11, 1], ![0, 21, -6, 1], ![0, 18, -9, 1], ![1, 0, 14, 1], ![0, 12, 12, 1],
    ![2, 3, 14, 1], ![0, 22, -6, 1], ![0, 13, 12, 1], ![0, 24, -3, 1], ![3, 24, -3, 1],
    ![1, 7, 14, 1], ![0, 3, -15, 1], ![0, 4, -15, 1], ![0, 1, 15, 1], ![1, 9, 14, 1]]

theorem oneOneThreeUpgradeRepresentative019_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative019Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative019_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative019Code
        oneOneThreeUpgradeRepresentative019Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 019. -/
def oneOneThreeUpgradeRepresentative019 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative019Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative019_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative019Witnesses
  checked := oneOneThreeUpgradeRepresentative019_checked

theorem oneOneThreeUpgradeRepresentative019_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative019Code)
        ![0, -1, -2, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative019_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative019Code) :=
  oneOneThreeUpgradeRepresentative019.universal_of_fifteen
    ⟨![0, -1, -2, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative019Code)
            ![0, -1, -2, 1]).symm.trans
        oneOneThreeUpgradeRepresentative019_fifteen_checked⟩

/-- Escalation code for representative 020. -/
def oneOneThreeUpgradeRepresentative020Code : OneOneThreeUpgradeCode :=
  (4, 6, 10)

/-- Finite witness vectors for representative 020. -/
def oneOneThreeUpgradeRepresentative020Witnesses : Fin 19 → (Fin 4 → ℤ) :=
  ![![0, -1, -1, 1], ![0, 0, 0, 0], ![3, 2, -1, 1], ![2, 3, -2, 1], ![0, 1, 3, 1],
    ![0, 4, -3, 1], ![1, 6, 1, 1], ![0, 7, 0, 1], ![1, 3, 4, 1], ![0, 6, 3, 1],
    ![1, 4, -5, 1], ![0, 1, -6, 1], ![1, 9, -2, 1], ![2, 6, -5, 1], ![1, 10, 1, 1],
    ![0, 3, 6, 1], ![0, 4, 6, 1], ![0, 10, 3, 1], ![1, 0, 7, 1]]

theorem oneOneThreeUpgradeRepresentative020_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative020Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative020_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative020Code
        oneOneThreeUpgradeRepresentative020Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 020. -/
def oneOneThreeUpgradeRepresentative020 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative020Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative020_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative020Witnesses
  checked := oneOneThreeUpgradeRepresentative020_checked

theorem oneOneThreeUpgradeRepresentative020_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative020Code)
        ![0, 2, -1, 1] =
      15 :=
  by decide +kernel

theorem oneOneThreeUpgradeRepresentative020_universal :
    Universal (oneOneThreeUpgradeForm oneOneThreeUpgradeRepresentative020Code) :=
  oneOneThreeUpgradeRepresentative020.universal_of_fifteen
    ⟨![0, 2, -1, 1],
      (matrixValue_eq_form
            (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative020Code)
            ![0, 2, -1, 1]).symm.trans
        oneOneThreeUpgradeRepresentative020_fifteen_checked⟩

/-- Escalation code for representative 021. -/
def oneOneThreeUpgradeRepresentative021Code : OneOneThreeUpgradeCode :=
  (4, 6, 11)

/-- Finite witness vectors for representative 021. -/
def oneOneThreeUpgradeRepresentative021Witnesses : Fin 8 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, -3, 1], ![1, 2, -3, 1], ![0, 0, -4, 1],
    ![1, 2, -4, 1], ![0, 6, 1, 1], ![0, 0, 0, 0]]

theorem oneOneThreeUpgradeRepresentative021_tail_checked :
    oneOneThreeUpgradeTailCheck oneOneThreeUpgradeRepresentative021Code = true := by
  decide +kernel

theorem oneOneThreeUpgradeRepresentative021_checked :
    oneOneThreeUpgradeWitnessCheck oneOneThreeUpgradeRepresentative021Code
        oneOneThreeUpgradeRepresentative021Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 021. -/
def oneOneThreeUpgradeRepresentative021 : OneOneThreeUpgradeCertificate
    where
  code := oneOneThreeUpgradeRepresentative021Code
  valid := by decide +kernel
  tail_checked := oneOneThreeUpgradeRepresentative021_tail_checked
  witnesses := oneOneThreeUpgradeRepresentative021Witnesses
  checked := oneOneThreeUpgradeRepresentative021_checked

theorem oneOneThreeUpgradeRepresentative021_fifteen_checked :
    matrixValue (oneOneThreeUpgradeMatrix oneOneThreeUpgradeRepresentative021Code)
        ![0, 1, 1, 1] =
      15 :=
  by decide +kernel

end Freely290
