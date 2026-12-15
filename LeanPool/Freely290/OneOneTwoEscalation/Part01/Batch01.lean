/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.FiniteCoordinateCheck
public import LeanPool.Freely290.CheckedWitnessBlocks
public import LeanPool.Freely290.RegularTernaryTail

/-! # Universal positive truant-fourteen extensions of the 112 seed

The coefficient box has 2477 positive raw codes, covered by 226 signed
representatives. Each representative has a checked `diag(1,1,2,m)` subform
with `16 ∤ m`. Only the finite initial values congruent to 14 modulo 16
need additional witnesses; the regular 112 theorem supplies the others.
-/


@[expose] public section

namespace Freely290

/-- The finite indices used in the one one two upgrade table. -/
abbrev OneOneTwoUpgradeCode :=
  Fin 15 × Fin 15 × Fin 21

/-- The one one two upgrade a data used in the quadratic-form certificates. -/
def oneOneTwoUpgradeA (c : OneOneTwoUpgradeCode) : Fin 3 → ℤ :=
  ![(c.1.val : ℤ) - 7, (c.2.1.val : ℤ) - 7, (c.2.2.val : ℤ) - 10]

/-- The one one two upgrade delta data used in the quadratic-form certificates. -/
def oneOneTwoUpgradeDelta (c : OneOneTwoUpgradeCode) : ℤ :=
  112 - 2 * oneOneTwoUpgradeA c 0 ^ 2 - 2 * oneOneTwoUpgradeA c 1 ^ 2 -
    oneOneTwoUpgradeA c 2 ^ 2

/-- The condition checked during replay of the one one two upgrade certificate. -/
def OneOneTwoUpgradeValid (c : OneOneTwoUpgradeCode) : Prop :=
  0 < oneOneTwoUpgradeDelta c

instance (c : OneOneTwoUpgradeCode) : Decidable (OneOneTwoUpgradeValid c) :=
  inferInstanceAs (Decidable (0 < oneOneTwoUpgradeDelta c))

/-- The finite indices used in the valid one one two upgrade table. -/
abbrev ValidOneOneTwoUpgradeCode :=
  { c : OneOneTwoUpgradeCode // OneOneTwoUpgradeValid c }

theorem oneOneTwoUpgradeCode_card : Fintype.card OneOneTwoUpgradeCode = 4725 := by
  norm_num [OneOneTwoUpgradeCode, Fintype.card_prod]

theorem validOneOneTwoUpgradeCode_card : Fintype.card ValidOneOneTwoUpgradeCode = 2477 := by
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  decide +kernel

/-- The integral matrix for the one one two upgrade computation. -/
def oneOneTwoUpgradeMatrix (c : OneOneTwoUpgradeCode) : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, oneOneTwoUpgradeA c 0], ![0, 1, 0, oneOneTwoUpgradeA c 1],
    ![0, 0, 2, oneOneTwoUpgradeA c 2], ![0, 0, 0, 14]]

/-- The integral quadratic form used for one one two upgrade form. -/
def oneOneTwoUpgradeForm (c : OneOneTwoUpgradeCode) : QuadraticForm ℤ (Fin 4 → ℤ) :=
  (oneOneTwoUpgradeMatrix c).toQuadraticForm'

theorem oneOneTwoUpgradeForm_apply (c : OneOneTwoUpgradeCode) (u : Fin 4 → ℤ) :
    oneOneTwoUpgradeForm c u =
      u 0 ^ 2 + u 1 ^ 2 + 2 * u 2 ^ 2 + 14 * u 3 ^ 2 + oneOneTwoUpgradeA c 0 * u 0 * u 3 +
          oneOneTwoUpgradeA c 1 * u 1 * u 3 +
        oneOneTwoUpgradeA c 2 * u 2 * u 3 :=
  by
  rw [oneOneTwoUpgradeForm, ← matrixValue_eq_form]
  simp [matrixValue, oneOneTwoUpgradeMatrix, Fin.sum_univ_succ, pow_two]
  ring

theorem oneOneTwoUpgrade_represents_of_seed {c : OneOneTwoUpgradeCode} {n : ℕ}
    (h : Represents oneOneTwo n) : Represents (oneOneTwoUpgradeForm c) n :=
  by
  obtain ⟨x, hx⟩ := h
  refine ⟨![x 0, x 1, x 2, 0], ?_⟩
  rw [oneOneTwoUpgradeForm_apply]
  simpa [oneOneTwo_apply] using hx

/-- The smallest positive fourth coordinate making the orthogonal column integral. -/
def oneOneTwoUpgradeOrthogonalStep (c : OneOneTwoUpgradeCode) : ℤ :=
  if
      oneOneTwoUpgradeA c 0 % 2 = 0 ∧
        oneOneTwoUpgradeA c 1 % 2 = 0 ∧ oneOneTwoUpgradeA c 2 % 4 = 0 then
    1
  else if oneOneTwoUpgradeA c 2 % 2 = 0 then 2 else 4

/-- The one one two upgrade tail coefficient data used in the quadratic-form certificates. -/
def oneOneTwoUpgradeTailCoefficient (c : OneOneTwoUpgradeCode) : ℕ :=
  (oneOneTwoUpgradeDelta c * oneOneTwoUpgradeOrthogonalStep c ^ 2 / 8).toNat

/-- The orthogonal-tail input or witness data for one one two upgrade orthogonal change. -/
def oneOneTwoUpgradeOrthogonalChange (c : OneOneTwoUpgradeCode) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -(oneOneTwoUpgradeA c 0 * oneOneTwoUpgradeOrthogonalStep c) / 2],
    ![0, 1, 0, -(oneOneTwoUpgradeA c 1 * oneOneTwoUpgradeOrthogonalStep c) / 2],
    ![0, 0, 1, -(oneOneTwoUpgradeA c 2 * oneOneTwoUpgradeOrthogonalStep c) / 4],
    ![0, 0, 0, oneOneTwoUpgradeOrthogonalStep c]]

/-- The condition checked during replay of the one one two upgrade tail certificate. -/
def oneOneTwoUpgradeTailCheck (c : OneOneTwoUpgradeCode) : Bool :=
  decide
    (0 < oneOneTwoUpgradeTailCoefficient c ∧
      oneOneTwoUpgradeTailCoefficient c ≤ 222 ∧
        ¬16 ∣ oneOneTwoUpgradeTailCoefficient c ∧
          matrixSubformCheck (oneOneTwoUpgradeMatrix c)
              (oneOneTwoPlusMatrix (oneOneTwoUpgradeTailCoefficient c))
              (oneOneTwoUpgradeOrthogonalChange c) =
            true)

/-- The finite witnesses cover just the extra residue needed beyond the 112 seed. -/
def oneOneTwoUpgradeWitnessCheck (c : OneOneTwoUpgradeCode)
    (w : Fin (oneOneTwoUpgradeTailCoefficient c / 4 + 1) → (Fin 4 → ℤ)) : Bool :=
  coordinateAllDecision fun k : Fin (oneOneTwoUpgradeTailCoefficient c / 4 + 1) ↦
    decide (16 * k.val + 14 ≤ 4 * oneOneTwoUpgradeTailCoefficient c →
        matrixValueForReplay (oneOneTwoUpgradeMatrix c) (w k) = ((16 * k.val + 14 : ℕ) : ℤ))

theorem oneOneTwoUpgradeWitnessCheck_sound {c : OneOneTwoUpgradeCode}
    {w : Fin (oneOneTwoUpgradeTailCoefficient c / 4 + 1) → (Fin 4 → ℤ)}
    (h : oneOneTwoUpgradeWitnessCheck c w = true) :
    Checks (oneOneTwoUpgradeForm c)
      (squarefreeTests (4 * oneOneTwoUpgradeTailCoefficient c)) :=
  by
  have hw :
    ∀ k : Fin (oneOneTwoUpgradeTailCoefficient c / 4 + 1),
      16 * k.val + 14 ≤ 4 * oneOneTwoUpgradeTailCoefficient c →
        matrixValue (oneOneTwoUpgradeMatrix c) (w k) = ((16 * k.val + 14 : ℕ) : ℤ) :=
    by
      have checked := of_coordinateAllDecision_eq_true h
      simpa only [matrixValueForReplay_eq_value] using checked
  intro n hn
  obtain ⟨hmem, hs⟩ := Finset.mem_filter.mp hn
  have hle := (Finset.mem_Icc.mp hmem).2
  by_cases h14 : n % 16 = 14
  · let k : Fin (oneOneTwoUpgradeTailCoefficient c / 4 + 1) := ⟨n / 16, by omega⟩
    have hb : 16 * k.val + 14 ≤ 4 * oneOneTwoUpgradeTailCoefficient c :=
      by
      dsimp [k]
      omega
    have heq : 16 * k.val + 14 = n := by
      dsimp [k]
      omega
    refine ⟨w k, (matrixValue_eq_form (oneOneTwoUpgradeMatrix c) (w k)).symm.trans ?_⟩
    rw [hw k hb, heq]
  · exact
      oneOneTwoUpgrade_represents_of_seed
        (squarefree_oneOneTwo_of_mod_sixteen_ne_fourteen hs h14)

/-- The data used to verify one one two upgrade certificate. -/
abbrev OneOneTwoUpgradeCertificate :=
  CheckedTailWitnessVector OneOneTwoUpgradeCode (Fin 4 → ℤ)
    OneOneTwoUpgradeValid oneOneTwoUpgradeTailCheck
    (fun code => oneOneTwoUpgradeTailCoefficient code / 4 + 1) oneOneTwoUpgradeWitnessCheck

theorem OneOneTwoUpgradeCertificate.universal (C : OneOneTwoUpgradeCertificate) :
    Universal (oneOneTwoUpgradeForm C.code) :=
  by
  have h :
    0 < oneOneTwoUpgradeTailCoefficient C.code ∧
      oneOneTwoUpgradeTailCoefficient C.code ≤ 222 ∧
        ¬16 ∣ oneOneTwoUpgradeTailCoefficient C.code ∧
          matrixSubformCheck (oneOneTwoUpgradeMatrix C.code)
              (oneOneTwoPlusMatrix (oneOneTwoUpgradeTailCoefficient C.code))
              (oneOneTwoUpgradeOrthogonalChange C.code) =
            true :=
    of_decide_eq_true C.tail_checked
  exact
    universal_of_oneOneTwoPlus_matrix_subform h.1 h.2.2.1 h.2.2.2
      (oneOneTwoUpgradeWitnessCheck_sound C.checked)

-- BEGIN GENERATED CERTIFICATES
/-- Escalation code for representative 000. -/
def oneOneTwoUpgradeRepresentative000Code : OneOneTwoUpgradeCode :=
  (7, 7, 10)

/-- Finite witness vectors for representative 000. -/
def oneOneTwoUpgradeRepresentative000Witnesses : Fin 4 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 4, 0, 1], ![0, 0, 4, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative000_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative000Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative000_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative000Code
        oneOneTwoUpgradeRepresentative000Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 000. -/
def oneOneTwoUpgradeRepresentative000 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative000Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative000_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative000Witnesses
  checked := oneOneTwoUpgradeRepresentative000_checked

/-- Escalation code for representative 001. -/
def oneOneTwoUpgradeRepresentative001Code : OneOneTwoUpgradeCode :=
  (7, 7, 11)

/-- Finite witness vectors for representative 001. -/
def oneOneTwoUpgradeRepresentative001Witnesses : Fin 56 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 1, -3, 1], ![0, 2, -4, 1], ![2, 4, -4, 1], ![0, 3, 5, 1],
    ![0, 5, 5, 1], ![0, 9, -3, 1], ![3, 5, 6, 1], ![0, 10, -4, 1], ![0, 12, 0, 1],
    ![1, 9, 6, 1], ![0, 11, 5, 1], ![1, 1, -10, 1], ![1, 6, 9, 1], ![0, 13, 5, 1],
    ![0, 3, -11, 1], ![0, 5, -11, 1], ![1, 9, -10, 1], ![1, 14, -7, 1], ![0, 2, 12, 1],
    ![2, 4, 12, 1], ![0, 6, 12, 1], ![0, 1, 13, 1], ![1, 4, 13, 1], ![2, 17, -7, 1],
    ![0, 7, 13, 1], ![0, 19, 5, 1], ![0, 9, 13, 1], ![1, 21, -2, 1], ![2, 5, -15, 1],
    ![1, 17, -10, 1], ![0, 0, -16, 1], ![0, 4, -16, 1], ![0, 0, 16, 1], ![0, 4, 16, 1],
    ![0, 8, -16, 1], ![0, 15, 13, 1], ![0, 8, 16, 1], ![1, 16, 13, 1], ![0, 18, 12, 1],
    ![0, 12, -16, 1], ![1, 5, -18, 1], ![0, 12, 16, 1], ![3, 7, -18, 1], ![0, 1, -19, 1],
    ![1, 4, -19, 1], ![1, 27, -2, 1], ![0, 7, -19, 1], ![1, 8, -19, 1], ![0, 2, -20, 1],
    ![1, 13, -18, 1], ![0, 6, -20, 1], ![4, 6, -20, 1], ![1, 12, -19, 1],
    ![3, 15, -18, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative001_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative001Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative001_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative001Code
        oneOneTwoUpgradeRepresentative001Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 001. -/
def oneOneTwoUpgradeRepresentative001 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative001Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative001_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative001Witnesses
  checked := oneOneTwoUpgradeRepresentative001_checked

/-- Escalation code for representative 002. -/
def oneOneTwoUpgradeRepresentative002Code : OneOneTwoUpgradeCode :=
  (7, 7, 12)

/-- Finite witness vectors for representative 002. -/
def oneOneTwoUpgradeRepresentative002Witnesses : Fin 14 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 2, 2, 1], ![2, 2, -4, 1], ![0, 6, 2, 1], ![0, 2, -6, 1],
    ![2, 4, -6, 1], ![0, 6, -6, 1], ![0, 0, -8, 1], ![0, 4, -8, 1], ![0, 0, 8, 1],
    ![0, 4, 8, 1], ![0, 8, -8, 1], ![4, 8, -8, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative002_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative002Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative002_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative002Code
        oneOneTwoUpgradeRepresentative002Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 002. -/
def oneOneTwoUpgradeRepresentative002 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative002Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative002_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative002Witnesses
  checked := oneOneTwoUpgradeRepresentative002_checked

/-- Escalation code for representative 003. -/
def oneOneTwoUpgradeRepresentative003Code : OneOneTwoUpgradeCode :=
  (7, 7, 13)

/-- Finite witness vectors for representative 003. -/
def oneOneTwoUpgradeRepresentative003Witnesses : Fin 52 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 4, 0, 1], ![1, 2, 3, 1], ![0, 2, 4, 1], ![0, 8, 0, 1],
    ![0, 6, 4, 1], ![1, 9, 2, 1], ![2, 2, -8, 1], ![0, 3, 7, 1], ![0, 3, -9, 1],
    ![0, 5, -9, 1], ![1, 11, -6, 1], ![2, 6, 8, 1], ![2, 10, -8, 1], ![0, 15, -1, 1],
    ![0, 11, 7, 1], ![0, 2, -12, 1], ![2, 4, -12, 1], ![0, 6, -12, 1], ![0, 13, -9, 1],
    ![2, 8, -12, 1], ![1, 6, -13, 1], ![0, 10, -12, 1], ![0, 18, 4, 1], ![2, 9, -13, 1],
    ![0, 20, 0, 1], ![1, 19, -6, 1], ![1, 9, -14, 1], ![0, 14, -12, 1], ![0, 0, -16, 1],
    ![0, 4, -16, 1], ![0, 1, 15, 1], ![1, 4, 15, 1], ![0, 1, -17, 1], ![0, 7, 15, 1],
    ![0, 0, 16, 1], ![0, 4, 16, 1], ![1, 8, -17, 1], ![0, 9, -17, 1], ![0, 8, 16, 1],
    ![1, 12, 15, 1], ![2, 20, -12, 1], ![1, 12, -17, 1], ![3, 25, -6, 1], ![0, 12, 16, 1],
    ![0, 15, 15, 1], ![0, 22, -12, 1], ![0, 15, -17, 1], ![2, 27, -5, 1], ![0, 17, 15, 1],
    ![3, 21, -14, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative003_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative003Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative003_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative003Code
        oneOneTwoUpgradeRepresentative003Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 003. -/
def oneOneTwoUpgradeRepresentative003 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative003Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative003_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative003Witnesses
  checked := oneOneTwoUpgradeRepresentative003_checked

/-- Escalation code for representative 004. -/
def oneOneTwoUpgradeRepresentative004Code : OneOneTwoUpgradeCode :=
  (7, 7, 14)

/-- Finite witness vectors for representative 004. -/
def oneOneTwoUpgradeRepresentative004Witnesses : Fin 4 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 2, 1], ![0, 4, 2, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative004_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative004Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative004_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative004Code
        oneOneTwoUpgradeRepresentative004Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 004. -/
def oneOneTwoUpgradeRepresentative004 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative004Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative004_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative004Witnesses
  checked := oneOneTwoUpgradeRepresentative004_checked

/-- Escalation code for representative 005. -/
def oneOneTwoUpgradeRepresentative005Code : OneOneTwoUpgradeCode :=
  (7, 7, 15)

/-- Finite witness vectors for representative 005. -/
def oneOneTwoUpgradeRepresentative005Witnesses : Fin 44 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 2, -4, 1], ![0, 5, 1, 1], ![0, 6, -4, 1], ![0, 1, -7, 1],
    ![1, 2, 5, 1], ![2, 2, -8, 1], ![0, 7, -7, 1], ![0, 11, 1, 1], ![0, 9, -7, 1],
    ![1, 3, -10, 1], ![0, 13, 1, 1], ![1, 2, -11, 1], ![0, 1, 9, 1], ![1, 4, 9, 1],
    ![2, 7, -11, 1], ![0, 7, 9, 1], ![1, 8, 9, 1], ![0, 9, 9, 1], ![2, 15, 5, 1],
    ![1, 13, -10, 1], ![0, 18, -4, 1], ![0, 2, 12, 1], ![0, 19, 1, 1], ![0, 3, -15, 1],
    ![0, 5, -15, 1], ![2, 3, 13, 1], ![0, 0, -16, 1], ![0, 4, -16, 1], ![1, 1, 14, 1],
    ![2, 17, -11, 1], ![0, 8, -16, 1], ![1, 7, 14, 1], ![1, 23, -2, 1], ![0, 13, -15, 1],
    ![1, 1, -18, 1], ![0, 12, -16, 1], ![0, 0, 16, 1], ![0, 4, 16, 1], ![1, 25, -2, 1],
    ![1, 9, -18, 1], ![0, 8, 16, 1], ![0, 3, 17, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative005_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative005Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative005_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative005Code
        oneOneTwoUpgradeRepresentative005Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 005. -/
def oneOneTwoUpgradeRepresentative005 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative005Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative005_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative005Witnesses
  checked := oneOneTwoUpgradeRepresentative005_checked

/-- Escalation code for representative 006. -/
def oneOneTwoUpgradeRepresentative006Code : OneOneTwoUpgradeCode :=
  (7, 7, 16)

/-- Finite witness vectors for representative 006. -/
def oneOneTwoUpgradeRepresentative006Witnesses : Fin 10 → (Fin 4 → ℤ) :=
  ![![0, 0, -3, 1], ![0, 4, -3, 1], ![0, 6, -1, 1], ![2, 6, 1, 1], ![0, 8, -3, 1],
    ![0, 0, 5, 1], ![0, 4, 5, 1], ![0, 2, -9, 1], ![2, 4, -9, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative006_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative006Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative006_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative006Code
        oneOneTwoUpgradeRepresentative006Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 006. -/
def oneOneTwoUpgradeRepresentative006 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative006Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative006_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative006Witnesses
  checked := oneOneTwoUpgradeRepresentative006_checked

/-- Escalation code for representative 007. -/
def oneOneTwoUpgradeRepresentative007Code : OneOneTwoUpgradeCode :=
  (7, 7, 17)

/-- Finite witness vectors for representative 007. -/
def oneOneTwoUpgradeRepresentative007Witnesses : Fin 32 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 1, -5, 1], ![1, 1, -6, 1], ![0, 3, 3, 1], ![0, 2, 4, 1],
    ![1, 7, -6, 1], ![0, 6, 4, 1], ![1, 9, -6, 1], ![2, 5, -9, 1], ![0, 12, 0, 1],
    ![0, 10, 4, 1], ![2, 5, 7, 1], ![1, 13, 2, 1], ![0, 2, -12, 1], ![2, 4, -12, 1],
    ![0, 6, -12, 1], ![0, 3, -13, 1], ![0, 5, -13, 1], ![2, 10, 8, 1], ![0, 10, -12, 1],
    ![0, 1, 11, 1], ![1, 4, 11, 1], ![1, 9, 10, 1], ![0, 7, 11, 1], ![0, 18, 4, 1],
    ![0, 0, -16, 1], ![0, 4, -16, 1], ![3, 18, -9, 1], ![3, 13, 10, 1], ![0, 8, -16, 1],
    ![0, 21, 3, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative007_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative007Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative007_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative007Code
        oneOneTwoUpgradeRepresentative007Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 007. -/
def oneOneTwoUpgradeRepresentative007 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative007Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative007_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative007Witnesses
  checked := oneOneTwoUpgradeRepresentative007_checked

/-- Escalation code for representative 008. -/
def oneOneTwoUpgradeRepresentative008Code : OneOneTwoUpgradeCode :=
  (7, 7, 18)

/-- Finite witness vectors for representative 008. -/
def oneOneTwoUpgradeRepresentative008Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative008_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative008Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative008_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative008Code
        oneOneTwoUpgradeRepresentative008Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 008. -/
def oneOneTwoUpgradeRepresentative008 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative008Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative008_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative008Witnesses
  checked := oneOneTwoUpgradeRepresentative008_checked

/-- Escalation code for representative 009. -/
def oneOneTwoUpgradeRepresentative009Code : OneOneTwoUpgradeCode :=
  (7, 7, 19)

/-- Finite witness vectors for representative 009. -/
def oneOneTwoUpgradeRepresentative009Witnesses : Fin 16 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 4, 0, 1], ![0, 6, -4, 1], ![1, 6, 1, 1], ![0, 8, 0, 1],
    ![3, 6, -7, 1], ![0, 1, 5, 1], ![0, 11, -3, 1], ![1, 1, 6, 1], ![0, 1, -11, 1],
    ![0, 13, -3, 1], ![0, 9, 5, 1], ![0, 7, -11, 1], ![1, 8, -11, 1], ![0, 9, -11, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative009_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative009Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative009_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative009Code
        oneOneTwoUpgradeRepresentative009Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 009. -/
def oneOneTwoUpgradeRepresentative009 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative009Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative009_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative009Witnesses
  checked := oneOneTwoUpgradeRepresentative009_checked

/-- Escalation code for representative 010. -/
def oneOneTwoUpgradeRepresentative010Code : OneOneTwoUpgradeCode :=
  (7, 7, 20)

/-- Finite witness vectors for representative 010. -/
def oneOneTwoUpgradeRepresentative010Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative010_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative010Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative010_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative010Code
        oneOneTwoUpgradeRepresentative010Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 010. -/
def oneOneTwoUpgradeRepresentative010 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative010Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative010_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative010Witnesses
  checked := oneOneTwoUpgradeRepresentative010_checked

/-- Escalation code for representative 011. -/
def oneOneTwoUpgradeRepresentative011Code : OneOneTwoUpgradeCode :=
  (7, 8, 10)

/-- Finite witness vectors for representative 011. -/
def oneOneTwoUpgradeRepresentative011Witnesses : Fin 14 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![2, 3, 0, 1], ![0, 0, 4, 1], ![0, 5, 3, 1], ![0, 7, 2, 1],
    ![0, 5, 5, 1], ![2, 4, 6, 1], ![0, 10, 1, 1], ![0, 0, 8, 1], ![0, 8, 6, 1],
    ![0, 10, 5, 1], ![4, 10, 5, 1], ![0, 5, -9, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative011_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative011Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative011_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative011Code
        oneOneTwoUpgradeRepresentative011Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 011. -/
def oneOneTwoUpgradeRepresentative011 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative011Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative011_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative011Witnesses
  checked := oneOneTwoUpgradeRepresentative011_checked

/-- Escalation code for representative 012. -/
def oneOneTwoUpgradeRepresentative012Code : OneOneTwoUpgradeCode :=
  (7, 8, 11)

/-- Finite witness vectors for representative 012. -/
def oneOneTwoUpgradeRepresentative012Witnesses : Fin 55 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 2, 2, 1], ![1, 5, -1, 1], ![0, 3, 4, 1], ![1, 6, 3, 1],
    ![0, 1, 6, 1], ![0, 5, -6, 1], ![1, 2, 7, 1], ![1, 8, 5, 1], ![2, 4, -8, 1],
    ![0, 11, -4, 1], ![0, 7, -8, 1], ![0, 1, -10, 1], ![0, 8, 8, 1], ![1, 11, -7, 1],
    ![0, 5, 10, 1], ![1, 1, 11, 1], ![0, 16, 0, 1], ![0, 3, -12, 1], ![1, 8, -11, 1],
    ![0, 4, 12, 1], ![1, 13, -9, 1], ![0, 18, 2, 1], ![1, 6, -13, 1], ![0, 2, -14, 1],
    ![0, 14, -10, 1], ![0, 19, 4, 1], ![0, 11, 12, 1], ![0, 6, 14, 1], ![1, 14, 11, 1],
    ![3, 2, 15, 1], ![0, 0, -16, 1], ![0, 22, -2, 1], ![0, 0, 16, 1], ![2, 3, 16, 1],
    ![0, 13, -14, 1], ![1, 10, 15, 1], ![1, 5, -17, 1], ![1, 3, 17, 1], ![1, 16, 13, 1],
    ![2, 2, -18, 1], ![0, 19, -12, 1], ![0, 2, 18, 1], ![0, 23, 8, 1], ![1, 0, -19, 1],
    ![0, 9, -18, 1], ![0, 15, -16, 1], ![1, 12, 17, 1], ![0, 15, 16, 1], ![0, 27, -4, 1],
    ![0, 4, -20, 1], ![1, 19, -15, 1], ![0, 3, 20, 1], ![0, 13, 18, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative012_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative012Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative012_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative012Code
        oneOneTwoUpgradeRepresentative012Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 012. -/
def oneOneTwoUpgradeRepresentative012 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative012Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative012_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative012Witnesses
  checked := oneOneTwoUpgradeRepresentative012_checked

/-- Escalation code for representative 013. -/
def oneOneTwoUpgradeRepresentative013Code : OneOneTwoUpgradeCode :=
  (7, 8, 12)

/-- Finite witness vectors for representative 013. -/
def oneOneTwoUpgradeRepresentative013Witnesses : Fin 14 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 3, -2, 1], ![0, 4, 2, 1], ![2, 4, -4, 1], ![2, 0, -6, 1],
    ![0, 4, -6, 1], ![0, 3, 6, 1], ![0, 0, -8, 1], ![2, 3, -8, 1], ![0, 0, 8, 1],
    ![0, 12, -2, 1], ![2, 11, 4, 1], ![0, 3, -10, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative013_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative013Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative013_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative013Code
        oneOneTwoUpgradeRepresentative013Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 013. -/
def oneOneTwoUpgradeRepresentative013 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative013Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative013_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative013Witnesses
  checked := oneOneTwoUpgradeRepresentative013_checked

/-- Escalation code for representative 014. -/
def oneOneTwoUpgradeRepresentative014Code : OneOneTwoUpgradeCode :=
  (7, 8, 13)

/-- Finite witness vectors for representative 014. -/
def oneOneTwoUpgradeRepresentative014Witnesses : Fin 51 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 1, 2, 1], ![0, 3, -4, 1], ![1, 3, -5, 1], ![0, 4, 4, 1],
    ![1, 1, -7, 1], ![0, 2, 6, 1], ![0, 10, -2, 1], ![2, 4, -8, 1], ![0, 9, -6, 1],
    ![0, 7, -8, 1], ![0, 2, -10, 1], ![1, 1, 9, 1], ![0, 7, 8, 1], ![0, 8, 8, 1],
    ![0, 15, 0, 1], ![2, 0, -12, 1], ![0, 4, -12, 1], ![1, 3, 11, 1], ![2, 14, 6, 1],
    ![0, 9, 10, 1], ![0, 3, 12, 1], ![0, 1, -14, 1], ![3, 15, 7, 1], ![0, 11, -12, 1],
    ![0, 19, -4, 1], ![1, 19, -5, 1], ![0, 18, 6, 1], ![1, 6, -15, 1], ![0, 0, -16, 1],
    ![0, 12, 12, 1], ![1, 0, 15, 1], ![0, 18, -10, 1], ![1, 0, -17, 1], ![0, 10, 14, 1],
    ![0, 0, 16, 1], ![2, 3, 16, 1], ![3, 7, -17, 1], ![3, 8, -17, 1], ![0, 5, -18, 1],
    ![2, 6, -18, 1], ![0, 17, -14, 1], ![0, 20, -12, 1], ![1, 23, -9, 1], ![0, 1, 18, 1],
    ![1, 9, 17, 1], ![0, 16, -16, 1], ![0, 3, -20, 1], ![1, 15, -17, 1], ![1, 27, 3, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative014_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative014Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative014_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative014Code
        oneOneTwoUpgradeRepresentative014Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 014. -/
def oneOneTwoUpgradeRepresentative014 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative014Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative014_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative014Witnesses
  checked := oneOneTwoUpgradeRepresentative014_checked

/-- Escalation code for representative 015. -/
def oneOneTwoUpgradeRepresentative015Code : OneOneTwoUpgradeCode :=
  (7, 8, 14)

/-- Finite witness vectors for representative 015. -/
def oneOneTwoUpgradeRepresentative015Witnesses : Fin 12 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 2, 1], ![0, 1, 3, 1], ![0, 0, 4, 1], ![2, 3, 4, 1],
    ![2, 2, 5, 1], ![0, 0, 6, 1], ![0, 6, 5, 1], ![0, 1, 7, 1], ![2, 10, 3, 1],
    ![0, 0, -10, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative015_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative015Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative015_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative015Code
        oneOneTwoUpgradeRepresentative015Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 015. -/
def oneOneTwoUpgradeRepresentative015 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative015Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative015_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative015Witnesses
  checked := oneOneTwoUpgradeRepresentative015_checked

/-- Escalation code for representative 016. -/
def oneOneTwoUpgradeRepresentative016Code : OneOneTwoUpgradeCode :=
  (7, 8, 15)

/-- Finite witness vectors for representative 016. -/
def oneOneTwoUpgradeRepresentative016Witnesses : Fin 43 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, 3, -3, 1], ![0, 4, -4, 1], ![0, 2, -6, 1], ![0, 3, 4, 1],
    ![1, 8, 1, 1], ![1, 4, 5, 1], ![2, 2, 6, 1], ![0, 10, 2, 1], ![0, 6, 6, 1],
    ![0, 8, -8, 1], ![1, 6, 7, 1], ![0, 6, -10, 1], ![0, 12, 4, 1], ![0, 7, 8, 1],
    ![0, 3, -12, 1], ![0, 2, 10, 1], ![0, 16, 0, 1], ![2, 7, -12, 1], ![0, 17, -2, 1],
    ![1, 11, -11, 1], ![1, 16, -7, 1], ![0, 5, -14, 1], ![0, 4, 12, 1], ![0, 12, -12, 1],
    ![4, 12, -12, 1], ![1, 3, 13, 1], ![0, 0, -16, 1], ![1, 8, -15, 1], ![0, 1, 14, 1],
    ![0, 11, 12, 1], ![1, 1, -17, 1], ![2, 20, -8, 1], ![1, 1, 15, 1], ![3, 6, -17, 1],
    ![0, 1, -18, 1], ![2, 10, 14, 1], ![0, 0, 16, 1], ![0, 19, -12, 1], ![1, 22, -9, 1],
    ![0, 23, -8, 1], ![0, 22, -10, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative016_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative016Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative016_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative016Code
        oneOneTwoUpgradeRepresentative016Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 016. -/
def oneOneTwoUpgradeRepresentative016 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative016Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative016_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative016Witnesses
  checked := oneOneTwoUpgradeRepresentative016_checked

/-- Escalation code for representative 017. -/
def oneOneTwoUpgradeRepresentative017Code : OneOneTwoUpgradeCode :=
  (7, 8, 16)

/-- Finite witness vectors for representative 017. -/
def oneOneTwoUpgradeRepresentative017Witnesses : Fin 10 → (Fin 4 → ℤ) :=
  ![![0, 0, -3, 1], ![0, 4, -1, 1], ![0, 3, -5, 1], ![0, 3, 3, 1], ![0, 7, 1, 1],
    ![0, 0, 5, 1], ![2, 3, 5, 1], ![0, 7, -7, 1], ![0, 4, -9, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative017_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative017Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative017_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative017Code
        oneOneTwoUpgradeRepresentative017Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 017. -/
def oneOneTwoUpgradeRepresentative017 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative017Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative017_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative017Witnesses
  checked := oneOneTwoUpgradeRepresentative017_checked

/-- Escalation code for representative 018. -/
def oneOneTwoUpgradeRepresentative018Code : OneOneTwoUpgradeCode :=
  (7, 8, 17)

/-- Finite witness vectors for representative 018. -/
def oneOneTwoUpgradeRepresentative018Witnesses : Fin 31 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 3, -4, 1], ![0, 1, -6, 1], ![3, 0, 3, 1], ![0, 6, 2, 1],
    ![0, 4, 4, 1], ![1, 7, 3, 1], ![0, 9, 2, 1], ![0, 7, -8, 1], ![0, 5, 6, 1],
    ![0, 5, -10, 1], ![0, 13, -2, 1], ![0, 11, 4, 1], ![1, 6, -11, 1], ![0, 4, -12, 1],
    ![0, 7, 8, 1], ![0, 8, 8, 1], ![0, 1, 10, 1], ![1, 16, -5, 1], ![1, 7, -13, 1],
    ![1, 0, 11, 1], ![0, 6, -14, 1], ![1, 2, -15, 1], ![2, 18, 2, 1], ![0, 3, 12, 1],
    ![0, 0, -16, 1], ![1, 20, -1, 1], ![1, 1, 13, 1], ![2, 8, 12, 1], ![3, 10, -15, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative018_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative018Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative018_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative018Code
        oneOneTwoUpgradeRepresentative018Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 018. -/
def oneOneTwoUpgradeRepresentative018 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative018Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative018_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative018Witnesses
  checked := oneOneTwoUpgradeRepresentative018_checked

/-- Escalation code for representative 019. -/
def oneOneTwoUpgradeRepresentative019Code : OneOneTwoUpgradeCode :=
  (7, 8, 18)

/-- Finite witness vectors for representative 019. -/
def oneOneTwoUpgradeRepresentative019Witnesses : Fin 6 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 2, 1, 1], ![4, 2, 1, 1], ![0, 2, 3, 1], ![0, 0, 4, 1],
    ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative019_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative019Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative019_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative019Code
        oneOneTwoUpgradeRepresentative019Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 019. -/
def oneOneTwoUpgradeRepresentative019 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative019Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative019_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative019Witnesses
  checked := oneOneTwoUpgradeRepresentative019_checked

/-- Escalation code for representative 020. -/
def oneOneTwoUpgradeRepresentative020Code : OneOneTwoUpgradeCode :=
  (7, 8, 19)

/-- Finite witness vectors for representative 020. -/
def oneOneTwoUpgradeRepresentative020Witnesses : Fin 15 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 4, -4, 1], ![0, 2, 2, 1], ![0, 5, -6, 1], ![1, 8, -3, 1],
    ![0, 3, 4, 1], ![1, 0, 5, 1], ![0, 1, -10, 1], ![0, 1, 6, 1], ![1, 0, -11, 1],
    ![2, 5, 6, 1], ![1, 13, -1, 1], ![0, 3, -12, 1], ![0, 13, 2, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative020_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative020Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative020_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative020Code
        oneOneTwoUpgradeRepresentative020Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 020. -/
def oneOneTwoUpgradeRepresentative020 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative020Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative020_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative020Witnesses
  checked := oneOneTwoUpgradeRepresentative020_checked

/-- Escalation code for representative 021. -/
def oneOneTwoUpgradeRepresentative021Code : OneOneTwoUpgradeCode :=
  (7, 8, 20)

/-- Finite witness vectors for representative 021. -/
def oneOneTwoUpgradeRepresentative021Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative021_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative021Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative021_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative021Code
        oneOneTwoUpgradeRepresentative021Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 021. -/
def oneOneTwoUpgradeRepresentative021 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative021Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative021_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative021Witnesses
  checked := oneOneTwoUpgradeRepresentative021_checked

/-- Escalation code for representative 022. -/
def oneOneTwoUpgradeRepresentative022Code : OneOneTwoUpgradeCode :=
  (7, 9, 10)

/-- Finite witness vectors for representative 022. -/
def oneOneTwoUpgradeRepresentative022Witnesses : Fin 4 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 2, 2, 1], ![0, 0, 4, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative022_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative022Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative022_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative022Code
        oneOneTwoUpgradeRepresentative022Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 022. -/
def oneOneTwoUpgradeRepresentative022 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative022Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative022_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative022Witnesses
  checked := oneOneTwoUpgradeRepresentative022_checked

/-- Escalation code for representative 023. -/
def oneOneTwoUpgradeRepresentative023Code : OneOneTwoUpgradeCode :=
  (7, 9, 11)

/-- Finite witness vectors for representative 023. -/
def oneOneTwoUpgradeRepresentative023Witnesses : Fin 52 → (Fin 4 → ℤ) :=
  ![![0, -1, -1, 1], ![0, 3, -1, 1], ![1, 1, -4, 1], ![0, 1, -5, 1], ![0, 7, -1, 1],
    ![0, 5, -5, 1], ![1, 8, -3, 1], ![2, 1, 7, 1], ![0, 2, -8, 1], ![0, 2, 8, 1],
    ![0, 4, 8, 1], ![1, 10, 5, 1], ![2, 5, -9, 1], ![2, 9, 7, 1], ![0, 14, 0, 1],
    ![0, 10, -8, 1], ![0, 1, 11, 1], ![2, 3, 11, 1], ![0, 5, 11, 1], ![0, 12, 8, 1],
    ![2, 7, 11, 1], ![1, 5, 12, 1], ![0, 9, 11, 1], ![0, 17, -5, 1], ![2, 8, 12, 1],
    ![0, 19, -1, 1], ![1, 18, 5, 1], ![1, 8, 13, 1], ![0, 13, 11, 1], ![0, -1, 15, 1],
    ![0, 3, 15, 1], ![0, 0, -16, 1], ![1, 3, -16, 1], ![0, 0, 16, 1], ![0, 6, -16, 1],
    ![0, -1, -17, 1], ![0, 3, -17, 1], ![1, 7, 16, 1], ![0, 8, 16, 1], ![0, 7, -17, 1],
    ![1, 11, -16, 1], ![2, 19, 11, 1], ![1, 11, 16, 1], ![3, 24, 5, 1], ![0, 11, -17, 1],
    ![0, 14, -16, 1], ![0, 21, 11, 1], ![0, 14, 16, 1], ![2, 26, 4, 1], ![0, 16, -16, 1],
    ![3, 20, 13, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative023_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative023Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative023_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative023Code
        oneOneTwoUpgradeRepresentative023Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 023. -/
def oneOneTwoUpgradeRepresentative023 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative023Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative023_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative023Witnesses
  checked := oneOneTwoUpgradeRepresentative023_checked

/-- Escalation code for representative 024. -/
def oneOneTwoUpgradeRepresentative024Code : OneOneTwoUpgradeCode :=
  (7, 9, 12)

/-- Finite witness vectors for representative 024. -/
def oneOneTwoUpgradeRepresentative024Witnesses : Fin 13 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, 1, 2, 1], ![0, 2, -4, 1], ![0, 2, 4, 1], ![0, 4, 4, 1],
    ![0, 8, 0, 1], ![1, 5, -6, 1], ![0, 0, -8, 1], ![1, 3, -8, 1], ![0, 0, 8, 1],
    ![0, 6, -8, 1], ![1, 7, -8, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative024_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative024Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative024_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative024Code
        oneOneTwoUpgradeRepresentative024Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 024. -/
def oneOneTwoUpgradeRepresentative024 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative024Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative024_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative024Witnesses
  checked := oneOneTwoUpgradeRepresentative024_checked

/-- Escalation code for representative 025. -/
def oneOneTwoUpgradeRepresentative025Code : OneOneTwoUpgradeCode :=
  (7, 9, 13)

/-- Finite witness vectors for representative 025. -/
def oneOneTwoUpgradeRepresentative025Witnesses : Fin 48 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, 3, 0, 1], ![2, 2, -4, 1], ![0, 6, 0, 1], ![0, -1, 5, 1],
    ![0, 1, -7, 1], ![2, 3, -7, 1], ![0, 2, -8, 1], ![0, 4, -8, 1], ![1, 2, -9, 1],
    ![0, 2, 8, 1], ![0, 4, 8, 1], ![0, 1, 9, 1], ![0, -1, -11, 1], ![0, 3, -11, 1],
    ![1, 10, 7, 1], ![1, 1, -12, 1], ![0, 7, -11, 1], ![0, 9, 9, 1], ![1, 12, -9, 1],
    ![0, 12, 8, 1], ![2, 2, 12, 1], ![0, 11, -11, 1], ![1, 17, 4, 1], ![0, 13, 9, 1],
    ![0, 17, -7, 1], ![2, 5, 13, 1], ![3, 9, 12, 1], ![1, 13, -12, 1], ![0, 0, -16, 1],
    ![1, 3, -16, 1], ![1, 0, 15, 1], ![0, 6, -16, 1], ![0, 22, 0, 1], ![0, 8, -16, 1],
    ![0, 0, 16, 1], ![1, 3, 16, 1], ![0, 20, 8, 1], ![0, 6, 16, 1], ![0, 24, 0, 1],
    ![0, 8, 16, 1], ![2, 23, -7, 1], ![0, 21, 9, 1], ![0, 14, -16, 1], ![1, 11, 16, 1],
    ![1, 14, 15, 1], ![1, 21, -12, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative025_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative025Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative025_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative025Code
        oneOneTwoUpgradeRepresentative025Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 025. -/
def oneOneTwoUpgradeRepresentative025 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative025Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative025_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative025Witnesses
  checked := oneOneTwoUpgradeRepresentative025_checked

/-- Escalation code for representative 026. -/
def oneOneTwoUpgradeRepresentative026Code : OneOneTwoUpgradeCode :=
  (7, 9, 14)

/-- Finite witness vectors for representative 026. -/
def oneOneTwoUpgradeRepresentative026Witnesses : Fin 3 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 2, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative026_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative026Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative026_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative026Code
        oneOneTwoUpgradeRepresentative026Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 026. -/
def oneOneTwoUpgradeRepresentative026 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative026Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative026_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative026Witnesses
  checked := oneOneTwoUpgradeRepresentative026_checked

/-- Escalation code for representative 027. -/
def oneOneTwoUpgradeRepresentative027Code : OneOneTwoUpgradeCode :=
  (7, 9, 15)

/-- Finite witness vectors for representative 027. -/
def oneOneTwoUpgradeRepresentative027Witnesses : Fin 40 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, 1, -4, 1], ![0, -1, 3, 1], ![0, 3, 3, 1], ![1, 0, -7, 1],
    ![0, 8, 0, 1], ![0, 2, -8, 1], ![0, 4, -8, 1], ![1, 10, 1, 1], ![1, 8, -7, 1],
    ![3, 7, -8, 1], ![0, 2, 8, 1], ![0, 4, 8, 1], ![0, 10, -8, 1], ![0, 14, 0, 1],
    ![2, 2, -12, 1], ![0, 12, -8, 1], ![0, -1, -13, 1], ![0, 3, -13, 1], ![2, 1, 11, 1],
    ![0, 17, -1, 1], ![0, 7, -13, 1], ![1, 1, 12, 1], ![1, 18, 1, 1], ![1, 2, -15, 1],
    ![1, 4, -15, 1], ![0, 11, -13, 1], ![0, 0, -16, 1], ![0, 18, -8, 1], ![3, 8, -15, 1],
    ![0, 6, -16, 1], ![0, 1, -17, 1], ![0, 8, -16, 1], ![0, 1, 15, 1], ![1, 12, -15, 1],
    ![0, 5, 15, 1], ![1, 11, -16, 1], ![0, 0, 16, 1], ![0, 20, 8, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative027_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative027Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative027_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative027Code
        oneOneTwoUpgradeRepresentative027Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 027. -/
def oneOneTwoUpgradeRepresentative027 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative027Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative027_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative027Witnesses
  checked := oneOneTwoUpgradeRepresentative027_checked

/-- Escalation code for representative 028. -/
def oneOneTwoUpgradeRepresentative028Code : OneOneTwoUpgradeCode :=
  (7, 9, 16)

/-- Finite witness vectors for representative 028. -/
def oneOneTwoUpgradeRepresentative028Witnesses : Fin 9 → (Fin 4 → ℤ) :=
  ![![0, 0, -3, 1], ![0, 2, 1, 1], ![0, 4, 1, 1], ![0, 6, -3, 1], ![0, 2, -7, 1],
    ![0, 0, 5, 1], ![1, 3, 5, 1], ![1, 1, -9, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative028_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative028Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative028_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative028Code
        oneOneTwoUpgradeRepresentative028Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 028. -/
def oneOneTwoUpgradeRepresentative028 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative028Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative028_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative028Witnesses
  checked := oneOneTwoUpgradeRepresentative028_checked

/-- Escalation code for representative 029. -/
def oneOneTwoUpgradeRepresentative029Code : OneOneTwoUpgradeCode :=
  (7, 9, 17)

/-- Finite witness vectors for representative 029. -/
def oneOneTwoUpgradeRepresentative029Witnesses : Fin 28 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, 0, -5, 1], ![0, 5, -3, 1], ![0, -1, -7, 1], ![0, 3, -7, 1],
    ![0, 2, -8, 1], ![0, 4, -8, 1], ![0, 7, -7, 1], ![2, 10, -4, 1], ![1, 11, 0, 1],
    ![1, 9, 4, 1], ![2, 12, -4, 1], ![0, 2, 8, 1], ![0, 4, 8, 1], ![0, -1, 9, 1],
    ![0, 3, 9, 1], ![1, 2, -13, 1], ![1, 4, -13, 1], ![0, 7, 9, 1], ![0, 10, 8, 1],
    ![0, 17, -3, 1], ![2, 17, 1, 1], ![0, 12, 8, 1], ![0, 11, 9, 1], ![1, 17, 4, 1],
    ![0, 0, -16, 1], ![1, 3, -16, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative029_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative029Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative029_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative029Code
        oneOneTwoUpgradeRepresentative029Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 029. -/
def oneOneTwoUpgradeRepresentative029 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative029Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative029_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative029Witnesses
  checked := oneOneTwoUpgradeRepresentative029_checked

/-- Escalation code for representative 030. -/
def oneOneTwoUpgradeRepresentative030Code : OneOneTwoUpgradeCode :=
  (7, 9, 18)

/-- Finite witness vectors for representative 030. -/
def oneOneTwoUpgradeRepresentative030Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative030_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative030Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative030_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative030Code
        oneOneTwoUpgradeRepresentative030Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 030. -/
def oneOneTwoUpgradeRepresentative030 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative030Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative030_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative030Witnesses
  checked := oneOneTwoUpgradeRepresentative030_checked

/-- Escalation code for representative 031. -/
def oneOneTwoUpgradeRepresentative031Code : OneOneTwoUpgradeCode :=
  (7, 9, 19)

/-- Finite witness vectors for representative 031. -/
def oneOneTwoUpgradeRepresentative031Witnesses : Fin 12 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, 3, 0, 1], ![1, 5, -4, 1], ![0, 1, 3, 1], ![0, 2, -8, 1],
    ![0, -1, -9, 1], ![0, 3, -9, 1], ![1, 10, -3, 1], ![3, 4, 5, 1], ![0, 7, -9, 1],
    ![0, -1, 7, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative031_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative031Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative031_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative031Code
        oneOneTwoUpgradeRepresentative031Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 031. -/
def oneOneTwoUpgradeRepresentative031 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative031Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative031_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative031Witnesses
  checked := oneOneTwoUpgradeRepresentative031_checked

/-- Escalation code for representative 032. -/
def oneOneTwoUpgradeRepresentative032Code : OneOneTwoUpgradeCode :=
  (7, 9, 20)

/-- Finite witness vectors for representative 032. -/
def oneOneTwoUpgradeRepresentative032Witnesses : Fin 1 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative032_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative032Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative032_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative032Code
        oneOneTwoUpgradeRepresentative032Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 032. -/
def oneOneTwoUpgradeRepresentative032 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative032Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative032_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative032Witnesses
  checked := oneOneTwoUpgradeRepresentative032_checked

/-- Escalation code for representative 033. -/
def oneOneTwoUpgradeRepresentative033Code : OneOneTwoUpgradeCode :=
  (7, 10, 10)

/-- Finite witness vectors for representative 033. -/
def oneOneTwoUpgradeRepresentative033Witnesses : Fin 12 → (Fin 4 → ℤ) :=
  ![![0, -1, 1, 1], ![0, -1, 3, 1], ![0, 0, 4, 1], ![0, -1, 5, 1], ![2, 2, 5, 1],
    ![2, 1, 6, 1], ![0, -1, 7, 1], ![0, 5, 6, 1], ![0, 0, 8, 1], ![2, 9, 4, 1],
    ![0, -1, -9, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative033_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative033Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative033_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative033Code
        oneOneTwoUpgradeRepresentative033Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 033. -/
def oneOneTwoUpgradeRepresentative033 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative033Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative033_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative033Witnesses
  checked := oneOneTwoUpgradeRepresentative033_checked

/-- Escalation code for representative 034. -/
def oneOneTwoUpgradeRepresentative034Code : OneOneTwoUpgradeCode :=
  (7, 10, 11)

/-- Finite witness vectors for representative 034. -/
def oneOneTwoUpgradeRepresentative034Witnesses : Fin 47 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 2, -2, 1], ![0, 1, -4, 1], ![3, 3, 3, 1], ![0, -1, -6, 1],
    ![0, 7, 2, 1], ![0, 3, 6, 1], ![1, 9, 1, 1], ![2, 1, -8, 1], ![0, 9, 4, 1],
    ![0, 5, -8, 1], ![0, 5, 8, 1], ![2, -1, -10, 1], ![0, -1, 10, 1], ![0, 8, 8, 1],
    ![1, 14, -1, 1], ![5, 0, -11, 1], ![1, 3, 11, 1], ![3, 9, 9, 1], ![0, 1, 12, 1],
    ![0, 10, -10, 1], ![0, 15, -6, 1], ![1, 0, 13, 1], ![0, 17, -4, 1], ![0, 9, -12, 1],
    ![1, 18, 3, 1], ![0, 2, 14, 1], ![0, 6, -14, 1], ![0, 7, -14, 1], ![1, -1, 15, 1],
    ![0, 12, 12, 1], ![0, 0, -16, 1], ![1, 17, 9, 1], ![0, 0, 16, 1], ![1, 9, -15, 1],
    ![0, 11, 14, 1], ![4, 11, 14, 1], ![2, 18, 10, 1], ![0, 19, -10, 1], ![0, 21, -8, 1],
    ![0, 2, -18, 1], ![1, 16, 13, 1], ![1, 19, 11, 1], ![2, 3, 18, 1], ![0, 13, -16, 1],
    ![0, 6, 18, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative034_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative034Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative034_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative034Code
        oneOneTwoUpgradeRepresentative034Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 034. -/
def oneOneTwoUpgradeRepresentative034 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative034Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative034_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative034Witnesses
  checked := oneOneTwoUpgradeRepresentative034_checked

/-- Escalation code for representative 035. -/
def oneOneTwoUpgradeRepresentative035Code : OneOneTwoUpgradeCode :=
  (7, 10, 12)

/-- Finite witness vectors for representative 035. -/
def oneOneTwoUpgradeRepresentative035Witnesses : Fin 12 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 1, 2, 1], ![0, 4, -2, 1], ![2, 1, 4, 1], ![0, 1, -6, 1],
    ![0, 5, 4, 1], ![2, 8, -2, 1], ![0, 0, -8, 1], ![0, 8, 4, 1], ![0, 0, 8, 1],
    ![4, 0, 8, 1], ![0, 0, 0, 0]]

theorem oneOneTwoUpgradeRepresentative035_tail_checked :
    oneOneTwoUpgradeTailCheck oneOneTwoUpgradeRepresentative035Code = true := by
  decide +kernel

theorem oneOneTwoUpgradeRepresentative035_checked :
    oneOneTwoUpgradeWitnessCheck oneOneTwoUpgradeRepresentative035Code
        oneOneTwoUpgradeRepresentative035Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 035. -/
def oneOneTwoUpgradeRepresentative035 : OneOneTwoUpgradeCertificate
    where
  code := oneOneTwoUpgradeRepresentative035Code
  valid := by decide +kernel
  tail_checked := oneOneTwoUpgradeRepresentative035_tail_checked
  witnesses := oneOneTwoUpgradeRepresentative035Witnesses
  checked := oneOneTwoUpgradeRepresentative035_checked

/-- Escalation code for representative 036. -/
def oneOneTwoUpgradeRepresentative036Code : OneOneTwoUpgradeCode :=
  (7, 10, 13)

end Freely290
