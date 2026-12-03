/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.FiniteCoordinateCheck
public import LeanPool.Freely290.CheckedWitnessBlocks
public import LeanPool.Freely290.OneOneTwoNeighborThree
public import LeanPool.Freely290.RegularTernarySharperTail

/-! # Truant-fourteen extension certificates for the modulo-three neighbor of `1,1,2`

Every finite slot contains either an actual integer witness or a square
multiple of thirty. The latter is represented as soon as the ambient form
represents thirty. Numeric checks use blocks of at most thirty-two slots.
-/


@[expose] public section

namespace Freely290

/-- The finite indices used in the one one two neighbor three upgrade table. -/
abbrev OneOneTwoNeighborThreeUpgradeCode :=
  Fin 15 × Fin 21 × Fin 33

/-- The one one two neighbor three upgrade a data used in the quadratic-form certificates. -/
def oneOneTwoNeighborThreeUpgradeA (c : OneOneTwoNeighborThreeUpgradeCode) : Fin 3 → ℤ :=
  ![(c.1.val : ℤ) - 7, (c.2.1.val : ℤ) - 10, (c.2.2.val : ℤ) - 16]

/-- The one one two neighbor three upgrade adjugate cross data used in the quadratic-form
certificates.
-/
def oneOneTwoNeighborThreeUpgradeAdjugateCross (c : OneOneTwoNeighborThreeUpgradeCode) :
    Fin 3 → ℤ :=
  ![36 * oneOneTwoNeighborThreeUpgradeA c 0 + 6 * oneOneTwoNeighborThreeUpgradeA c 1 +
      12 * oneOneTwoNeighborThreeUpgradeA c 2,
    6 * oneOneTwoNeighborThreeUpgradeA c 0 + 11 * oneOneTwoNeighborThreeUpgradeA c 1 +
      4 * oneOneTwoNeighborThreeUpgradeA c 2,
    12 * oneOneTwoNeighborThreeUpgradeA c 0 + 4 * oneOneTwoNeighborThreeUpgradeA c 1 +
      8 * oneOneTwoNeighborThreeUpgradeA c 2]

/-- The one one two neighbor three upgrade delta data used in the quadratic-form certificates. -/
def oneOneTwoNeighborThreeUpgradeDelta (c : OneOneTwoNeighborThreeUpgradeCode) : ℤ :=
  1008 -
        oneOneTwoNeighborThreeUpgradeA c 0 *
          oneOneTwoNeighborThreeUpgradeAdjugateCross c 0 -
      oneOneTwoNeighborThreeUpgradeA c 1 *
        oneOneTwoNeighborThreeUpgradeAdjugateCross c 1 -
    oneOneTwoNeighborThreeUpgradeA c 2 * oneOneTwoNeighborThreeUpgradeAdjugateCross c 2

/-- The condition checked during replay of the one one two neighbor three upgrade certificate. -/
def OneOneTwoNeighborThreeUpgradeValid (c : OneOneTwoNeighborThreeUpgradeCode) : Prop :=
  0 < oneOneTwoNeighborThreeUpgradeDelta c

instance (c : OneOneTwoNeighborThreeUpgradeCode) :
    Decidable (OneOneTwoNeighborThreeUpgradeValid c) :=
  inferInstanceAs (Decidable (0 < oneOneTwoNeighborThreeUpgradeDelta c))

/-- The finite indices used in the valid one one two neighbor three upgrade table. -/
abbrev ValidOneOneTwoNeighborThreeUpgradeCode :=
  { c : OneOneTwoNeighborThreeUpgradeCode // OneOneTwoNeighborThreeUpgradeValid c }

theorem oneOneTwoNeighborThreeUpgradeCode_card :
    Fintype.card OneOneTwoNeighborThreeUpgradeCode = 10395 := by
  norm_num [OneOneTwoNeighborThreeUpgradeCode, Fintype.card_prod]

private def oneOneTwoNeighborThreeUpgradeCount (first : Fin 15) : ℕ :=
  naturalCoordinateSum (fun second : Fin 21 ↦ naturalCoordinateSum (fun third : Fin 33 ↦
    if OneOneTwoNeighborThreeUpgradeValid (first, second, third) then 1 else 0))

private def oneOneTwoNeighborThreeUpgradeCounts : Fin 15 → ℕ :=
  ![44, 139, 200, 267, 310, 343, 364, 377, 364, 343, 310, 267, 200, 139, 44]

private theorem oneOneTwoNeighborThreeUpgradeCountAt00 :
    oneOneTwoNeighborThreeUpgradeCount 0 = 44 := by decide +kernel

private theorem oneOneTwoNeighborThreeUpgradeCountAt01 :
    oneOneTwoNeighborThreeUpgradeCount 1 = 139 := by decide +kernel

private theorem oneOneTwoNeighborThreeUpgradeCountAt02 :
    oneOneTwoNeighborThreeUpgradeCount 2 = 200 := by decide +kernel

private theorem oneOneTwoNeighborThreeUpgradeCountAt03 :
    oneOneTwoNeighborThreeUpgradeCount 3 = 267 := by decide +kernel

private theorem oneOneTwoNeighborThreeUpgradeCountAt04 :
    oneOneTwoNeighborThreeUpgradeCount 4 = 310 := by decide +kernel

private theorem oneOneTwoNeighborThreeUpgradeCountAt05 :
    oneOneTwoNeighborThreeUpgradeCount 5 = 343 := by decide +kernel

private theorem oneOneTwoNeighborThreeUpgradeCountAt06 :
    oneOneTwoNeighborThreeUpgradeCount 6 = 364 := by decide +kernel

private theorem oneOneTwoNeighborThreeUpgradeCountAt07 :
    oneOneTwoNeighborThreeUpgradeCount 7 = 377 := by decide +kernel

private theorem oneOneTwoNeighborThreeUpgradeCountAt08 :
    oneOneTwoNeighborThreeUpgradeCount 8 = 364 := by decide +kernel

private theorem oneOneTwoNeighborThreeUpgradeCountAt09 :
    oneOneTwoNeighborThreeUpgradeCount 9 = 343 := by decide +kernel

private theorem oneOneTwoNeighborThreeUpgradeCountAt10 :
    oneOneTwoNeighborThreeUpgradeCount 10 = 310 := by decide +kernel

private theorem oneOneTwoNeighborThreeUpgradeCountAt11 :
    oneOneTwoNeighborThreeUpgradeCount 11 = 267 := by decide +kernel

private theorem oneOneTwoNeighborThreeUpgradeCountAt12 :
    oneOneTwoNeighborThreeUpgradeCount 12 = 200 := by decide +kernel

private theorem oneOneTwoNeighborThreeUpgradeCountAt13 :
    oneOneTwoNeighborThreeUpgradeCount 13 = 139 := by decide +kernel

private theorem oneOneTwoNeighborThreeUpgradeCountAt14 :
    oneOneTwoNeighborThreeUpgradeCount 14 = 44 := by decide +kernel

private theorem oneOneTwoNeighborThreeUpgradeCounts_checked (first : Fin 15) :
    oneOneTwoNeighborThreeUpgradeCount first = oneOneTwoNeighborThreeUpgradeCounts first := by
  fin_cases first
  · exact oneOneTwoNeighborThreeUpgradeCountAt00
  · exact oneOneTwoNeighborThreeUpgradeCountAt01
  · exact oneOneTwoNeighborThreeUpgradeCountAt02
  · exact oneOneTwoNeighborThreeUpgradeCountAt03
  · exact oneOneTwoNeighborThreeUpgradeCountAt04
  · exact oneOneTwoNeighborThreeUpgradeCountAt05
  · exact oneOneTwoNeighborThreeUpgradeCountAt06
  · exact oneOneTwoNeighborThreeUpgradeCountAt07
  · exact oneOneTwoNeighborThreeUpgradeCountAt08
  · exact oneOneTwoNeighborThreeUpgradeCountAt09
  · exact oneOneTwoNeighborThreeUpgradeCountAt10
  · exact oneOneTwoNeighborThreeUpgradeCountAt11
  · exact oneOneTwoNeighborThreeUpgradeCountAt12
  · exact oneOneTwoNeighborThreeUpgradeCountAt13
  · exact oneOneTwoNeighborThreeUpgradeCountAt14

theorem validOneOneTwoNeighborThreeUpgradeCode_card :
    Fintype.card ValidOneOneTwoNeighborThreeUpgradeCode = 3711 := by
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, ← naturalCoordinateSum_eq_sum]
  change naturalCoordinateSum oneOneTwoNeighborThreeUpgradeCount = 3711
  have equal := funext oneOneTwoNeighborThreeUpgradeCounts_checked
  rw [equal]
  decide +kernel

/-- The integral matrix for the one one two neighbor three upgrade computation. -/
def oneOneTwoNeighborThreeUpgradeMatrix (c : OneOneTwoNeighborThreeUpgradeCode) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -3, oneOneTwoNeighborThreeUpgradeA c 0],
    ![0, 2, -2, oneOneTwoNeighborThreeUpgradeA c 1],
    ![0, 0, 5, oneOneTwoNeighborThreeUpgradeA c 2], ![0, 0, 0, 14]]

/-- The integral quadratic form used for one one two neighbor three upgrade form. -/
def oneOneTwoNeighborThreeUpgradeForm (c : OneOneTwoNeighborThreeUpgradeCode) :
    QuadraticForm ℤ (Fin 4 → ℤ) :=
  (oneOneTwoNeighborThreeUpgradeMatrix c).toQuadraticForm'

theorem oneOneTwoNeighborThreeUpgradeForm_apply (c : OneOneTwoNeighborThreeUpgradeCode)
    (x : Fin 4 → ℤ) :
    oneOneTwoNeighborThreeUpgradeForm c x =
      x 0 ^ 2 + 2 * x 1 ^ 2 + 5 * x 2 ^ 2 - 3 * x 0 * x 2 - 2 * x 1 * x 2 + 14 * x 3 ^ 2 +
            oneOneTwoNeighborThreeUpgradeA c 0 * x 0 * x 3 +
          oneOneTwoNeighborThreeUpgradeA c 1 * x 1 * x 3 +
        oneOneTwoNeighborThreeUpgradeA c 2 * x 2 * x 3 :=
  by
  rw [oneOneTwoNeighborThreeUpgradeForm, ← matrixValue_eq_form]
  simp [matrixValue, oneOneTwoNeighborThreeUpgradeMatrix, Fin.sum_univ_succ, pow_two]
  ring

theorem oneOneTwoNeighborThreeUpgrade_represents_of_seed
    {c : OneOneTwoNeighborThreeUpgradeCode} {n : ℕ}
    (h : Represents oneOneTwoNeighborThree n) :
    Represents (oneOneTwoNeighborThreeUpgradeForm c) n :=
  by
  obtain ⟨x, hx⟩ := h
  refine ⟨![x 0, x 1, x 2, 0], ?_⟩
  rw [oneOneTwoNeighborThreeUpgradeForm_apply]
  simpa [oneOneTwoNeighborThree_apply] using hx

/-- The orthogonal-tail input or witness data for one one two neighbor three upgrade orthogonal
step.
-/
def oneOneTwoNeighborThreeUpgradeOrthogonalStep (c : OneOneTwoNeighborThreeUpgradeCode) :
    ℕ :=
  Nat.lcm (36 / Nat.gcd 36 (oneOneTwoNeighborThreeUpgradeAdjugateCross c 0).natAbs)
    (Nat.lcm (36 / Nat.gcd 36 (oneOneTwoNeighborThreeUpgradeAdjugateCross c 1).natAbs)
      (36 / Nat.gcd 36 (oneOneTwoNeighborThreeUpgradeAdjugateCross c 2).natAbs))

/-- The one one two neighbor three upgrade tail coefficient data used in the quadratic-form
certificates.
-/
def oneOneTwoNeighborThreeUpgradeTailCoefficient (c : OneOneTwoNeighborThreeUpgradeCode) :
    ℕ :=
  (oneOneTwoNeighborThreeUpgradeDelta c *
        (oneOneTwoNeighborThreeUpgradeOrthogonalStep c : ℤ) ^ 2 /
      72).toNat

/-- The orthogonal-tail input or witness data for one one two neighbor three upgrade orthogonal
change.
-/
def oneOneTwoNeighborThreeUpgradeOrthogonalChange
    (c : OneOneTwoNeighborThreeUpgradeCode) : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0,
      -((oneOneTwoNeighborThreeUpgradeOrthogonalStep c : ℤ) *
            oneOneTwoNeighborThreeUpgradeAdjugateCross c 0) /
        36],
    ![0, 1, 0,
      -((oneOneTwoNeighborThreeUpgradeOrthogonalStep c : ℤ) *
            oneOneTwoNeighborThreeUpgradeAdjugateCross c 1) /
        36],
    ![0, 0, 1,
      -((oneOneTwoNeighborThreeUpgradeOrthogonalStep c : ℤ) *
            oneOneTwoNeighborThreeUpgradeAdjugateCross c 2) /
        36],
    ![0, 0, 0, (oneOneTwoNeighborThreeUpgradeOrthogonalStep c : ℤ)]]

/-- The condition checked during replay of the one one two neighbor three upgrade tail certificate.
-/
def oneOneTwoNeighborThreeUpgradeTailCheck (c : OneOneTwoNeighborThreeUpgradeCode) :
    Bool :=
  decide
    (0 < oneOneTwoNeighborThreeUpgradeTailCoefficient c ∧
      ¬16 ∣ oneOneTwoNeighborThreeUpgradeTailCoefficient c ∧
        oneOneTwoNeighborThreeUpgradeTailCoefficient c ≤ 17946 ∧
          matrixSubformCheck (oneOneTwoNeighborThreeUpgradeMatrix c)
              (oneOneTwoNeighborThreePlusMatrix
                (oneOneTwoNeighborThreeUpgradeTailCoefficient c))
              (oneOneTwoNeighborThreeUpgradeOrthogonalChange c) =
            true)

/-- The supplied integer witnesses for one one two neighbor three upgrade. -/
abbrev OneOneTwoNeighborThreeUpgradeWitness :=
  (Fin 4 → ℤ) × ℕ

/-- The one one two neighbor three upgrade initial bound used to set the finite verification range.
-/
def oneOneTwoNeighborThreeUpgradeInitialBound (c : OneOneTwoNeighborThreeUpgradeCode) :
    ℕ :=
  oneOneTwoSharperTailBound (oneOneTwoNeighborThreeUpgradeTailCoefficient c)

/-- The one one two neighbor three upgrade block count used to set the finite verification range.
-/
def oneOneTwoNeighborThreeUpgradeBlockCount (c : OneOneTwoNeighborThreeUpgradeCode) : ℕ :=
  (oneOneTwoNeighborThreeUpgradeInitialBound c / 16) / 32 + 1

/-- The condition checked during replay of the one one two neighbor three upgrade block certificate.
-/
def oneOneTwoNeighborThreeUpgradeBlockCheck (c : OneOneTwoNeighborThreeUpgradeCode)
    (b : ℕ) (w : Fin 32 → OneOneTwoNeighborThreeUpgradeWitness) : Bool :=
  coordinateAllDecision fun r : Fin 32 ↦
    decide (16 * (32 * b + r.val) + 14 ≤ oneOneTwoNeighborThreeUpgradeInitialBound c →
        matrixValueForReplay (oneOneTwoNeighborThreeUpgradeMatrix c) (w r).1 =
            ((16 * (32 * b + r.val) + 14 : ℕ) : ℤ) ∨
          16 * (32 * b + r.val) + 14 = 30 * (w r).2 ^ 2)

theorem oneOneTwoNeighborThreeUpgradeBlockCheck_sound
    {c : OneOneTwoNeighborThreeUpgradeCode} {b : ℕ}
    {w : Fin 32 → OneOneTwoNeighborThreeUpgradeWitness}
    (h : oneOneTwoNeighborThreeUpgradeBlockCheck c b w = true) :
    ∀ r : Fin 32,
      16 * (32 * b + r.val) + 14 ≤ oneOneTwoNeighborThreeUpgradeInitialBound c →
        matrixValue (oneOneTwoNeighborThreeUpgradeMatrix c) (w r).1 =
            ((16 * (32 * b + r.val) + 14 : ℕ) : ℤ) ∨
          16 * (32 * b + r.val) + 14 = 30 * (w r).2 ^ 2 :=
  by
  have hw := of_coordinateAllDecision_eq_true h
  simpa only [matrixValueForReplay_eq_value] using hw

/-- The data used to verify one one two neighbor three upgrade certificate. -/
abbrev OneOneTwoNeighborThreeUpgradeCertificate :=
  CheckedWitnessBlocks OneOneTwoNeighborThreeUpgradeCode
    (Fin 32 → OneOneTwoNeighborThreeUpgradeWitness) OneOneTwoNeighborThreeUpgradeValid
    oneOneTwoNeighborThreeUpgradeTailCheck oneOneTwoNeighborThreeUpgradeBlockCount
    oneOneTwoNeighborThreeUpgradeBlockCheck

/-- The only possible finite exception is a square multiple of the critical value thirty.
-/
theorem OneOneTwoNeighborThreeUpgradeCertificate.represents_squarefree_or_thirty_square
    (C : OneOneTwoNeighborThreeUpgradeCertificate) {n : ℕ} (_hn : 0 < n)
    (hs : Squarefree n) :
    Represents (oneOneTwoNeighborThreeUpgradeForm C.code) n ∨ ∃ d : ℕ, n = 30 * d ^ 2 :=
  by
  by_cases hle : n ≤ oneOneTwoNeighborThreeUpgradeInitialBound C.code
  · by_cases h14 : n % 16 = 14
    · let k := n / 16
      let b : Fin (oneOneTwoNeighborThreeUpgradeBlockCount C.code) :=
        ⟨k / 32, by dsimp [k, oneOneTwoNeighborThreeUpgradeBlockCount]; omega⟩
      let r : Fin 32 := ⟨k % 32, Nat.mod_lt _ (by decide)⟩
      have heq : 16 * (32 * b.val + r.val) + 14 = n := by dsimp [b, r, k]; omega
      have hw := oneOneTwoNeighborThreeUpgradeBlockCheck_sound (C.checked b)
      rcases hw r (by omega) with hval | hthirty
      · left
        refine
          ⟨(C.witnesses b r).1,
            (matrixValue_eq_form (oneOneTwoNeighborThreeUpgradeMatrix C.code)
                  (C.witnesses b r).1).symm.trans
              ?_⟩
        simpa only [heq] using hval
      · exact Or.inr ⟨(C.witnesses b r).2, by simpa only [heq] using hthirty⟩
    · exact
        Or.inl
          (oneOneTwoNeighborThreeUpgrade_represents_of_seed
            ((oneOneTwoNeighborThree_represents_iff n).mpr
              (squarefree_oneOneTwo_of_mod_sixteen_ne_fourteen hs h14)))
  · have h :
      0 < oneOneTwoNeighborThreeUpgradeTailCoefficient C.code ∧
        ¬16 ∣ oneOneTwoNeighborThreeUpgradeTailCoefficient C.code ∧
          oneOneTwoNeighborThreeUpgradeTailCoefficient C.code ≤ 17946 ∧
            matrixSubformCheck (oneOneTwoNeighborThreeUpgradeMatrix C.code)
                (oneOneTwoNeighborThreePlusMatrix
                  (oneOneTwoNeighborThreeUpgradeTailCoefficient C.code))
                (oneOneTwoNeighborThreeUpgradeOrthogonalChange C.code) =
              true :=
      by
      have hc := C.tail_checked
      unfold oneOneTwoNeighborThreeUpgradeTailCheck at hc
      have ht := of_decide_eq_true hc
      exact ht
    left
    apply matrixSubformCheck_represents h.2.2.2
    rw [oneOneTwoNeighborThreePlusMatrix_form_eq]
    apply (oneOneTwoNeighborThreePlus_represents_iff _ _).mpr
    exact
      oneOneTwoPlus_represents_squarefree_sharper_tail h.1 h.2.1 hs
        (by
          change oneOneTwoNeighborThreeUpgradeInitialBound C.code < n
          omega)

end Freely290
