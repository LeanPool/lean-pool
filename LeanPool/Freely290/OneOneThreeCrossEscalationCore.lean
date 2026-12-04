/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.FiniteCoordinateCheck
public import LeanPool.Freely290.CheckedWitnessBlocks
public import LeanPool.Freely290.OneOneThreeCrossTail

/-! # Finite certificates for truant-twenty-two extensions

Initial slots cover the five exceptional residues modulo 121. Each slot
checks a literal integer witness or an exact square multiple of 110.
A checked orthogonal integer copy of the ternary-plus form supplies the
full infinite squarefree tail.
-/


@[expose] public section

namespace Freely290

/-- The finite indices used in the one one three cross upgrade table. -/
abbrev OneOneThreeCrossUpgradeCode :=
  Fin 19 × Fin 19 × Fin 33

/-- The one one three cross upgrade a data used in the quadratic-form certificates. -/
def oneOneThreeCrossUpgradeA (c : OneOneThreeCrossUpgradeCode) : Fin 3 → ℤ :=
  ![(c.1.val : ℤ) - 9, (c.2.1.val : ℤ) - 9, (c.2.2.val : ℤ) - 16]

/-- The one one three cross upgrade adjugate cross data used in the quadratic-form certificates.
-/
def oneOneThreeCrossUpgradeAdjugateCross (c : OneOneThreeCrossUpgradeCode) : Fin 3 → ℤ :=
  ![11 * oneOneThreeCrossUpgradeA c 0,
    12 * oneOneThreeCrossUpgradeA c 1 - 2 * oneOneThreeCrossUpgradeA c 2,
    -2 * oneOneThreeCrossUpgradeA c 1 + 4 * oneOneThreeCrossUpgradeA c 2]

/-- The one one three cross upgrade delta data used in the quadratic-form certificates. -/
def oneOneThreeCrossUpgradeDelta (c : OneOneThreeCrossUpgradeCode) : ℤ :=
  968 - oneOneThreeCrossUpgradeA c 0 * oneOneThreeCrossUpgradeAdjugateCross c 0 -
      oneOneThreeCrossUpgradeA c 1 * oneOneThreeCrossUpgradeAdjugateCross c 1 -
    oneOneThreeCrossUpgradeA c 2 * oneOneThreeCrossUpgradeAdjugateCross c 2

/-- The condition checked during replay of the one one three cross upgrade certificate. -/
def OneOneThreeCrossUpgradeValid (c : OneOneThreeCrossUpgradeCode) : Prop :=
  0 < oneOneThreeCrossUpgradeDelta c

instance (c : OneOneThreeCrossUpgradeCode) : Decidable (OneOneThreeCrossUpgradeValid c) :=
  inferInstanceAs (Decidable (0 < oneOneThreeCrossUpgradeDelta c))

/-- The finite indices used in the valid one one three cross upgrade table. -/
abbrev ValidOneOneThreeCrossUpgradeCode :=
  { c : OneOneThreeCrossUpgradeCode // OneOneThreeCrossUpgradeValid c }

theorem oneOneThreeCrossUpgradeCode_card :
    Fintype.card OneOneThreeCrossUpgradeCode = 11913 := by
  norm_num [OneOneThreeCrossUpgradeCode, Fintype.card_prod]

private def oneOneThreeCrossUpgradeCount (first : Fin 19) : ℕ :=
  naturalCoordinateSum (fun second : Fin 19 ↦ naturalCoordinateSum (fun third : Fin 33 ↦
    if OneOneThreeCrossUpgradeValid (first, second, third) then 1 else 0))

private def oneOneThreeCrossUpgradeCounts : Fin 19 → ℕ :=
  ![35, 121, 199, 273, 321, 373, 409, 439, 451, 459, 451, 439, 409, 373, 321, 273, 199, 121, 35]

private theorem oneOneThreeCrossUpgradeCountAt00 :
    oneOneThreeCrossUpgradeCount 0 = 35 := by decide +kernel

private theorem oneOneThreeCrossUpgradeCountAt01 :
    oneOneThreeCrossUpgradeCount 1 = 121 := by decide +kernel

private theorem oneOneThreeCrossUpgradeCountAt02 :
    oneOneThreeCrossUpgradeCount 2 = 199 := by decide +kernel

private theorem oneOneThreeCrossUpgradeCountAt03 :
    oneOneThreeCrossUpgradeCount 3 = 273 := by decide +kernel

private theorem oneOneThreeCrossUpgradeCountAt04 :
    oneOneThreeCrossUpgradeCount 4 = 321 := by decide +kernel

private theorem oneOneThreeCrossUpgradeCountAt05 :
    oneOneThreeCrossUpgradeCount 5 = 373 := by decide +kernel

private theorem oneOneThreeCrossUpgradeCountAt06 :
    oneOneThreeCrossUpgradeCount 6 = 409 := by decide +kernel

private theorem oneOneThreeCrossUpgradeCountAt07 :
    oneOneThreeCrossUpgradeCount 7 = 439 := by decide +kernel

private theorem oneOneThreeCrossUpgradeCountAt08 :
    oneOneThreeCrossUpgradeCount 8 = 451 := by decide +kernel

private theorem oneOneThreeCrossUpgradeCountAt09 :
    oneOneThreeCrossUpgradeCount 9 = 459 := by decide +kernel

private theorem oneOneThreeCrossUpgradeCountAt10 :
    oneOneThreeCrossUpgradeCount 10 = 451 := by decide +kernel

private theorem oneOneThreeCrossUpgradeCountAt11 :
    oneOneThreeCrossUpgradeCount 11 = 439 := by decide +kernel

private theorem oneOneThreeCrossUpgradeCountAt12 :
    oneOneThreeCrossUpgradeCount 12 = 409 := by decide +kernel

private theorem oneOneThreeCrossUpgradeCountAt13 :
    oneOneThreeCrossUpgradeCount 13 = 373 := by decide +kernel

private theorem oneOneThreeCrossUpgradeCountAt14 :
    oneOneThreeCrossUpgradeCount 14 = 321 := by decide +kernel

private theorem oneOneThreeCrossUpgradeCountAt15 :
    oneOneThreeCrossUpgradeCount 15 = 273 := by decide +kernel

private theorem oneOneThreeCrossUpgradeCountAt16 :
    oneOneThreeCrossUpgradeCount 16 = 199 := by decide +kernel

private theorem oneOneThreeCrossUpgradeCountAt17 :
    oneOneThreeCrossUpgradeCount 17 = 121 := by decide +kernel

private theorem oneOneThreeCrossUpgradeCountAt18 :
    oneOneThreeCrossUpgradeCount 18 = 35 := by decide +kernel

private theorem oneOneThreeCrossUpgradeCounts_checked (first : Fin 19) :
    oneOneThreeCrossUpgradeCount first =
      oneOneThreeCrossUpgradeCounts first := by
  fin_cases first
  · exact oneOneThreeCrossUpgradeCountAt00
  · exact oneOneThreeCrossUpgradeCountAt01
  · exact oneOneThreeCrossUpgradeCountAt02
  · exact oneOneThreeCrossUpgradeCountAt03
  · exact oneOneThreeCrossUpgradeCountAt04
  · exact oneOneThreeCrossUpgradeCountAt05
  · exact oneOneThreeCrossUpgradeCountAt06
  · exact oneOneThreeCrossUpgradeCountAt07
  · exact oneOneThreeCrossUpgradeCountAt08
  · exact oneOneThreeCrossUpgradeCountAt09
  · exact oneOneThreeCrossUpgradeCountAt10
  · exact oneOneThreeCrossUpgradeCountAt11
  · exact oneOneThreeCrossUpgradeCountAt12
  · exact oneOneThreeCrossUpgradeCountAt13
  · exact oneOneThreeCrossUpgradeCountAt14
  · exact oneOneThreeCrossUpgradeCountAt15
  · exact oneOneThreeCrossUpgradeCountAt16
  · exact oneOneThreeCrossUpgradeCountAt17
  · exact oneOneThreeCrossUpgradeCountAt18

theorem validOneOneThreeCrossUpgradeCode_card :
    Fintype.card ValidOneOneThreeCrossUpgradeCode = 5701 := by
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, ← naturalCoordinateSum_eq_sum]
  change naturalCoordinateSum oneOneThreeCrossUpgradeCount = 5701
  have equal := funext oneOneThreeCrossUpgradeCounts_checked
  rw [equal]
  decide +kernel

/-- The integral matrix for the one one three cross upgrade computation. -/
def oneOneThreeCrossUpgradeMatrix (c : OneOneThreeCrossUpgradeCode) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, oneOneThreeCrossUpgradeA c 0], ![0, 1, 1, oneOneThreeCrossUpgradeA c 1],
    ![0, 0, 3, oneOneThreeCrossUpgradeA c 2], ![0, 0, 0, 22]]

/-- The integral quadratic form used for one one three cross upgrade form. -/
def oneOneThreeCrossUpgradeForm (c : OneOneThreeCrossUpgradeCode) :
    QuadraticForm ℤ (Fin 4 → ℤ) :=
  (oneOneThreeCrossUpgradeMatrix c).toQuadraticForm'

theorem oneOneThreeCrossUpgradeForm_apply (c : OneOneThreeCrossUpgradeCode)
    (x : Fin 4 → ℤ) :
    oneOneThreeCrossUpgradeForm c x =
      x 0 ^ 2 + x 1 ^ 2 + x 1 * x 2 + 3 * x 2 ^ 2 + 22 * x 3 ^ 2 +
            oneOneThreeCrossUpgradeA c 0 * x 0 * x 3 +
          oneOneThreeCrossUpgradeA c 1 * x 1 * x 3 +
        oneOneThreeCrossUpgradeA c 2 * x 2 * x 3 :=
  by
  rw [oneOneThreeCrossUpgradeForm, ← matrixValue_eq_form]
  simp [matrixValue, oneOneThreeCrossUpgradeMatrix, Fin.sum_univ_succ, pow_two]
  ring

theorem oneOneThreeCrossUpgrade_represents_of_seed {c : OneOneThreeCrossUpgradeCode}
    {n : ℕ} (h : Represents oneOneThreeCross n) :
    Represents (oneOneThreeCrossUpgradeForm c) n :=
  by
  obtain ⟨x, hx⟩ := h
  refine ⟨![x 0, x 1, x 2, 0], ?_⟩
  rw [oneOneThreeCrossUpgradeForm_apply]
  simpa [oneOneThreeCross_apply] using hx

/-- The orthogonal-tail input or witness data for one one three cross upgrade orthogonal step. -/
def oneOneThreeCrossUpgradeOrthogonalStep (c : OneOneThreeCrossUpgradeCode) : ℕ :=
  Nat.lcm (22 / Nat.gcd 22 (oneOneThreeCrossUpgradeAdjugateCross c 0).natAbs)
    (Nat.lcm (22 / Nat.gcd 22 (oneOneThreeCrossUpgradeAdjugateCross c 1).natAbs)
      (22 / Nat.gcd 22 (oneOneThreeCrossUpgradeAdjugateCross c 2).natAbs))

/-- The one one three cross upgrade tail coefficient data used in the quadratic-form certificates.
-/
def oneOneThreeCrossUpgradeTailCoefficient (c : OneOneThreeCrossUpgradeCode) : ℕ :=
  (oneOneThreeCrossUpgradeDelta c * (oneOneThreeCrossUpgradeOrthogonalStep c : ℤ) ^ 2 /
      44).toNat

/-- The orthogonal-tail input or witness data for one one three cross upgrade orthogonal change.
-/
def oneOneThreeCrossUpgradeOrthogonalChange (c : OneOneThreeCrossUpgradeCode) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0,
      -((oneOneThreeCrossUpgradeOrthogonalStep c : ℤ) *
            oneOneThreeCrossUpgradeAdjugateCross c 0) /
        22],
    ![0, 1, 0,
      -((oneOneThreeCrossUpgradeOrthogonalStep c : ℤ) *
            oneOneThreeCrossUpgradeAdjugateCross c 1) /
        22],
    ![0, 0, 1,
      -((oneOneThreeCrossUpgradeOrthogonalStep c : ℤ) *
            oneOneThreeCrossUpgradeAdjugateCross c 2) /
        22],
    ![0, 0, 0, (oneOneThreeCrossUpgradeOrthogonalStep c : ℤ)]]

/-- The condition checked during replay of the one one three cross upgrade tail certificate. -/
def oneOneThreeCrossUpgradeTailCheck (c : OneOneThreeCrossUpgradeCode) : Bool :=
  decide
    (0 < oneOneThreeCrossUpgradeTailCoefficient c ∧
      ¬121 ∣ oneOneThreeCrossUpgradeTailCoefficient c ∧
        oneOneThreeCrossUpgradeTailCoefficient c ≤ 10483 ∧
          matrixSubformCheck (oneOneThreeCrossUpgradeMatrix c)
              (oneOneThreeCrossPlusMatrix (oneOneThreeCrossUpgradeTailCoefficient c))
              (oneOneThreeCrossUpgradeOrthogonalChange c) =
            true)

/-- The one one three cross upgrade initial bound used to set the finite verification range. -/
def oneOneThreeCrossUpgradeInitialBound (c : OneOneThreeCrossUpgradeCode) : ℕ :=
  oneOneThreeCrossTailBound (oneOneThreeCrossUpgradeTailCoefficient c)

/-- The finite residue data for one one three cross upgrade residue. -/
def oneOneThreeCrossUpgradeResidue : Fin 5 → ℕ :=
  ![22, 66, 77, 88, 110]

/-- The one one three cross upgrade test value data used in the quadratic-form certificates. -/
def oneOneThreeCrossUpgradeTestValue (k : ℕ) : ℕ :=
  121 * (k / 5) + oneOneThreeCrossUpgradeResidue ⟨k % 5, Nat.mod_lt _ (by decide)⟩

theorem oneOneThreeCrossUpgradeTestValue_class (k : ℕ) (r : Fin 5) :
    oneOneThreeCrossUpgradeTestValue (5 * k + r.val) =
      121 * k + oneOneThreeCrossUpgradeResidue r :=
  by
  have hdiv : (5 * k + r.val) / 5 = k := by omega
  have hmod : (5 * k + r.val) % 5 = r.val := by omega
  simp only [oneOneThreeCrossUpgradeTestValue, hdiv, hmod]

/-- The one one three cross upgrade block count used to set the finite verification range. -/
def oneOneThreeCrossUpgradeBlockCount (c : OneOneThreeCrossUpgradeCode) : ℕ :=
  (5 * (oneOneThreeCrossUpgradeInitialBound c / 121) + 4) / 32 + 1

/-- The supplied integer witnesses for one one three cross upgrade. -/
abbrev OneOneThreeCrossUpgradeWitness :=
  (Fin 4 → ℤ) × ℕ

/-- The condition checked during replay of the one one three cross upgrade block certificate. -/
def oneOneThreeCrossUpgradeBlockCheck (c : OneOneThreeCrossUpgradeCode) (b : ℕ)
    (w : Fin 32 → OneOneThreeCrossUpgradeWitness) : Bool :=
  coordinateAllDecision fun r : Fin 32 ↦
    decide (oneOneThreeCrossUpgradeTestValue (32 * b + r.val) ≤
          oneOneThreeCrossUpgradeInitialBound c →
        matrixValueForReplay (oneOneThreeCrossUpgradeMatrix c) (w r).1 =
            (oneOneThreeCrossUpgradeTestValue (32 * b + r.val) : ℤ) ∨
          oneOneThreeCrossUpgradeTestValue (32 * b + r.val) = 110 * (w r).2 ^ 2)

theorem oneOneThreeCrossUpgradeBlockCheck_sound {c : OneOneThreeCrossUpgradeCode} {b : ℕ}
    {w : Fin 32 → OneOneThreeCrossUpgradeWitness}
    (h : oneOneThreeCrossUpgradeBlockCheck c b w = true) :
    ∀ r : Fin 32,
      oneOneThreeCrossUpgradeTestValue (32 * b + r.val) ≤
          oneOneThreeCrossUpgradeInitialBound c →
        matrixValue (oneOneThreeCrossUpgradeMatrix c) (w r).1 =
            (oneOneThreeCrossUpgradeTestValue (32 * b + r.val) : ℤ) ∨
          oneOneThreeCrossUpgradeTestValue (32 * b + r.val) = 110 * (w r).2 ^ 2 :=
  by
  have hw := of_coordinateAllDecision_eq_true h
  simpa only [matrixValueForReplay_eq_value] using hw

/-- The data used to verify one one three cross upgrade certificate. -/
abbrev OneOneThreeCrossUpgradeCertificate :=
  CheckedWitnessBlocks OneOneThreeCrossUpgradeCode
    (Fin 32 → OneOneThreeCrossUpgradeWitness) OneOneThreeCrossUpgradeValid
    oneOneThreeCrossUpgradeTailCheck oneOneThreeCrossUpgradeBlockCount
    oneOneThreeCrossUpgradeBlockCheck

theorem OneOneThreeCrossUpgradeCertificate.represents_squarefree_or_critical_square
    (C : OneOneThreeCrossUpgradeCertificate) {n : ℕ} (_hn : 0 < n) (hs : Squarefree n) :
    Represents (oneOneThreeCrossUpgradeForm C.code) n ∨ ∃ d : ℕ, n = 110 * d ^ 2 :=
  by
  by_cases hle : n ≤ oneOneThreeCrossUpgradeInitialBound C.code
  · by_cases hbad :
      n % 121 = 22 ∨ n % 121 = 66 ∨ n % 121 = 77 ∨ n % 121 = 88 ∨ n % 121 = 110
    · have hind :
        ∃ k : ℕ, k ≤ 5 * (n / 121) + 4 ∧ oneOneThreeCrossUpgradeTestValue k = n :=
        by
        rcases hbad with h22 | h66 | h77 | h88 | h110
        · refine ⟨5 * (n / 121), by omega, ?_⟩
          have hv := oneOneThreeCrossUpgradeTestValue_class (n / 121) 0
          norm_num [oneOneThreeCrossUpgradeResidue] at hv
          omega
        · refine ⟨5 * (n / 121) + 1, by omega, ?_⟩
          have hv := oneOneThreeCrossUpgradeTestValue_class (n / 121) 1
          norm_num [oneOneThreeCrossUpgradeResidue] at hv
          omega
        · refine ⟨5 * (n / 121) + 2, by omega, ?_⟩
          have hv := oneOneThreeCrossUpgradeTestValue_class (n / 121) 2
          norm_num [oneOneThreeCrossUpgradeResidue] at hv
          omega
        · refine ⟨5 * (n / 121) + 3, by omega, ?_⟩
          have hv := oneOneThreeCrossUpgradeTestValue_class (n / 121) 3
          norm_num [oneOneThreeCrossUpgradeResidue] at hv
          omega
        · refine ⟨5 * (n / 121) + 4, by omega, ?_⟩
          have hv := oneOneThreeCrossUpgradeTestValue_class (n / 121) 4
          norm_num [oneOneThreeCrossUpgradeResidue] at hv
          omega
      obtain ⟨k, hk, hkn⟩ := hind
      let b : Fin (oneOneThreeCrossUpgradeBlockCount C.code) :=
        ⟨k / 32, by dsimp [oneOneThreeCrossUpgradeBlockCount]; omega⟩
      let r : Fin 32 := ⟨k % 32, Nat.mod_lt _ (by decide)⟩
      have heq : oneOneThreeCrossUpgradeTestValue (32 * b.val + r.val) = n :=
        by
        have he : 32 * b.val + r.val = k := by dsimp [b, r]; omega
        rw [he, hkn]
      have hw := oneOneThreeCrossUpgradeBlockCheck_sound (C.checked b)
      rcases hw r (by omega) with hval | h110
      · left
        refine
          ⟨(C.witnesses b r).1,
            (matrixValue_eq_form (oneOneThreeCrossUpgradeMatrix C.code)
                  (C.witnesses b r).1).symm.trans
              ?_⟩
        simpa only [heq] using hval
      · exact Or.inr ⟨(C.witnesses b r).2, by simpa only [heq] using h110⟩
    · exact
        Or.inl
          (oneOneThreeCrossUpgrade_represents_of_seed
            (squarefree_oneOneThreeCross_of_mod_good hs (by tauto) (by tauto) (by tauto)
              (by tauto) (by tauto)))
  · have hc := C.tail_checked
    unfold oneOneThreeCrossUpgradeTailCheck at hc
    have h := of_decide_eq_true hc
    left
    apply matrixSubformCheck_represents h.2.2.2
    rw [oneOneThreeCrossPlusMatrix_form_eq]
    exact
      oneOneThreeCrossPlus_represents_squarefree_tail h.1 h.2.1 hs
        (by
          change oneOneThreeCrossUpgradeInitialBound C.code < n
          omega)

end Freely290
