/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.FiniteCoordinateCheck
public import LeanPool.Freely290.CheckedWitnessBlocks
public import LeanPool.Freely290.OneTwoThreeNeighborSeventeenTail

/-! # Finite certificates for truant-seventeen extensions

Initial slots cover the eight exceptional residues modulo 289. Each slot
checks a literal integer witness or an exact square multiple of 34.
A checked orthogonal integer copy of the ternary-plus form supplies the
full infinite squarefree tail.
-/


@[expose] public section

namespace Freely290

/-- The finite indices used in the one two three neighbor seventeen upgrade table. -/
abbrev OneTwoThreeNeighborSeventeenUpgradeCode :=
  Fin 17 × Fin 23 × Fin 29

/-- The one two three neighbor seventeen upgrade a data used in the quadratic-form certificates.
-/
def oneTwoThreeNeighborSeventeenUpgradeA (c : OneTwoThreeNeighborSeventeenUpgradeCode) :
    Fin 3 → ℤ :=
  ![(c.1.val : ℤ) - 8, (c.2.1.val : ℤ) - 11, (c.2.2.val : ℤ) - 14]

/-- The one two three neighbor seventeen upgrade adjugate cross data used in the quadratic-form
certificates.
-/
def oneTwoThreeNeighborSeventeenUpgradeAdjugateCross
    (c : OneTwoThreeNeighborSeventeenUpgradeCode) : Fin 3 → ℤ :=
  ![20 * oneTwoThreeNeighborSeventeenUpgradeA c 0 -
        4 * oneTwoThreeNeighborSeventeenUpgradeA c 1 +
      2 * oneTwoThreeNeighborSeventeenUpgradeA c 2,
    -4 * oneTwoThreeNeighborSeventeenUpgradeA c 0 +
        11 * oneTwoThreeNeighborSeventeenUpgradeA c 1 +
      3 * oneTwoThreeNeighborSeventeenUpgradeA c 2,
    2 * oneTwoThreeNeighborSeventeenUpgradeA c 0 +
        3 * oneTwoThreeNeighborSeventeenUpgradeA c 1 +
      7 * oneTwoThreeNeighborSeventeenUpgradeA c 2]

/-- The one two three neighbor seventeen upgrade delta data used in the quadratic-form certificates.
-/
def oneTwoThreeNeighborSeventeenUpgradeDelta
    (c : OneTwoThreeNeighborSeventeenUpgradeCode) : ℤ :=
  1156 -
        oneTwoThreeNeighborSeventeenUpgradeA c 0 *
          oneTwoThreeNeighborSeventeenUpgradeAdjugateCross c 0 -
      oneTwoThreeNeighborSeventeenUpgradeA c 1 *
        oneTwoThreeNeighborSeventeenUpgradeAdjugateCross c 1 -
    oneTwoThreeNeighborSeventeenUpgradeA c 2 *
      oneTwoThreeNeighborSeventeenUpgradeAdjugateCross c 2

/-- The condition checked during replay of the one two three neighbor seventeen upgrade certificate.
-/
def OneTwoThreeNeighborSeventeenUpgradeValid
    (c : OneTwoThreeNeighborSeventeenUpgradeCode) : Prop :=
  0 < oneTwoThreeNeighborSeventeenUpgradeDelta c

instance (c : OneTwoThreeNeighborSeventeenUpgradeCode) :
    Decidable (OneTwoThreeNeighborSeventeenUpgradeValid c) :=
  inferInstanceAs (Decidable (0 < oneTwoThreeNeighborSeventeenUpgradeDelta c))

/-- The finite indices used in the valid one two three neighbor seventeen upgrade table. -/
abbrev ValidOneTwoThreeNeighborSeventeenUpgradeCode :=
  { c : OneTwoThreeNeighborSeventeenUpgradeCode //
    OneTwoThreeNeighborSeventeenUpgradeValid c }

theorem oneTwoThreeNeighborSeventeenUpgradeCode_card :
    Fintype.card OneTwoThreeNeighborSeventeenUpgradeCode = 11339 := by
  norm_num [OneTwoThreeNeighborSeventeenUpgradeCode, Fintype.card_prod]

private def oneTwoThreeNeighborSeventeenUpgradeCount (first : Fin 17) : ℕ :=
  naturalCoordinateSum (fun second : Fin 23 ↦ naturalCoordinateSum (fun third : Fin 29 ↦
    if OneTwoThreeNeighborSeventeenUpgradeValid (first, second, third) then 1 else 0))

private def oneTwoThreeNeighborSeventeenUpgradeCounts : Fin 17 → ℕ :=
  ![27, 124, 209, 282, 335, 382, 413, 438, 439, 438, 413, 382, 335, 282, 209, 124, 27]

private theorem oneTwoThreeNeighborSeventeenUpgradeCountAt00 :
    oneTwoThreeNeighborSeventeenUpgradeCount 0 = 27 := by decide +kernel

private theorem oneTwoThreeNeighborSeventeenUpgradeCountAt01 :
    oneTwoThreeNeighborSeventeenUpgradeCount 1 = 124 := by decide +kernel

private theorem oneTwoThreeNeighborSeventeenUpgradeCountAt02 :
    oneTwoThreeNeighborSeventeenUpgradeCount 2 = 209 := by decide +kernel

private theorem oneTwoThreeNeighborSeventeenUpgradeCountAt03 :
    oneTwoThreeNeighborSeventeenUpgradeCount 3 = 282 := by decide +kernel

private theorem oneTwoThreeNeighborSeventeenUpgradeCountAt04 :
    oneTwoThreeNeighborSeventeenUpgradeCount 4 = 335 := by decide +kernel

private theorem oneTwoThreeNeighborSeventeenUpgradeCountAt05 :
    oneTwoThreeNeighborSeventeenUpgradeCount 5 = 382 := by decide +kernel

private theorem oneTwoThreeNeighborSeventeenUpgradeCountAt06 :
    oneTwoThreeNeighborSeventeenUpgradeCount 6 = 413 := by decide +kernel

private theorem oneTwoThreeNeighborSeventeenUpgradeCountAt07 :
    oneTwoThreeNeighborSeventeenUpgradeCount 7 = 438 := by decide +kernel

private theorem oneTwoThreeNeighborSeventeenUpgradeCountAt08 :
    oneTwoThreeNeighborSeventeenUpgradeCount 8 = 439 := by decide +kernel

private theorem oneTwoThreeNeighborSeventeenUpgradeCountAt09 :
    oneTwoThreeNeighborSeventeenUpgradeCount 9 = 438 := by decide +kernel

private theorem oneTwoThreeNeighborSeventeenUpgradeCountAt10 :
    oneTwoThreeNeighborSeventeenUpgradeCount 10 = 413 := by decide +kernel

private theorem oneTwoThreeNeighborSeventeenUpgradeCountAt11 :
    oneTwoThreeNeighborSeventeenUpgradeCount 11 = 382 := by decide +kernel

private theorem oneTwoThreeNeighborSeventeenUpgradeCountAt12 :
    oneTwoThreeNeighborSeventeenUpgradeCount 12 = 335 := by decide +kernel

private theorem oneTwoThreeNeighborSeventeenUpgradeCountAt13 :
    oneTwoThreeNeighborSeventeenUpgradeCount 13 = 282 := by decide +kernel

private theorem oneTwoThreeNeighborSeventeenUpgradeCountAt14 :
    oneTwoThreeNeighborSeventeenUpgradeCount 14 = 209 := by decide +kernel

private theorem oneTwoThreeNeighborSeventeenUpgradeCountAt15 :
    oneTwoThreeNeighborSeventeenUpgradeCount 15 = 124 := by decide +kernel

private theorem oneTwoThreeNeighborSeventeenUpgradeCountAt16 :
    oneTwoThreeNeighborSeventeenUpgradeCount 16 = 27 := by decide +kernel

private theorem oneTwoThreeNeighborSeventeenUpgradeCounts_checked (first : Fin 17) :
    oneTwoThreeNeighborSeventeenUpgradeCount first =
      oneTwoThreeNeighborSeventeenUpgradeCounts first := by
  fin_cases first
  · exact oneTwoThreeNeighborSeventeenUpgradeCountAt00
  · exact oneTwoThreeNeighborSeventeenUpgradeCountAt01
  · exact oneTwoThreeNeighborSeventeenUpgradeCountAt02
  · exact oneTwoThreeNeighborSeventeenUpgradeCountAt03
  · exact oneTwoThreeNeighborSeventeenUpgradeCountAt04
  · exact oneTwoThreeNeighborSeventeenUpgradeCountAt05
  · exact oneTwoThreeNeighborSeventeenUpgradeCountAt06
  · exact oneTwoThreeNeighborSeventeenUpgradeCountAt07
  · exact oneTwoThreeNeighborSeventeenUpgradeCountAt08
  · exact oneTwoThreeNeighborSeventeenUpgradeCountAt09
  · exact oneTwoThreeNeighborSeventeenUpgradeCountAt10
  · exact oneTwoThreeNeighborSeventeenUpgradeCountAt11
  · exact oneTwoThreeNeighborSeventeenUpgradeCountAt12
  · exact oneTwoThreeNeighborSeventeenUpgradeCountAt13
  · exact oneTwoThreeNeighborSeventeenUpgradeCountAt14
  · exact oneTwoThreeNeighborSeventeenUpgradeCountAt15
  · exact oneTwoThreeNeighborSeventeenUpgradeCountAt16

theorem validOneTwoThreeNeighborSeventeenUpgradeCode_card :
    Fintype.card ValidOneTwoThreeNeighborSeventeenUpgradeCode = 4859 := by
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, ← naturalCoordinateSum_eq_sum]
  change naturalCoordinateSum oneTwoThreeNeighborSeventeenUpgradeCount = 4859
  have equal := funext oneTwoThreeNeighborSeventeenUpgradeCounts_checked
  rw [equal]
  decide +kernel

/-- The integral matrix for the one two three neighbor seventeen upgrade computation. -/
def oneTwoThreeNeighborSeventeenUpgradeMatrix
    (c : OneTwoThreeNeighborSeventeenUpgradeCode) : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, oneTwoThreeNeighborSeventeenUpgradeA c 0],
    ![0, 2, -2, oneTwoThreeNeighborSeventeenUpgradeA c 1],
    ![0, 0, 3, oneTwoThreeNeighborSeventeenUpgradeA c 2], ![0, 0, 0, 17]]

/-- The integral quadratic form used for one two three neighbor seventeen upgrade form. -/
def oneTwoThreeNeighborSeventeenUpgradeForm
    (c : OneTwoThreeNeighborSeventeenUpgradeCode) : QuadraticForm ℤ (Fin 4 → ℤ) :=
  (oneTwoThreeNeighborSeventeenUpgradeMatrix c).toQuadraticForm'

theorem oneTwoThreeNeighborSeventeenUpgradeForm_apply
    (c : OneTwoThreeNeighborSeventeenUpgradeCode) (x : Fin 4 → ℤ) :
    oneTwoThreeNeighborSeventeenUpgradeForm c x =
      x 0 ^ 2 + x 0 * x 1 - x 0 * x 2 + 2 * x 1 ^ 2 - 2 * x 1 * x 2 + 3 * x 2 ^ 2 +
              17 * x 3 ^ 2 +
            oneTwoThreeNeighborSeventeenUpgradeA c 0 * x 0 * x 3 +
          oneTwoThreeNeighborSeventeenUpgradeA c 1 * x 1 * x 3 +
        oneTwoThreeNeighborSeventeenUpgradeA c 2 * x 2 * x 3 :=
  by
  rw [oneTwoThreeNeighborSeventeenUpgradeForm, ← matrixValue_eq_form]
  simp [matrixValue, oneTwoThreeNeighborSeventeenUpgradeMatrix, Fin.sum_univ_succ,
    pow_two]
  ring

theorem oneTwoThreeNeighborSeventeenUpgrade_represents_of_seed
    {c : OneTwoThreeNeighborSeventeenUpgradeCode} {n : ℕ}
    (h : Represents oneTwoThreeNeighborSeventeen n) :
    Represents (oneTwoThreeNeighborSeventeenUpgradeForm c) n :=
  by
  obtain ⟨x, hx⟩ := h
  refine ⟨![x 0, x 1, x 2, 0], ?_⟩
  rw [oneTwoThreeNeighborSeventeenUpgradeForm_apply]
  simpa [oneTwoThreeNeighborSeventeen_apply] using hx

/-- The orthogonal-tail input or witness data for one two three neighbor seventeen upgrade
orthogonal step.
-/
def oneTwoThreeNeighborSeventeenUpgradeOrthogonalStep
    (c : OneTwoThreeNeighborSeventeenUpgradeCode) : ℕ :=
  Nat.lcm (34 / Nat.gcd 34 (oneTwoThreeNeighborSeventeenUpgradeAdjugateCross c 0).natAbs)
    (Nat.lcm
      (34 / Nat.gcd 34 (oneTwoThreeNeighborSeventeenUpgradeAdjugateCross c 1).natAbs)
      (34 / Nat.gcd 34 (oneTwoThreeNeighborSeventeenUpgradeAdjugateCross c 2).natAbs))

/-- The one two three neighbor seventeen upgrade tail coefficient data used in the quadratic-form
certificates.
-/
def oneTwoThreeNeighborSeventeenUpgradeTailCoefficient
    (c : OneTwoThreeNeighborSeventeenUpgradeCode) : ℕ :=
  (oneTwoThreeNeighborSeventeenUpgradeDelta c *
        (oneTwoThreeNeighborSeventeenUpgradeOrthogonalStep c : ℤ) ^ 2 /
      68).toNat

/-- The orthogonal-tail input or witness data for one two three neighbor seventeen upgrade
orthogonal change.
-/
def oneTwoThreeNeighborSeventeenUpgradeOrthogonalChange
    (c : OneTwoThreeNeighborSeventeenUpgradeCode) : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0,
      -((oneTwoThreeNeighborSeventeenUpgradeOrthogonalStep c : ℤ) *
            oneTwoThreeNeighborSeventeenUpgradeAdjugateCross c 0) /
        34],
    ![0, 1, 0,
      -((oneTwoThreeNeighborSeventeenUpgradeOrthogonalStep c : ℤ) *
            oneTwoThreeNeighborSeventeenUpgradeAdjugateCross c 1) /
        34],
    ![0, 0, 1,
      -((oneTwoThreeNeighborSeventeenUpgradeOrthogonalStep c : ℤ) *
            oneTwoThreeNeighborSeventeenUpgradeAdjugateCross c 2) /
        34],
    ![0, 0, 0, (oneTwoThreeNeighborSeventeenUpgradeOrthogonalStep c : ℤ)]]

/-- The condition checked during replay of the one two three neighbor seventeen upgrade tail
certificate.
-/
def oneTwoThreeNeighborSeventeenUpgradeTailCheck
    (c : OneTwoThreeNeighborSeventeenUpgradeCode) : Bool :=
  decide
    (0 < oneTwoThreeNeighborSeventeenUpgradeTailCoefficient c ∧
      ¬289 ∣ oneTwoThreeNeighborSeventeenUpgradeTailCoefficient c ∧
        oneTwoThreeNeighborSeventeenUpgradeTailCoefficient c ≤ 19533 ∧
          matrixSubformCheck (oneTwoThreeNeighborSeventeenUpgradeMatrix c)
              (oneTwoThreeNeighborSeventeenPlusMatrix
                (oneTwoThreeNeighborSeventeenUpgradeTailCoefficient c))
              (oneTwoThreeNeighborSeventeenUpgradeOrthogonalChange c) =
            true)

/-- The one two three neighbor seventeen upgrade initial bound used to set the finite verification
range.
-/
def oneTwoThreeNeighborSeventeenUpgradeInitialBound
    (c : OneTwoThreeNeighborSeventeenUpgradeCode) : ℕ :=
  oneTwoThreeNeighborSeventeenTailBound
    (oneTwoThreeNeighborSeventeenUpgradeTailCoefficient c)

/-- The finite residue data for one two three neighbor seventeen upgrade residue. -/
def oneTwoThreeNeighborSeventeenUpgradeResidue : Fin 8 → ℕ :=
  ![17, 34, 68, 136, 153, 221, 255, 272]

/-- The one two three neighbor seventeen upgrade test value data used in the quadratic-form
certificates.
-/
def oneTwoThreeNeighborSeventeenUpgradeTestValue (k : ℕ) : ℕ :=
  289 * (k / 8) +
    oneTwoThreeNeighborSeventeenUpgradeResidue ⟨k % 8, Nat.mod_lt _ (by decide)⟩

theorem oneTwoThreeNeighborSeventeenUpgradeTestValue_class (k : ℕ) (r : Fin 8) :
    oneTwoThreeNeighborSeventeenUpgradeTestValue (8 * k + r.val) =
      289 * k + oneTwoThreeNeighborSeventeenUpgradeResidue r :=
  by
  have hdiv : (8 * k + r.val) / 8 = k := by omega
  have hmod : (8 * k + r.val) % 8 = r.val := by omega
  simp only [oneTwoThreeNeighborSeventeenUpgradeTestValue, hdiv, hmod]

/-- The one two three neighbor seventeen upgrade block count used to set the finite verification
range.
-/
def oneTwoThreeNeighborSeventeenUpgradeBlockCount
    (c : OneTwoThreeNeighborSeventeenUpgradeCode) : ℕ :=
  (8 * (oneTwoThreeNeighborSeventeenUpgradeInitialBound c / 289) + 7) / 32 + 1

/-- The supplied integer witnesses for one two three neighbor seventeen upgrade. -/
abbrev OneTwoThreeNeighborSeventeenUpgradeWitness :=
  (Fin 4 → ℤ) × ℕ

/-- The condition checked during replay of the one two three neighbor seventeen upgrade block
certificate.
-/
def oneTwoThreeNeighborSeventeenUpgradeBlockCheck
    (c : OneTwoThreeNeighborSeventeenUpgradeCode) (b : ℕ)
    (w : Fin 32 → OneTwoThreeNeighborSeventeenUpgradeWitness) : Bool :=
  coordinateAllDecision fun r : Fin 32 ↦
    decide (oneTwoThreeNeighborSeventeenUpgradeTestValue (32 * b + r.val) ≤
          oneTwoThreeNeighborSeventeenUpgradeInitialBound c →
        matrixValueForReplay (oneTwoThreeNeighborSeventeenUpgradeMatrix c) (w r).1 =
            (oneTwoThreeNeighborSeventeenUpgradeTestValue (32 * b + r.val) : ℤ) ∨
          oneTwoThreeNeighborSeventeenUpgradeTestValue (32 * b + r.val) =
            34 * (w r).2 ^ 2)

theorem oneTwoThreeNeighborSeventeenUpgradeBlockCheck_sound
    {c : OneTwoThreeNeighborSeventeenUpgradeCode} {b : ℕ}
    {w : Fin 32 → OneTwoThreeNeighborSeventeenUpgradeWitness}
    (h : oneTwoThreeNeighborSeventeenUpgradeBlockCheck c b w = true) :
    ∀ r : Fin 32,
      oneTwoThreeNeighborSeventeenUpgradeTestValue (32 * b + r.val) ≤
          oneTwoThreeNeighborSeventeenUpgradeInitialBound c →
        matrixValue (oneTwoThreeNeighborSeventeenUpgradeMatrix c) (w r).1 =
            (oneTwoThreeNeighborSeventeenUpgradeTestValue (32 * b + r.val) : ℤ) ∨
          oneTwoThreeNeighborSeventeenUpgradeTestValue (32 * b + r.val) =
            34 * (w r).2 ^ 2 :=
  by
  have hw := of_coordinateAllDecision_eq_true h
  simpa only [matrixValueForReplay_eq_value] using hw

/-- The data used to verify one two three neighbor seventeen upgrade certificate. -/
abbrev OneTwoThreeNeighborSeventeenUpgradeCertificate :=
  CheckedWitnessBlocks OneTwoThreeNeighborSeventeenUpgradeCode
    (Fin 32 → OneTwoThreeNeighborSeventeenUpgradeWitness) OneTwoThreeNeighborSeventeenUpgradeValid
    oneTwoThreeNeighborSeventeenUpgradeTailCheck oneTwoThreeNeighborSeventeenUpgradeBlockCount
    oneTwoThreeNeighborSeventeenUpgradeBlockCheck

theorem
  OneTwoThreeNeighborSeventeenUpgradeCertificate.represents_squarefree_or_critical_square
    (C : OneTwoThreeNeighborSeventeenUpgradeCertificate) {n : ℕ} (_hn : 0 < n)
    (hs : Squarefree n) :
    Represents (oneTwoThreeNeighborSeventeenUpgradeForm C.code) n ∨
      ∃ d : ℕ, n = 34 * d ^ 2 :=
  by
  by_cases hle : n ≤ oneTwoThreeNeighborSeventeenUpgradeInitialBound C.code
  · by_cases hbad :
      n % 289 = 17 ∨
        n % 289 = 34 ∨
          n % 289 = 68 ∨
            n % 289 = 136 ∨ n % 289 = 153 ∨ n % 289 = 221 ∨ n % 289 = 255 ∨ n % 289 = 272
    · have hind :
        ∃ k : ℕ,
          k ≤ 8 * (n / 289) + 7 ∧ oneTwoThreeNeighborSeventeenUpgradeTestValue k = n :=
        by
        rcases hbad with h17 | h34 | h68 | h136 | h153 | h221 | h255 | h272
        · refine ⟨8 * (n / 289), by omega, ?_⟩
          have hv := oneTwoThreeNeighborSeventeenUpgradeTestValue_class (n / 289) 0
          norm_num [oneTwoThreeNeighborSeventeenUpgradeResidue] at hv
          omega
        · refine ⟨8 * (n / 289) + 1, by omega, ?_⟩
          have hv := oneTwoThreeNeighborSeventeenUpgradeTestValue_class (n / 289) 1
          norm_num [oneTwoThreeNeighborSeventeenUpgradeResidue] at hv
          omega
        · refine ⟨8 * (n / 289) + 2, by omega, ?_⟩
          have hv := oneTwoThreeNeighborSeventeenUpgradeTestValue_class (n / 289) 2
          norm_num [oneTwoThreeNeighborSeventeenUpgradeResidue] at hv
          omega
        · refine ⟨8 * (n / 289) + 3, by omega, ?_⟩
          have hv := oneTwoThreeNeighborSeventeenUpgradeTestValue_class (n / 289) 3
          norm_num [oneTwoThreeNeighborSeventeenUpgradeResidue] at hv
          omega
        · refine ⟨8 * (n / 289) + 4, by omega, ?_⟩
          have hv := oneTwoThreeNeighborSeventeenUpgradeTestValue_class (n / 289) 4
          norm_num [oneTwoThreeNeighborSeventeenUpgradeResidue] at hv
          omega
        · refine ⟨8 * (n / 289) + 5, by omega, ?_⟩
          have hv := oneTwoThreeNeighborSeventeenUpgradeTestValue_class (n / 289) 5
          norm_num [oneTwoThreeNeighborSeventeenUpgradeResidue] at hv
          omega
        · refine ⟨8 * (n / 289) + 6, by omega, ?_⟩
          have hv := oneTwoThreeNeighborSeventeenUpgradeTestValue_class (n / 289) 6
          norm_num [oneTwoThreeNeighborSeventeenUpgradeResidue] at hv
          omega
        · refine ⟨8 * (n / 289) + 7, by omega, ?_⟩
          have hv := oneTwoThreeNeighborSeventeenUpgradeTestValue_class (n / 289) 7
          norm_num [oneTwoThreeNeighborSeventeenUpgradeResidue] at hv
          omega
      obtain ⟨k, hk, hkn⟩ := hind
      let b : Fin (oneTwoThreeNeighborSeventeenUpgradeBlockCount C.code) :=
        ⟨k / 32, by dsimp [oneTwoThreeNeighborSeventeenUpgradeBlockCount]; omega⟩
      let r : Fin 32 := ⟨k % 32, Nat.mod_lt _ (by decide)⟩
      have heq : oneTwoThreeNeighborSeventeenUpgradeTestValue (32 * b.val + r.val) = n :=
        by
        have he : 32 * b.val + r.val = k := by dsimp [b, r]; omega
        rw [he, hkn]
      have hw := oneTwoThreeNeighborSeventeenUpgradeBlockCheck_sound (C.checked b)
      rcases hw r (by omega) with hval | h34
      · left
        refine
          ⟨(C.witnesses b r).1,
            (matrixValue_eq_form (oneTwoThreeNeighborSeventeenUpgradeMatrix C.code)
                  (C.witnesses b r).1).symm.trans
              ?_⟩
        simpa only [heq] using hval
      · exact Or.inr ⟨(C.witnesses b r).2, by simpa only [heq] using h34⟩
    · exact
        Or.inl
          (oneTwoThreeNeighborSeventeenUpgrade_represents_of_seed
            (squarefree_oneTwoThreeNeighborSeventeen_of_mod_good hs (by tauto) (by tauto)
              (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto)))
  · have hc := C.tail_checked
    unfold oneTwoThreeNeighborSeventeenUpgradeTailCheck at hc
    have h := of_decide_eq_true hc
    left
    apply matrixSubformCheck_represents h.2.2.2
    rw [oneTwoThreeNeighborSeventeenPlusMatrix_form_eq]
    exact
      oneTwoThreeNeighborSeventeenPlus_represents_squarefree_tail h.1 h.2.1 hs
        (by
          change oneTwoThreeNeighborSeventeenUpgradeInitialBound C.code < n
          omega)

end Freely290
