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

/-! # Universal positive truant-seven extensions of the 122 seed

Most representatives contain a diagonal 122 tail whose fourth coefficient
is not divisible by eight. The remaining representatives use an integral
coset of three squares. Both arguments give infinite tails, and the finite
initial witnesses below are checked separately in the kernel.
-/


@[expose] public section

namespace Freely290

/-- A square modulo four is the parity of its root. -/
theorem square_mod_four_eq_mod_two (a : ℤ) : a ^ 2 % 4 = a % 2 :=
  by
  have hmod : a ^ 2 % 4 = (a % 4) ^ 2 % 4 := by
    simpa only [pow_two] using Int.mul_emod a a 4
  have htwo : a % 2 = (a % 4) % 2 := by omega
  have hlo : 0 ≤ a % 4 := Int.emod_nonneg _ (by decide)
  have hhi : a % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  rw [hmod, htwo]
  interval_cases a % 4 <;> norm_num

/--
A value congruent to one modulo four has a three-square witness with an opposite-parity pair.
-/
theorem threeSquares_opposite_parity_of_mod_four {n : ℕ} (h : Represents threeSquares n)
    (hn : n % 4 = 1) : ∃ s u v : ℤ, s ^ 2 + u ^ 2 + v ^ 2 = (n : ℤ) ∧ u % 2 ≠ v % 2 :=
  by
  obtain ⟨x, hx⟩ := h
  rw [threeSquares_apply] at hx
  have hnZ : (n : ℤ) % 4 = 1 := by exact_mod_cast hn
  have hmod := congrArg (fun z : ℤ ↦ z % 4) hx
  rw [hnZ] at hmod
  norm_num [Int.add_emod, square_mod_four_eq_mod_two] at hmod
  by_cases h12 : x 1 % 2 = x 2 % 2
  · have h01 : x 0 % 2 ≠ x 1 % 2 := by omega
    refine ⟨x 2, x 0, x 1, ?_, h01⟩
    linarith
  · exact ⟨x 0, x 1, x 2, hx, h12⟩

/-- The finite indices used in the one two two upgrade table. -/
abbrev OneTwoTwoUpgradeCode :=
  Fin 11 × Fin 15 × Fin 15

/-- The one two two upgrade a data used in the quadratic-form certificates. -/
def oneTwoTwoUpgradeA (c : OneTwoTwoUpgradeCode) : Fin 3 → ℤ :=
  ![(c.1.val : ℤ) - 5, (c.2.1.val : ℤ) - 7, (c.2.2.val : ℤ) - 7]

/-- The one two two upgrade delta data used in the quadratic-form certificates. -/
def oneTwoTwoUpgradeDelta (c : OneTwoTwoUpgradeCode) : ℤ :=
  112 - 4 * oneTwoTwoUpgradeA c 0 ^ 2 - 2 * oneTwoTwoUpgradeA c 1 ^ 2 -
    2 * oneTwoTwoUpgradeA c 2 ^ 2

/-- The condition checked during replay of the one two two upgrade certificate. -/
def OneTwoTwoUpgradeValid (c : OneTwoTwoUpgradeCode) : Prop :=
  0 < oneTwoTwoUpgradeDelta c

instance (c : OneTwoTwoUpgradeCode) : Decidable (OneTwoTwoUpgradeValid c) :=
  inferInstanceAs (Decidable (0 < oneTwoTwoUpgradeDelta c))

/-- The finite indices used in the valid one two two upgrade table. -/
abbrev ValidOneTwoTwoUpgradeCode :=
  { c : OneTwoTwoUpgradeCode // OneTwoTwoUpgradeValid c }

theorem oneTwoTwoUpgradeCode_card : Fintype.card OneTwoTwoUpgradeCode = 2475 := by
  norm_num [OneTwoTwoUpgradeCode, Fintype.card_prod]

theorem validOneTwoTwoUpgradeCode_card : Fintype.card ValidOneTwoTwoUpgradeCode = 1243 := by
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  decide +kernel

/-- The integral matrix for the one two two upgrade computation. -/
def oneTwoTwoUpgradeMatrix (c : OneTwoTwoUpgradeCode) : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, oneTwoTwoUpgradeA c 0], ![0, 2, 0, oneTwoTwoUpgradeA c 1],
    ![0, 0, 2, oneTwoTwoUpgradeA c 2], ![0, 0, 0, 7]]

/-- The integral quadratic form used for one two two upgrade form. -/
def oneTwoTwoUpgradeForm (c : OneTwoTwoUpgradeCode) : QuadraticForm ℤ (Fin 4 → ℤ) :=
  (oneTwoTwoUpgradeMatrix c).toQuadraticForm'

theorem oneTwoTwoUpgradeForm_apply (c : OneTwoTwoUpgradeCode) (u : Fin 4 → ℤ) :
    oneTwoTwoUpgradeForm c u =
      u 0 ^ 2 + 2 * u 1 ^ 2 + 2 * u 2 ^ 2 + 7 * u 3 ^ 2 +
            oneTwoTwoUpgradeA c 0 * u 0 * u 3 +
          oneTwoTwoUpgradeA c 1 * u 1 * u 3 +
        oneTwoTwoUpgradeA c 2 * u 2 * u 3 :=
  by
  rw [oneTwoTwoUpgradeForm, ← matrixValue_eq_form]
  simp [matrixValue, oneTwoTwoUpgradeMatrix, Fin.sum_univ_succ, pow_two]
  ring

theorem oneTwoTwoUpgrade_represents_of_seed {c : OneTwoTwoUpgradeCode} {n : ℕ}
    (h : Represents oneTwoTwo n) : Represents (oneTwoTwoUpgradeForm c) n :=
  by
  obtain ⟨x, hx⟩ := h
  refine ⟨![x 0, x 1, x 2, 0], ?_⟩
  rw [oneTwoTwoUpgradeForm_apply]
  simpa [oneTwoTwo_apply] using hx

/-- The orthogonal-tail input or witness data for one two two upgrade orthogonal step. -/
def oneTwoTwoUpgradeOrthogonalStep (c : OneTwoTwoUpgradeCode) : ℤ :=
  if
      oneTwoTwoUpgradeA c 0 % 2 = 0 ∧
        oneTwoTwoUpgradeA c 1 % 4 = 0 ∧ oneTwoTwoUpgradeA c 2 % 4 = 0 then
    1
  else if oneTwoTwoUpgradeA c 1 % 2 = 0 ∧ oneTwoTwoUpgradeA c 2 % 2 = 0 then 2 else 4

/-- The one two two upgrade tail coefficient data used in the quadratic-form certificates. -/
def oneTwoTwoUpgradeTailCoefficient (c : OneTwoTwoUpgradeCode) : ℕ :=
  (oneTwoTwoUpgradeDelta c * oneTwoTwoUpgradeOrthogonalStep c ^ 2 / 16).toNat

/-- The orthogonal-tail input or witness data for one two two upgrade orthogonal change. -/
def oneTwoTwoUpgradeOrthogonalChange (c : OneTwoTwoUpgradeCode) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -(oneTwoTwoUpgradeA c 0 * oneTwoTwoUpgradeOrthogonalStep c) / 2],
    ![0, 1, 0, -(oneTwoTwoUpgradeA c 1 * oneTwoTwoUpgradeOrthogonalStep c) / 4],
    ![0, 0, 1, -(oneTwoTwoUpgradeA c 2 * oneTwoTwoUpgradeOrthogonalStep c) / 4],
    ![0, 0, 0, oneTwoTwoUpgradeOrthogonalStep c]]

/-- The one two two upgrade coset coordinate data used in the quadratic-form certificates. -/
def oneTwoTwoUpgradeCosetCoordinate (c : OneTwoTwoUpgradeCode) : ℤ :=
  oneTwoTwoUpgradeOrthogonalStep c / 2

/-- The one two two upgrade coset offsets data used in the quadratic-form certificates. -/
def oneTwoTwoUpgradeCosetOffsets (c : OneTwoTwoUpgradeCode) : Fin 3 → ℤ := fun i ↦
  oneTwoTwoUpgradeA c i * oneTwoTwoUpgradeCosetCoordinate c / 2

/-- The one two two upgrade coset constant data used in the quadratic-form certificates. -/
def oneTwoTwoUpgradeCosetConstant (c : OneTwoTwoUpgradeCode) : ℕ :=
  oneTwoTwoUpgradeTailCoefficient c / 4

/-- The integral coset conditions used by the sixteen exceptional representatives. -/
def OneTwoTwoUpgradeCosetCondition (c : OneTwoTwoUpgradeCode) : Prop :=
  (∀ i : Fin 3,
      oneTwoTwoUpgradeA c i * oneTwoTwoUpgradeCosetCoordinate c =
        2 * oneTwoTwoUpgradeCosetOffsets c i) ∧
    oneTwoTwoUpgradeCosetOffsets c 1 % 2 = 1 ∧
      oneTwoTwoUpgradeCosetOffsets c 2 % 2 = 1 ∧
        14 * oneTwoTwoUpgradeCosetCoordinate c ^ 2 -
                  2 * oneTwoTwoUpgradeCosetOffsets c 0 ^ 2 -
                oneTwoTwoUpgradeCosetOffsets c 1 ^ 2 -
              oneTwoTwoUpgradeCosetOffsets c 2 ^ 2 =
            2 * (oneTwoTwoUpgradeCosetConstant c : ℤ) ∧
          (oneTwoTwoUpgradeCosetConstant c % 8 = 2 ∨
              oneTwoTwoUpgradeCosetConstant c % 8 = 6) ∧
            oneTwoTwoUpgradeCosetConstant c ≤ 4 * oneTwoTwoUpgradeTailCoefficient c

instance (c : OneTwoTwoUpgradeCode) : Decidable (OneTwoTwoUpgradeCosetCondition c) :=
  inferInstanceAs
    (Decidable
      ((∀ i : Fin 3,
          oneTwoTwoUpgradeA c i * oneTwoTwoUpgradeCosetCoordinate c =
            2 * oneTwoTwoUpgradeCosetOffsets c i) ∧
        oneTwoTwoUpgradeCosetOffsets c 1 % 2 = 1 ∧
          oneTwoTwoUpgradeCosetOffsets c 2 % 2 = 1 ∧
            14 * oneTwoTwoUpgradeCosetCoordinate c ^ 2 -
                      2 * oneTwoTwoUpgradeCosetOffsets c 0 ^ 2 -
                    oneTwoTwoUpgradeCosetOffsets c 1 ^ 2 -
                  oneTwoTwoUpgradeCosetOffsets c 2 ^ 2 =
                2 * (oneTwoTwoUpgradeCosetConstant c : ℤ) ∧
              (oneTwoTwoUpgradeCosetConstant c % 8 = 2 ∨
                  oneTwoTwoUpgradeCosetConstant c % 8 = 6) ∧
                oneTwoTwoUpgradeCosetConstant c ≤ 4 * oneTwoTwoUpgradeTailCoefficient c))

/-- The opposite-parity pair produces integral coordinates in the shifted 122 coset. -/
theorem oneTwoTwoUpgrade_coset_eval {c : OneTwoTwoUpgradeCode}
    (hc : OneTwoTwoUpgradeCosetCondition c) (s u v : ℤ) (huv : u % 2 ≠ v % 2) :
    oneTwoTwoUpgradeForm c
        ![s - oneTwoTwoUpgradeCosetOffsets c 0,
          (u + v - oneTwoTwoUpgradeCosetOffsets c 1) / 2,
          (u - v - oneTwoTwoUpgradeCosetOffsets c 2) / 2,
          oneTwoTwoUpgradeCosetCoordinate c] =
      s ^ 2 + u ^ 2 + v ^ 2 + (oneTwoTwoUpgradeCosetConstant c : ℤ) :=
  by
  obtain ⟨ha, hb, hd, he, _, _⟩ := hc
  let α := oneTwoTwoUpgradeCosetOffsets c 0
  let β := oneTwoTwoUpgradeCosetOffsets c 1
  let γ := oneTwoTwoUpgradeCosetOffsets c 2
  let w := oneTwoTwoUpgradeCosetCoordinate c
  let y := (u + v - β) / 2
  let z := (u - v - γ) / 2
  have hy : 2 * y + β = u + v := by dsimp [y, β]; omega
  have hz : 2 * z + γ = u - v := by dsimp [z, γ]; omega
  have ha0 : oneTwoTwoUpgradeA c 0 * (s - α) * w = 2 * α * (s - α) := by
    calc
      _ = (oneTwoTwoUpgradeA c 0 * w) * (s - α) := by ring
      _ = _ := by rw [ha 0]
  have ha1 : oneTwoTwoUpgradeA c 1 * y * w = 2 * β * y := by
    calc
      _ = (oneTwoTwoUpgradeA c 1 * w) * y := by ring
      _ = _ := by rw [ha 1]
  have ha2 : oneTwoTwoUpgradeA c 2 * z * w = 2 * γ * z := by
    calc
      _ = (oneTwoTwoUpgradeA c 2 * w) * z := by ring
      _ = _ := by rw [ha 2]
  rw [oneTwoTwoUpgradeForm_apply]
  change
    (s - α) ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 + 7 * w ^ 2 +
            oneTwoTwoUpgradeA c 0 * (s - α) * w +
          oneTwoTwoUpgradeA c 1 * y * w +
        oneTwoTwoUpgradeA c 2 * z * w =
      _
  rw [ha0, ha1, ha2]
  have hy2 := congrArg (fun r : ℤ ↦ r ^ 2) hy
  have hz2 := congrArg (fun r : ℤ ↦ r ^ 2) hz
  change 14 * w ^ 2 - 2 * α ^ 2 - β ^ 2 - γ ^ 2 = _ at he
  nlinarith [hy2, hz2]

theorem oneTwoTwoUpgrade_coset_represents {c : OneTwoTwoUpgradeCode} {n : ℕ}
    (hc : OneTwoTwoUpgradeCosetCondition c) (hn : n % 8 = 7)
    (hbound : 4 * oneTwoTwoUpgradeTailCoefficient c < n) :
    Represents (oneTwoTwoUpgradeForm c) n :=
  by
  have he := hc.2.2.2.2.1
  have hle := hc.2.2.2.2.2
  let k := n - oneTwoTwoUpgradeCosetConstant c
  have hk8 : k % 8 = 1 ∨ k % 8 = 5 := by dsimp [k]; omega
  have hk4 : k % 4 = 1 := by omega
  have hrep : Represents threeSquares k :=
    threeSquares_of_admissible_odd_residue (hk8.elim Or.inl (fun h ↦ Or.inr (Or.inr h)))
  obtain ⟨s, u, v, huv, hpar⟩ := threeSquares_opposite_parity_of_mod_four hrep hk4
  refine
    ⟨![s - oneTwoTwoUpgradeCosetOffsets c 0,
        (u + v - oneTwoTwoUpgradeCosetOffsets c 1) / 2,
        (u - v - oneTwoTwoUpgradeCosetOffsets c 2) / 2,
        oneTwoTwoUpgradeCosetCoordinate c],
      ?_⟩
  rw [oneTwoTwoUpgrade_coset_eval hc s u v hpar, huv]
  dsimp [k]
  omega

/-- The condition checked during replay of the one two two upgrade tail certificate. -/
def oneTwoTwoUpgradeTailCheck (c : OneTwoTwoUpgradeCode) : Bool :=
  decide
    (0 < oneTwoTwoUpgradeTailCoefficient c ∧
      oneTwoTwoUpgradeTailCoefficient c ≤ 110 ∧
        ((¬8 ∣ oneTwoTwoUpgradeTailCoefficient c ∧
            matrixSubformCheck (oneTwoTwoUpgradeMatrix c)
                (oneTwoTwoPlusMatrix (oneTwoTwoUpgradeTailCoefficient c))
                (oneTwoTwoUpgradeOrthogonalChange c) =
              true) ∨
          OneTwoTwoUpgradeCosetCondition c))

theorem oneTwoTwoUpgrade_represents_squarefree_tail {c : OneTwoTwoUpgradeCode} {n : ℕ}
    (h : oneTwoTwoUpgradeTailCheck c = true) (hs : Squarefree n)
    (hbound : 4 * oneTwoTwoUpgradeTailCoefficient c < n) :
    Represents (oneTwoTwoUpgradeForm c) n :=
  by
  have hc :
    0 < oneTwoTwoUpgradeTailCoefficient c ∧
      oneTwoTwoUpgradeTailCoefficient c ≤ 110 ∧
        ((¬8 ∣ oneTwoTwoUpgradeTailCoefficient c ∧
            matrixSubformCheck (oneTwoTwoUpgradeMatrix c)
                (oneTwoTwoPlusMatrix (oneTwoTwoUpgradeTailCoefficient c))
                (oneTwoTwoUpgradeOrthogonalChange c) =
              true) ∨
          OneTwoTwoUpgradeCosetCondition c) :=
    of_decide_eq_true h
  rcases hc.2.2 with ho | hcoset
  · apply matrixSubformCheck_represents ho.2
    rw [oneTwoTwoPlusMatrix_form_eq]
    exact oneTwoTwoPlus_represents_squarefree_tail hc.1 ho.1 hs hbound
  · by_cases h7 : n % 8 = 7
    · exact oneTwoTwoUpgrade_coset_represents hcoset h7 hbound
    · exact
        oneTwoTwoUpgrade_represents_of_seed
          ((oneTwoTwo_represents_iff n).mpr
            (squarefree_threeSquares_of_mod_eight_ne_seven hs h7))

/-- The condition checked during replay of the one two two upgrade witness certificate. -/
def oneTwoTwoUpgradeWitnessCheck (c : OneTwoTwoUpgradeCode)
    (w : Fin (oneTwoTwoUpgradeTailCoefficient c / 2 + 1) → (Fin 4 → ℤ)) : Bool :=
  coordinateAllDecision fun k : Fin (oneTwoTwoUpgradeTailCoefficient c / 2 + 1) ↦
    decide (8 * k.val + 7 ≤ 4 * oneTwoTwoUpgradeTailCoefficient c →
        matrixValueForReplay (oneTwoTwoUpgradeMatrix c) (w k) = ((8 * k.val + 7 : ℕ) : ℤ))

theorem oneTwoTwoUpgradeWitnessCheck_sound {c : OneTwoTwoUpgradeCode}
    {w : Fin (oneTwoTwoUpgradeTailCoefficient c / 2 + 1) → (Fin 4 → ℤ)}
    (h : oneTwoTwoUpgradeWitnessCheck c w = true) :
    Checks (oneTwoTwoUpgradeForm c)
      (squarefreeTests (4 * oneTwoTwoUpgradeTailCoefficient c)) :=
  by
  have hw :
    ∀ k : Fin (oneTwoTwoUpgradeTailCoefficient c / 2 + 1),
      8 * k.val + 7 ≤ 4 * oneTwoTwoUpgradeTailCoefficient c →
        matrixValue (oneTwoTwoUpgradeMatrix c) (w k) = ((8 * k.val + 7 : ℕ) : ℤ) :=
    by
      have checked := of_coordinateAllDecision_eq_true h
      simpa only [matrixValueForReplay_eq_value] using checked
  intro n hn
  obtain ⟨hmem, hs⟩ := Finset.mem_filter.mp hn
  have hle := (Finset.mem_Icc.mp hmem).2
  by_cases h7 : n % 8 = 7
  · let k : Fin (oneTwoTwoUpgradeTailCoefficient c / 2 + 1) := ⟨n / 8, by omega⟩
    have hb : 8 * k.val + 7 ≤ 4 * oneTwoTwoUpgradeTailCoefficient c := by dsimp [k]; omega
    have heq : 8 * k.val + 7 = n := by dsimp [k]; omega
    refine ⟨w k, (matrixValue_eq_form (oneTwoTwoUpgradeMatrix c) (w k)).symm.trans ?_⟩
    rw [hw k hb, heq]
  · exact
      oneTwoTwoUpgrade_represents_of_seed
        ((oneTwoTwo_represents_iff n).mpr
          (squarefree_threeSquares_of_mod_eight_ne_seven hs h7))

/-- The data used to verify one two two upgrade certificate. -/
abbrev OneTwoTwoUpgradeCertificate :=
  CheckedTailWitnessVector OneTwoTwoUpgradeCode (Fin 4 → ℤ)
    OneTwoTwoUpgradeValid oneTwoTwoUpgradeTailCheck
    (fun code => oneTwoTwoUpgradeTailCoefficient code / 2 + 1) oneTwoTwoUpgradeWitnessCheck

theorem OneTwoTwoUpgradeCertificate.universal (C : OneTwoTwoUpgradeCertificate) :
    Universal (oneTwoTwoUpgradeForm C.code) :=
  by
  apply universal_iff_squarefree_representation.mpr
  intro n hn hs
  by_cases hle : n ≤ 4 * oneTwoTwoUpgradeTailCoefficient C.code
  · exact
      oneTwoTwoUpgradeWitnessCheck_sound C.checked n
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, hle⟩, hs⟩)
  · exact
      oneTwoTwoUpgrade_represents_squarefree_tail C.tail_checked hs
        (by omega)

-- BEGIN GENERATED CERTIFICATES
/-- Escalation code for representative 000. -/
def oneTwoTwoUpgradeRepresentative000Code : OneTwoTwoUpgradeCode :=
  (5, 7, 7)

/-- Finite witness vectors for representative 000. -/
def oneTwoTwoUpgradeRepresentative000Witnesses : Fin 4 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 2, 1], ![0, 2, 2, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative000_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative000Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative000_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative000Code
        oneTwoTwoUpgradeRepresentative000Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 000. -/
def oneTwoTwoUpgradeRepresentative000 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative000Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative000_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative000Witnesses
  checked := oneTwoTwoUpgradeRepresentative000_checked

/-- Escalation code for representative 001. -/
def oneTwoTwoUpgradeRepresentative001Code : OneTwoTwoUpgradeCode :=
  (5, 7, 8)

/-- Finite witness vectors for representative 001. -/
def oneTwoTwoUpgradeRepresentative001Witnesses : Fin 56 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 1, -2, 1], ![1, 0, -3, 1], ![0, 3, -2, 1], ![0, 4, 0, 1],
    ![1, 3, 3, 1], ![1, 1, -5, 1], ![0, 5, -2, 1], ![1, 2, 5, 1], ![0, 6, 0, 1],
    ![0, 1, 6, 1], ![1, 4, 5, 1], ![0, 3, 6, 1], ![0, 7, -2, 1], ![2, 6, 4, 1],
    ![0, 0, -8, 1], ![0, 2, -8, 1], ![0, 0, 8, 1], ![0, 2, 8, 1], ![0, 4, -8, 1],
    ![2, 8, -4, 1], ![0, 4, 8, 1], ![0, 7, 6, 1], ![1, 8, 5, 1], ![0, 1, -10, 1],
    ![0, 10, 0, 1], ![0, 3, -10, 1], ![1, 10, -3, 1], ![3, 10, -3, 1], ![1, 0, -11, 1],
    ![0, 5, -10, 1], ![0, 8, -8, 1], ![1, 1, 11, 1], ![0, 8, 8, 1], ![1, 3, 11, 1],
    ![2, 0, -12, 1], ![0, 7, -10, 1], ![3, -11, -5, 1], ![1, 5, 11, 1], ![2, 2, 12, 1],
    ![0, 10, -8, 1], ![1, 1, -13, 1], ![0, 10, 8, 1], ![0, -13, -2, 1], ![0, -9, -10, 1],
    ![1, 2, 13, 1], ![3, 2, 13, 1], ![1, 5, -13, 1], ![1, 4, 13, 1], ![0, 14, 0, 1],
    ![2, 3, -14, 1], ![0, 1, 14, 1], ![0, -13, 6, 1], ![0, 3, 14, 1], ![0, -11, -10, 1],
    ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative001_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative001Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative001_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative001Code
        oneTwoTwoUpgradeRepresentative001Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 001. -/
def oneTwoTwoUpgradeRepresentative001 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative001Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative001_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative001Witnesses
  checked := oneTwoTwoUpgradeRepresentative001_checked

/-- Escalation code for representative 002. -/
def oneTwoTwoUpgradeRepresentative002Code : OneTwoTwoUpgradeCode :=
  (5, 7, 9)

/-- Finite witness vectors for representative 002. -/
def oneTwoTwoUpgradeRepresentative002Witnesses : Fin 14 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 2, 0, 1], ![2, 0, 2, 1], ![0, 0, -4, 1], ![0, 2, -4, 1],
    ![0, 0, 4, 1], ![0, 2, 4, 1], ![0, 4, -4, 1], ![2, 0, -6, 1], ![0, 4, 4, 1],
    ![2, 6, -2, 1], ![2, 0, 6, 1], ![0, 6, -4, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative002_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative002Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative002_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative002Code
        oneTwoTwoUpgradeRepresentative002Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 002. -/
def oneTwoTwoUpgradeRepresentative002 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative002Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative002_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative002Witnesses
  checked := oneTwoTwoUpgradeRepresentative002_checked

/-- Escalation code for representative 003. -/
def oneTwoTwoUpgradeRepresentative003Code : OneTwoTwoUpgradeCode :=
  (5, 7, 10)

/-- Finite witness vectors for representative 003. -/
def oneTwoTwoUpgradeRepresentative003Witnesses : Fin 48 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 2, 0, 1], ![0, 1, 2, 1], ![1, 3, 1, 1], ![0, 3, 2, 1],
    ![3, 4, -1, 1], ![2, 0, 4, 1], ![0, 1, -6, 1], ![0, 5, 2, 1], ![0, 3, -6, 1],
    ![1, 1, -7, 1], ![3, 1, -7, 1], ![1, 3, -7, 1], ![0, 0, -8, 1], ![0, 2, -8, 1],
    ![1, 0, 7, 1], ![0, 8, 0, 1], ![0, 4, -8, 1], ![1, 2, -9, 1], ![0, 0, 8, 1],
    ![0, 2, 8, 1], ![1, 4, -9, 1], ![0, 6, -8, 1], ![0, 4, 8, 1], ![1, 1, 9, 1],
    ![0, 10, 0, 1], ![1, 3, 9, 1], ![0, -9, -6, 1], ![0, 6, 8, 1], ![0, 1, 10, 1],
    ![1, 5, 9, 1], ![0, 3, 10, 1], ![0, -11, 2, 1], ![1, 8, -9, 1], ![2, 7, -10, 1],
    ![0, 5, 10, 1], ![0, 12, 0, 1], ![0, -11, -6, 1], ![0, 10, -8, 1], ![2, 12, -4, 1],
    ![1, 10, 7, 1], ![0, 7, 10, 1], ![1, 10, -9, 1], ![1, -13, 1, 1], ![0, 1, -14, 1],
    ![2, 4, 12, 1], ![0, 3, -14, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative003_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative003Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative003_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative003Code
        oneTwoTwoUpgradeRepresentative003Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 003. -/
def oneTwoTwoUpgradeRepresentative003 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative003Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative003_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative003Witnesses
  checked := oneTwoTwoUpgradeRepresentative003_checked

/-- Escalation code for representative 004. -/
def oneTwoTwoUpgradeRepresentative004Code : OneTwoTwoUpgradeCode :=
  (5, 7, 11)

/-- Finite witness vectors for representative 004. -/
def oneTwoTwoUpgradeRepresentative004Witnesses : Fin 3 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 1, 1, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative004_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative004Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative004_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative004Code
        oneTwoTwoUpgradeRepresentative004Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 004. -/
def oneTwoTwoUpgradeRepresentative004 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative004Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative004_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative004Witnesses
  checked := oneTwoTwoUpgradeRepresentative004_checked

/-- Escalation code for representative 005. -/
def oneTwoTwoUpgradeRepresentative005Code : OneTwoTwoUpgradeCode :=
  (5, 7, 12)

/-- Finite witness vectors for representative 005. -/
def oneTwoTwoUpgradeRepresentative005Witnesses : Fin 32 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 2, 0, 1], ![0, 3, -2, 1], ![2, 1, 2, 1], ![0, 4, 0, 1],
    ![1, 4, 1, 1], ![0, 5, -2, 1], ![2, 0, 4, 1], ![1, 0, -7, 1], ![0, 6, 0, 1],
    ![1, 6, 1, 1], ![0, 0, -8, 1], ![0, 2, -8, 1], ![0, 1, 6, 1], ![4, 2, -8, 1],
    ![0, 3, 6, 1], ![0, 8, 0, 1], ![1, 1, 7, 1], ![2, 7, -6, 1], ![0, 1, -10, 1],
    ![0, 6, -8, 1], ![0, 0, 8, 1], ![0, 2, 8, 1], ![1, 5, 7, 1], ![1, 8, -7, 1],
    ![0, 4, 8, 1], ![1, 0, 9, 1], ![0, 8, -8, 1], ![3, 2, 9, 1], ![1, 7, 7, 1],
    ![0, 6, 8, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative005_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative005Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative005_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative005Code
        oneTwoTwoUpgradeRepresentative005Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 005. -/
def oneTwoTwoUpgradeRepresentative005 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative005Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative005_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative005Witnesses
  checked := oneTwoTwoUpgradeRepresentative005_checked

/-- Escalation code for representative 006. -/
def oneTwoTwoUpgradeRepresentative006Code : OneTwoTwoUpgradeCode :=
  (5, 7, 13)

/-- Finite witness vectors for representative 006. -/
def oneTwoTwoUpgradeRepresentative006Witnesses : Fin 6 → (Fin 4 → ℤ) :=
  ![![0, 0, -3, 1], ![0, 0, 1, 1], ![0, 2, 1, 1], ![2, 0, -5, 1], ![0, 4, -3, 1],
    ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative006_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative006Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative006_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative006Code
        oneTwoTwoUpgradeRepresentative006Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 006. -/
def oneTwoTwoUpgradeRepresentative006 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative006Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative006_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative006Witnesses
  checked := oneTwoTwoUpgradeRepresentative006_checked

/-- Escalation code for representative 007. -/
def oneTwoTwoUpgradeRepresentative007Code : OneTwoTwoUpgradeCode :=
  (5, 7, 14)

/-- Finite witness vectors for representative 007. -/
def oneTwoTwoUpgradeRepresentative007Witnesses : Fin 8 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 2, 0, 1], ![1, 0, -5, 1], ![0, 1, 2, 1], ![0, 1, -6, 1],
    ![0, 3, 2, 1], ![0, 3, -6, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative007_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative007Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative007_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative007Code
        oneTwoTwoUpgradeRepresentative007Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 007. -/
def oneTwoTwoUpgradeRepresentative007 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative007Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative007_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative007Witnesses
  checked := oneTwoTwoUpgradeRepresentative007_checked

/-- Escalation code for representative 008. -/
def oneTwoTwoUpgradeRepresentative008Code : OneTwoTwoUpgradeCode :=
  (5, 8, 8)

/-- Finite witness vectors for representative 008. -/
def oneTwoTwoUpgradeRepresentative008Witnesses : Fin 55 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, -1, -2, 1], ![0, -1, -3, 1], ![0, 1, 3, 1], ![1, 1, -4, 1],
    ![1, 1, 4, 1], ![0, 1, -5, 1], ![0, -1, 5, 1], ![0, -4, 4, 1], ![0, -2, -6, 1],
    ![1, -1, 6, 1], ![0, 2, 6, 1], ![2, -1, -7, 1], ![2, -5, 5, 1], ![0, 3, -7, 1],
    ![0, 0, -8, 1], ![1, 4, -7, 1], ![0, 0, 8, 1], ![0, -6, 6, 1], ![1, -3, 8, 1],
    ![0, 5, 7, 1], ![0, -3, -9, 1], ![1, 5, -8, 1], ![1, 6, 7, 1], ![0, 3, 9, 1],
    ![0, 2, -10, 1], ![0, 5, -9, 1], ![0, -2, 10, 1], ![2, 2, 10, 1], ![0, -1, -11, 1],
    ![0, -8, -8, 1], ![2, -7, -9, 1], ![0, 1, 11, 1], ![1, 2, 11, 1], ![0, 8, 8, 1],
    ![1, 1, -12, 1], ![0, 6, 10, 1], ![1, 7, -10, 1], ![0, -4, -12, 1], ![0, 4, -12, 1],
    ![1, -6, 11, 1], ![0, 1, -13, 1], ![0, 4, 12, 1], ![0, -7, 11, 1], ![0, -1, 13, 1],
    ![3, 0, 13, 1], ![1, -7, -12, 1], ![2, 3, 13, 1], ![0, -2, -14, 1], ![1, -6, -13, 1],
    ![0, -10, 10, 1], ![1, -1, 14, 1], ![0, 2, 14, 1], ![0, 9, 11, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative008_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative008Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative008_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative008Code
        oneTwoTwoUpgradeRepresentative008Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 008. -/
def oneTwoTwoUpgradeRepresentative008 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative008Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative008_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative008Witnesses
  checked := oneTwoTwoUpgradeRepresentative008_checked

/-- Escalation code for representative 009. -/
def oneTwoTwoUpgradeRepresentative009Code : OneTwoTwoUpgradeCode :=
  (5, 8, 9)

/-- Finite witness vectors for representative 009. -/
def oneTwoTwoUpgradeRepresentative009Witnesses : Fin 52 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, 1, -2, 1], ![1, 1, 2, 1], ![0, 0, -4, 1], ![0, -4, -2, 1],
    ![0, 0, 4, 1], ![0, 4, 2, 1], ![1, -3, 4, 1], ![1, 1, -6, 1], ![2, -4, 4, 1],
    ![1, 5, -4, 1], ![0, -4, -6, 1], ![0, 4, -6, 1], ![1, -7, 2, 1], ![0, 0, -8, 1],
    ![0, 4, 6, 1], ![1, -3, -8, 1], ![0, 8, 0, 1], ![0, 0, 8, 1], ![1, -7, -6, 1],
    ![0, -8, 4, 1], ![1, 5, -8, 1], ![0, 8, 4, 1], ![1, 1, -10, 1], ![3, 1, -10, 1],
    ![1, 5, 8, 1], ![0, -4, -10, 1], ![0, 4, -10, 1], ![1, 1, 10, 1], ![0, -8, -8, 1],
    ![3, 9, -6, 1], ![0, -4, 10, 1], ![0, 4, 10, 1], ![0, 0, -12, 1], ![1, -7, -10, 1],
    ![0, 8, 8, 1], ![0, -12, 2, 1], ![2, -4, -12, 1], ![0, 12, -2, 1], ![0, 0, 12, 1],
    ![1, 5, -12, 1], ![1, -3, 12, 1], ![0, -12, -6, 1], ![1, -11, -8, 1], ![1, 9, -10, 1],
    ![0, -12, 6, 1], ![1, 1, -14, 1], ![1, -11, 8, 1], ![0, -8, -12, 1], ![0, -4, -14, 1],
    ![0, 4, -14, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative009_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative009Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative009_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative009Code
        oneTwoTwoUpgradeRepresentative009Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 009. -/
def oneTwoTwoUpgradeRepresentative009 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative009Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative009_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative009Witnesses
  checked := oneTwoTwoUpgradeRepresentative009_checked

/-- Escalation code for representative 010. -/
def oneTwoTwoUpgradeRepresentative010Code : OneTwoTwoUpgradeCode :=
  (5, 8, 10)

/-- Finite witness vectors for representative 010. -/
def oneTwoTwoUpgradeRepresentative010Witnesses : Fin 47 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 1, 1, 1], ![1, -1, 2, 1], ![0, 2, 2, 1], ![2, -1, 3, 1],
    ![2, -1, -5, 1], ![0, 3, 3, 1], ![0, 3, -5, 1], ![0, 2, -6, 1], ![0, -4, 4, 1],
    ![0, 1, -7, 1], ![1, 2, -7, 1], ![0, -2, 6, 1], ![0, 0, -8, 1], ![1, 3, 6, 1],
    ![0, -1, 7, 1], ![3, 0, 7, 1], ![0, -1, -9, 1], ![1, -6, -7, 1], ![0, 0, 8, 1],
    ![1, 5, -8, 1], ![0, 6, 6, 1], ![0, -2, -10, 1], ![2, 2, -10, 1], ![0, 1, 9, 1],
    ![1, 2, 9, 1], ![1, 5, 8, 1], ![1, -2, -11, 1], ![0, -3, -11, 1], ![1, -1, 10, 1],
    ![0, 2, 10, 1], ![0, 6, -10, 1], ![1, 1, -12, 1], ![0, 5, -11, 1], ![0, -8, 8, 1],
    ![0, -4, -12, 1], ![0, 4, -12, 1], ![0, 3, 11, 1], ![1, -4, 11, 1], ![1, 4, 11, 1],
    ![0, 3, -13, 1], ![1, 1, 12, 1], ![1, 4, -13, 1], ![0, -5, -13, 1], ![0, -4, 12, 1],
    ![0, 2, -14, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative010_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative010Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative010_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative010Code
        oneTwoTwoUpgradeRepresentative010Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 010. -/
def oneTwoTwoUpgradeRepresentative010 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative010Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative010_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative010Witnesses
  checked := oneTwoTwoUpgradeRepresentative010_checked

/-- Escalation code for representative 011. -/
def oneTwoTwoUpgradeRepresentative011Code : OneTwoTwoUpgradeCode :=
  (5, 8, 11)

/-- Finite witness vectors for representative 011. -/
def oneTwoTwoUpgradeRepresentative011Witnesses : Fin 40 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 2, -1, 1], ![0, 0, 2, 1], ![3, -3, 0, 1], ![1, -1, 3, 1],
    ![0, 2, 3, 1], ![0, 0, 4, 1], ![1, 5, 0, 1], ![0, -6, -1, 1], ![0, -6, 1, 1],
    ![0, 2, 5, 1], ![2, 4, 4, 1], ![0, 0, 6, 1], ![1, 5, 4, 1], ![1, -3, 6, 1],
    ![0, -8, 0, 1], ![1, -1, 7, 1], ![0, 2, 7, 1], ![3, 7, 3, 1], ![0, 8, 2, 1],
    ![0, 0, -10, 1], ![0, -8, 4, 1], ![1, -3, -10, 1], ![0, 8, 4, 1], ![0, -6, 7, 1],
    ![1, -1, 9, 1], ![0, 2, 9, 1], ![0, -8, 6, 1], ![1, -9, 5, 1], ![0, 8, 6, 1],
    ![0, 0, -12, 1], ![1, -11, 2, 1], ![1, -3, -12, 1], ![0, -6, 9, 1], ![2, -4, -12, 1],
    ![0, -8, -10, 1], ![1, -1, 11, 1], ![0, 2, 11, 1], ![1, 7, 9, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative011_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative011Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative011_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative011Code
        oneTwoTwoUpgradeRepresentative011Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 011. -/
def oneTwoTwoUpgradeRepresentative011 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative011Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative011_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative011Witnesses
  checked := oneTwoTwoUpgradeRepresentative011_checked

/-- Escalation code for representative 012. -/
def oneTwoTwoUpgradeRepresentative012Code : OneTwoTwoUpgradeCode :=
  (5, 8, 12)

/-- Finite witness vectors for representative 012. -/
def oneTwoTwoUpgradeRepresentative012Witnesses : Fin 31 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, -1, 1, 1], ![1, 1, -4, 1], ![0, -2, 2, 1], ![1, -2, -5, 1],
    ![0, -3, -5, 1], ![0, -2, -6, 1], ![1, 1, 4, 1], ![0, -1, -7, 1], ![3, 0, -7, 1],
    ![0, -4, 4, 1], ![0, 0, -8, 1], ![0, 3, 5, 1], ![1, -1, 6, 1], ![0, 2, 6, 1],
    ![0, 1, -9, 1], ![1, 2, -9, 1], ![0, 1, 7, 1], ![1, 2, 7, 1], ![1, -1, -10, 1],
    ![0, 2, -10, 1], ![0, 0, 8, 1], ![2, 5, -9, 1], ![1, -3, 8, 1], ![2, -1, -11, 1],
    ![1, -6, 7, 1], ![0, -1, 9, 1], ![0, -6, -10, 1], ![0, -7, 7, 1], ![0, -5, -11, 1],
    ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative012_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative012Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative012_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative012Code
        oneTwoTwoUpgradeRepresentative012Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 012. -/
def oneTwoTwoUpgradeRepresentative012 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative012Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative012_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative012Witnesses
  checked := oneTwoTwoUpgradeRepresentative012_checked

/-- Escalation code for representative 013. -/
def oneTwoTwoUpgradeRepresentative013Code : OneTwoTwoUpgradeCode :=
  (5, 8, 13)

/-- Finite witness vectors for representative 013. -/
def oneTwoTwoUpgradeRepresentative013Witnesses : Fin 20 → (Fin 4 → ℤ) :=
  ![![0, 0, -3, 1], ![0, 0, 1, 1], ![1, -3, -3, 1], ![0, -4, -1, 1], ![0, 4, -1, 1],
    ![1, 1, 3, 1], ![0, -4, -5, 1], ![0, 0, -7, 1], ![0, -4, 3, 1], ![0, 4, 3, 1],
    ![0, 0, 5, 1], ![1, -7, -1, 1], ![1, -3, 5, 1], ![3, -3, 5, 1], ![1, 1, -9, 1],
    ![0, -8, -3, 1], ![0, -8, 1, 1], ![0, -4, -9, 1], ![0, 4, -9, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative013_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative013Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative013_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative013Code
        oneTwoTwoUpgradeRepresentative013Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 013. -/
def oneTwoTwoUpgradeRepresentative013 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative013Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative013_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative013Witnesses
  checked := oneTwoTwoUpgradeRepresentative013_checked

/-- Escalation code for representative 014. -/
def oneTwoTwoUpgradeRepresentative014Code : OneTwoTwoUpgradeCode :=
  (5, 8, 14)

/-- Finite witness vectors for representative 014. -/
def oneTwoTwoUpgradeRepresentative014Witnesses : Fin 7 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, 1, -4, 1], ![0, -1, -5, 1], ![0, -3, 1, 1], ![0, 2, 2, 1],
    ![0, -1, 3, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative014_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative014Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative014_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative014Code
        oneTwoTwoUpgradeRepresentative014Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 014. -/
def oneTwoTwoUpgradeRepresentative014 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative014Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative014_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative014Witnesses
  checked := oneTwoTwoUpgradeRepresentative014_checked

/-- Escalation code for representative 015. -/
def oneTwoTwoUpgradeRepresentative015Code : OneTwoTwoUpgradeCode :=
  (5, 9, 9)

/-- Finite witness vectors for representative 015. -/
def oneTwoTwoUpgradeRepresentative015Witnesses : Fin 13 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, -2, -2, 1], ![0, -2, 2, 1], ![0, 0, -4, 1], ![2, -2, -4, 1],
    ![0, 0, 4, 1], ![0, -4, -4, 1], ![2, 2, 4, 1], ![0, -2, -6, 1], ![0, 2, -6, 1],
    ![0, 4, 4, 1], ![0, -2, 6, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative015_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative015Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative015_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative015Code
        oneTwoTwoUpgradeRepresentative015Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 015. -/
def oneTwoTwoUpgradeRepresentative015 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative015Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative015_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative015Witnesses
  checked := oneTwoTwoUpgradeRepresentative015_checked

/-- Escalation code for representative 016. -/
def oneTwoTwoUpgradeRepresentative016Code : OneTwoTwoUpgradeCode :=
  (5, 9, 10)

/-- Finite witness vectors for representative 016. -/
def oneTwoTwoUpgradeRepresentative016Witnesses : Fin 44 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![2, -2, 0, 1], ![2, 2, 0, 1], ![0, -2, -4, 1], ![0, 2, -4, 1],
    ![0, 4, 0, 1], ![0, -2, 4, 1], ![0, 2, 4, 1], ![2, 4, -4, 1], ![2, -4, 4, 1],
    ![0, -6, -4, 1], ![1, -6, 3, 1], ![1, -6, -5, 1], ![0, 0, -8, 1], ![0, -8, 0, 1],
    ![1, 0, 7, 1], ![0, -4, -8, 1], ![1, 0, -9, 1], ![0, 4, -8, 1], ![0, 0, 8, 1],
    ![1, -4, -9, 1], ![2, 2, 8, 1], ![0, -4, 8, 1], ![2, -10, 0, 1], ![0, 4, 8, 1],
    ![0, -10, -4, 1], ![1, -10, 3, 1], ![0, -8, -8, 1], ![0, -10, 4, 1], ![1, -8, 7, 1],
    ![0, 10, -4, 1], ![0, 8, -8, 1], ![0, -2, -12, 1], ![0, 2, -12, 1], ![3, 8, 7, 1],
    ![1, -2, 11, 1], ![1, 2, 11, 1], ![0, 8, 8, 1], ![1, -2, -13, 1], ![0, -6, -12, 1],
    ![3, 2, -13, 1], ![0, -2, 12, 1], ![0, 2, 12, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative016_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative016Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative016_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative016Code
        oneTwoTwoUpgradeRepresentative016Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 016. -/
def oneTwoTwoUpgradeRepresentative016 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative016Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative016_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative016Witnesses
  checked := oneTwoTwoUpgradeRepresentative016_checked

/-- Escalation code for representative 017. -/
def oneTwoTwoUpgradeRepresentative017Code : OneTwoTwoUpgradeCode :=
  (5, 9, 11)

/-- Finite witness vectors for representative 017. -/
def oneTwoTwoUpgradeRepresentative017Witnesses : Fin 10 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![2, -2, 0, 1], ![0, 0, 2, 1], ![0, -4, 0, 1], ![2, 2, 2, 1],
    ![0, -4, 2, 1], ![0, 0, 4, 1], ![0, 4, 2, 1], ![2, 2, 4, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative017_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative017Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative017_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative017Code
        oneTwoTwoUpgradeRepresentative017Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 017. -/
def oneTwoTwoUpgradeRepresentative017 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative017Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative017_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative017Witnesses
  checked := oneTwoTwoUpgradeRepresentative017_checked

/-- Escalation code for representative 018. -/
def oneTwoTwoUpgradeRepresentative018Code : OneTwoTwoUpgradeCode :=
  (5, 9, 12)

/-- Finite witness vectors for representative 018. -/
def oneTwoTwoUpgradeRepresentative018Witnesses : Fin 28 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, 0, 1, 1], ![0, -2, -4, 1], ![0, 2, -4, 1], ![1, -4, 1, 1],
    ![0, 4, 0, 1], ![1, 4, 1, 1], ![0, -2, 4, 1], ![0, 2, 4, 1], ![0, -6, -4, 1],
    ![1, -2, 5, 1], ![0, 0, -8, 1], ![0, 6, -4, 1], ![1, 4, -7, 1], ![0, -4, -8, 1],
    ![1, -8, 1, 1], ![0, 4, -8, 1], ![0, 6, 4, 1], ![0, 8, 0, 1], ![1, 8, 1, 1],
    ![1, 6, 5, 1], ![0, 0, 8, 1], ![1, -8, -7, 1], ![1, -10, -3, 1], ![0, -4, 8, 1],
    ![0, -8, -8, 1], ![0, 4, 8, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative018_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative018Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative018_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative018Code
        oneTwoTwoUpgradeRepresentative018Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 018. -/
def oneTwoTwoUpgradeRepresentative018 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative018Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative018_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative018Witnesses
  checked := oneTwoTwoUpgradeRepresentative018_checked

/-- Escalation code for representative 019. -/
def oneTwoTwoUpgradeRepresentative019Code : OneTwoTwoUpgradeCode :=
  (5, 9, 13)

/-- Finite witness vectors for representative 019. -/
def oneTwoTwoUpgradeRepresentative019Witnesses : Fin 5 → (Fin 4 → ℤ) :=
  ![![0, 0, -3, 1], ![0, 0, 1, 1], ![2, -2, 1, 1], ![0, -2, -5, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative019_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative019Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative019_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative019Code
        oneTwoTwoUpgradeRepresentative019Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 019. -/
def oneTwoTwoUpgradeRepresentative019 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative019Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative019_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative019Witnesses
  checked := oneTwoTwoUpgradeRepresentative019_checked

/-- Escalation code for representative 020. -/
def oneTwoTwoUpgradeRepresentative020Code : OneTwoTwoUpgradeCode :=
  (5, 9, 14)

/-- Finite witness vectors for representative 020. -/
def oneTwoTwoUpgradeRepresentative020Witnesses : Fin 4 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, -2, -4, 1], ![0, 2, -4, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative020_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative020Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative020_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative020Code
        oneTwoTwoUpgradeRepresentative020Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 020. -/
def oneTwoTwoUpgradeRepresentative020 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative020Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative020_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative020Witnesses
  checked := oneTwoTwoUpgradeRepresentative020_checked

/-- Escalation code for representative 021. -/
def oneTwoTwoUpgradeRepresentative021Code : OneTwoTwoUpgradeCode :=
  (5, 10, 10)

/-- Finite witness vectors for representative 021. -/
def oneTwoTwoUpgradeRepresentative021Witnesses : Fin 39 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, -1, -3, 1], ![0, -2, 2, 1], ![1, -3, 2, 1], ![0, 1, 3, 1],
    ![0, 1, -5, 1], ![1, -4, 3, 1], ![0, -2, -6, 1], ![0, -1, 5, 1], ![1, 3, 4, 1],
    ![1, -2, -7, 1], ![0, 4, 4, 1], ![1, 1, 6, 1], ![0, 0, -8, 1], ![0, -5, -7, 1],
    ![1, 0, 7, 1], ![0, -3, 7, 1], ![1, 0, -9, 1], ![0, -3, -9, 1], ![0, 0, 8, 1],
    ![3, -1, 8, 1], ![1, -7, 6, 1], ![1, 1, -10, 1], ![0, 2, -10, 1], ![1, -2, 9, 1],
    ![0, 5, -9, 1], ![0, -1, -11, 1], ![0, 3, 9, 1], ![0, -5, 9, 1], ![0, -2, 10, 1],
    ![1, -3, 10, 1], ![1, -7, -10, 1], ![0, -8, 8, 1], ![1, -6, -11, 1], ![0, -4, -12, 1],
    ![0, 1, 11, 1], ![1, -5, -12, 1], ![0, 4, -12, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative021_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative021Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative021_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative021Code
        oneTwoTwoUpgradeRepresentative021Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 021. -/
def oneTwoTwoUpgradeRepresentative021 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative021Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative021_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative021Witnesses
  checked := oneTwoTwoUpgradeRepresentative021_checked

/-- Escalation code for representative 022. -/
def oneTwoTwoUpgradeRepresentative022Code : OneTwoTwoUpgradeCode :=
  (5, 10, 11)

/-- Finite witness vectors for representative 022. -/
def oneTwoTwoUpgradeRepresentative022Witnesses : Fin 32 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, -2, 1, 1], ![0, 0, 2, 1], ![2, 2, 1, 1], ![0, -2, 3, 1],
    ![1, -3, 3, 1], ![0, 0, 4, 1], ![2, -6, -1, 1], ![1, 5, -1, 1], ![0, -2, 5, 1],
    ![1, -3, 5, 1], ![0, 6, -1, 1], ![0, 0, 6, 1], ![0, -8, 0, 1], ![4, 0, 6, 1],
    ![0, 6, 3, 1], ![0, -2, 7, 1], ![1, -3, 7, 1], ![2, 2, 7, 1], ![0, -8, 4, 1],
    ![0, 0, -10, 1], ![0, 8, 2, 1], ![0, -10, 1, 1], ![1, -9, 4, 1], ![1, 5, 7, 1],
    ![0, -2, 9, 1], ![1, -3, 9, 1], ![0, 6, 7, 1], ![3, 7, 6, 1], ![1, -9, 6, 1],
    ![0, 0, -12, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative022_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative022Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative022_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative022Code
        oneTwoTwoUpgradeRepresentative022Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 022. -/
def oneTwoTwoUpgradeRepresentative022 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative022Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative022_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative022Witnesses
  checked := oneTwoTwoUpgradeRepresentative022_checked

/-- Escalation code for representative 023. -/
def oneTwoTwoUpgradeRepresentative023Code : OneTwoTwoUpgradeCode :=
  (5, 10, 12)

/-- Finite witness vectors for representative 023. -/
def oneTwoTwoUpgradeRepresentative023Witnesses : Fin 23 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 1, -3, 1], ![0, -3, 1, 1], ![0, -1, -5, 1], ![0, -1, 3, 1],
    ![1, 2, -5, 1], ![1, 1, -6, 1], ![0, 2, -6, 1], ![1, 0, -7, 1], ![0, -3, -7, 1],
    ![0, 1, 5, 1], ![0, 0, -8, 1], ![0, 4, 4, 1], ![0, -2, 6, 1], ![1, -3, 6, 1],
    ![1, -2, -9, 1], ![0, 5, -7, 1], ![1, -2, 7, 1], ![0, 3, -9, 1], ![0, -2, -10, 1],
    ![0, 3, 7, 1], ![0, 0, 8, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative023_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative023Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative023_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative023Code
        oneTwoTwoUpgradeRepresentative023Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 023. -/
def oneTwoTwoUpgradeRepresentative023 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative023Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative023_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative023Witnesses
  checked := oneTwoTwoUpgradeRepresentative023_checked

/-- Escalation code for representative 024. -/
def oneTwoTwoUpgradeRepresentative024Code : OneTwoTwoUpgradeCode :=
  (5, 10, 13)

/-- Finite witness vectors for representative 024. -/
def oneTwoTwoUpgradeRepresentative024Witnesses : Fin 12 → (Fin 4 → ℤ) :=
  ![![0, 0, -3, 1], ![0, 0, 1, 1], ![0, -4, -1, 1], ![1, 3, -1, 1], ![1, -5, -1, 1],
    ![0, -4, -5, 1], ![1, 3, -5, 1], ![0, 0, -7, 1], ![0, 4, -5, 1], ![1, -5, 3, 1],
    ![0, 0, 5, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative024_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative024Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative024_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative024Code
        oneTwoTwoUpgradeRepresentative024Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 024. -/
def oneTwoTwoUpgradeRepresentative024 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative024Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative024_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative024Witnesses
  checked := oneTwoTwoUpgradeRepresentative024_checked

/-- Escalation code for representative 025. -/
def oneTwoTwoUpgradeRepresentative025Code : OneTwoTwoUpgradeCode :=
  (5, 11, 11)

/-- Finite witness vectors for representative 025. -/
def oneTwoTwoUpgradeRepresentative025Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative025_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative025Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative025_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative025Code
        oneTwoTwoUpgradeRepresentative025Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 025. -/
def oneTwoTwoUpgradeRepresentative025 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative025Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative025_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative025Witnesses
  checked := oneTwoTwoUpgradeRepresentative025_checked

/-- Escalation code for representative 026. -/
def oneTwoTwoUpgradeRepresentative026Code : OneTwoTwoUpgradeCode :=
  (5, 11, 12)

/-- Finite witness vectors for representative 026. -/
def oneTwoTwoUpgradeRepresentative026Witnesses : Fin 16 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![1, 0, 1, 1], ![0, -1, 2, 1], ![0, 1, 2, 1], ![1, -1, 3, 1],
    ![0, -1, -6, 1], ![0, 1, -6, 1], ![1, 3, -5, 1], ![1, 0, -7, 1], ![0, 3, -6, 1],
    ![1, 2, -7, 1], ![0, 0, -8, 1], ![0, 6, 0, 1], ![0, 2, -8, 1], ![0, 5, -6, 1],
    ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative026_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative026Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative026_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative026Code
        oneTwoTwoUpgradeRepresentative026Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 026. -/
def oneTwoTwoUpgradeRepresentative026 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative026Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative026_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative026Witnesses
  checked := oneTwoTwoUpgradeRepresentative026_checked

/-- Escalation code for representative 027. -/
def oneTwoTwoUpgradeRepresentative027Code : OneTwoTwoUpgradeCode :=
  (5, 11, 13)

/-- Finite witness vectors for representative 027. -/
def oneTwoTwoUpgradeRepresentative027Witnesses : Fin 2 → (Fin 4 → ℤ) :=
  ![![0, 0, -3, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative027_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative027Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative027_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative027Code
        oneTwoTwoUpgradeRepresentative027Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 027. -/
def oneTwoTwoUpgradeRepresentative027 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative027Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative027_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative027Witnesses
  checked := oneTwoTwoUpgradeRepresentative027_checked

/-- Escalation code for representative 028. -/
def oneTwoTwoUpgradeRepresentative028Code : OneTwoTwoUpgradeCode :=
  (5, 12, 12)

/-- Finite witness vectors for representative 028. -/
def oneTwoTwoUpgradeRepresentative028Witnesses : Fin 7 → (Fin 4 → ℤ) :=
  ![![0, -1, -3, 1], ![1, 0, 1, 1], ![0, -2, 2, 1], ![0, -4, -4, 1], ![0, 1, -5, 1],
    ![0, -2, -6, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative028_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative028Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative028_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative028Code
        oneTwoTwoUpgradeRepresentative028Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 028. -/
def oneTwoTwoUpgradeRepresentative028 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative028Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative028_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative028Witnesses
  checked := oneTwoTwoUpgradeRepresentative028_checked

/-- Escalation code for representative 029. -/
def oneTwoTwoUpgradeRepresentative029Code : OneTwoTwoUpgradeCode :=
  (6, 7, 7)

/-- Finite witness vectors for representative 029. -/
def oneTwoTwoUpgradeRepresentative029Witnesses : Fin 14 → (Fin 4 → ℤ) :=
  ![![0, 0, 0, 1], ![0, 0, 2, 1], ![0, 2, 2, 1], ![2, 0, 3, 1], ![0, 0, 4, 1],
    ![0, 2, 4, 1], ![3, 3, 3, 1], ![2, 0, 5, 1], ![0, 4, 4, 1], ![0, 0, 6, 1],
    ![0, 2, 6, 1], ![2, 4, 5, 1], ![2, 3, 6, 1], ![0, 0, 0, 0]]

theorem oneTwoTwoUpgradeRepresentative029_tail_checked :
    oneTwoTwoUpgradeTailCheck oneTwoTwoUpgradeRepresentative029Code = true := by
  decide +kernel

theorem oneTwoTwoUpgradeRepresentative029_checked :
    oneTwoTwoUpgradeWitnessCheck oneTwoTwoUpgradeRepresentative029Code
        oneTwoTwoUpgradeRepresentative029Witnesses =
      true :=
  by decide +kernel

/-- The checked finite certificate for representative 029. -/
def oneTwoTwoUpgradeRepresentative029 : OneTwoTwoUpgradeCertificate
    where
  code := oneTwoTwoUpgradeRepresentative029Code
  valid := by decide +kernel
  tail_checked := oneTwoTwoUpgradeRepresentative029_tail_checked
  witnesses := oneTwoTwoUpgradeRepresentative029Witnesses
  checked := oneTwoTwoUpgradeRepresentative029_checked

/-- Escalation code for representative 030. -/
def oneTwoTwoUpgradeRepresentative030Code : OneTwoTwoUpgradeCode :=
  (6, 7, 8)

end Freely290
