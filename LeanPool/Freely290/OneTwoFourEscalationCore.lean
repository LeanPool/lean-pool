/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.FiniteCoordinateCheck
public import LeanPool.Freely290.CheckedWitnessBlocks
public import LeanPool.Freely290.OneTwoFour
public import LeanPool.Freely290.OneTwoTwoEscalation

/-!
# Truant-fourteen extensions of 124, with one possible missing test

The positive box has 4963 raw parameters and 765 signed representatives.
Most representatives contain a diagonal 124 tail with fourth coefficient
not divisible by sixteen. The remaining twenty-four representatives have
an integral coset tail, obtained from three-square values congruent to one
modulo four. Explicit witnesses cover the finite initial range, except
possibly thirty. The final ambient theorem therefore uses a represented
thirty from the ambient form.
-/

@[expose] public section

namespace Freely290

/-- The finite indices used in the one two four upgrade table. -/
abbrev OneTwoFourUpgradeCode := Fin 15 × Fin 21 × Fin 29

/-- The one two four upgrade a data used in the quadratic-form certificates. -/
def oneTwoFourUpgradeA (c : OneTwoFourUpgradeCode) : Fin 3 → ℤ :=
  ![(c.1.val : ℤ) - 7, (c.2.1.val : ℤ) - 10, (c.2.2.val : ℤ) - 14]

/-- The one two four upgrade delta data used in the quadratic-form certificates. -/
def oneTwoFourUpgradeDelta (c : OneTwoFourUpgradeCode) : ℤ :=
  224 - 4 * oneTwoFourUpgradeA c 0 ^ 2 - 2 * oneTwoFourUpgradeA c 1 ^ 2 -
    oneTwoFourUpgradeA c 2 ^ 2

/-- The condition checked during replay of the one two four upgrade certificate. -/
def OneTwoFourUpgradeValid (c : OneTwoFourUpgradeCode) : Prop :=
  0 < oneTwoFourUpgradeDelta c

instance (c : OneTwoFourUpgradeCode) : Decidable (OneTwoFourUpgradeValid c) :=
  inferInstanceAs (Decidable (0 < oneTwoFourUpgradeDelta c))

/-- The finite indices used in the valid one two four upgrade table. -/
abbrev ValidOneTwoFourUpgradeCode := {c : OneTwoFourUpgradeCode // OneTwoFourUpgradeValid c}

theorem oneTwoFourUpgradeCode_card : Fintype.card OneTwoFourUpgradeCode = 9135 := by
  norm_num [OneTwoFourUpgradeCode, Fintype.card_prod]

private def oneTwoFourUpgradeCount (first : Fin 15) : ℕ :=
  naturalCoordinateSum (fun second : Fin 21 ↦ naturalCoordinateSum (fun third : Fin 29 ↦
    if OneTwoFourUpgradeValid (first, second, third) then 1 else 0))

private def oneTwoFourUpgradeCounts : Fin 15 → ℕ :=
  ![65, 173, 277, 349, 417, 461, 493, 493, 493, 461, 417, 349, 277, 173, 65]

private theorem oneTwoFourUpgradeCountAt00 :
    oneTwoFourUpgradeCount 0 = 65 := by decide +kernel

private theorem oneTwoFourUpgradeCountAt01 :
    oneTwoFourUpgradeCount 1 = 173 := by decide +kernel

private theorem oneTwoFourUpgradeCountAt02 :
    oneTwoFourUpgradeCount 2 = 277 := by decide +kernel

private theorem oneTwoFourUpgradeCountAt03 :
    oneTwoFourUpgradeCount 3 = 349 := by decide +kernel

private theorem oneTwoFourUpgradeCountAt04 :
    oneTwoFourUpgradeCount 4 = 417 := by decide +kernel

private theorem oneTwoFourUpgradeCountAt05 :
    oneTwoFourUpgradeCount 5 = 461 := by decide +kernel

private theorem oneTwoFourUpgradeCountAt06 :
    oneTwoFourUpgradeCount 6 = 493 := by decide +kernel

private theorem oneTwoFourUpgradeCountAt07 :
    oneTwoFourUpgradeCount 7 = 493 := by decide +kernel

private theorem oneTwoFourUpgradeCountAt08 :
    oneTwoFourUpgradeCount 8 = 493 := by decide +kernel

private theorem oneTwoFourUpgradeCountAt09 :
    oneTwoFourUpgradeCount 9 = 461 := by decide +kernel

private theorem oneTwoFourUpgradeCountAt10 :
    oneTwoFourUpgradeCount 10 = 417 := by decide +kernel

private theorem oneTwoFourUpgradeCountAt11 :
    oneTwoFourUpgradeCount 11 = 349 := by decide +kernel

private theorem oneTwoFourUpgradeCountAt12 :
    oneTwoFourUpgradeCount 12 = 277 := by decide +kernel

private theorem oneTwoFourUpgradeCountAt13 :
    oneTwoFourUpgradeCount 13 = 173 := by decide +kernel

private theorem oneTwoFourUpgradeCountAt14 :
    oneTwoFourUpgradeCount 14 = 65 := by decide +kernel

private theorem oneTwoFourUpgradeCounts_checked (first : Fin 15) :
    oneTwoFourUpgradeCount first =
      oneTwoFourUpgradeCounts first := by
  fin_cases first
  · exact oneTwoFourUpgradeCountAt00
  · exact oneTwoFourUpgradeCountAt01
  · exact oneTwoFourUpgradeCountAt02
  · exact oneTwoFourUpgradeCountAt03
  · exact oneTwoFourUpgradeCountAt04
  · exact oneTwoFourUpgradeCountAt05
  · exact oneTwoFourUpgradeCountAt06
  · exact oneTwoFourUpgradeCountAt07
  · exact oneTwoFourUpgradeCountAt08
  · exact oneTwoFourUpgradeCountAt09
  · exact oneTwoFourUpgradeCountAt10
  · exact oneTwoFourUpgradeCountAt11
  · exact oneTwoFourUpgradeCountAt12
  · exact oneTwoFourUpgradeCountAt13
  · exact oneTwoFourUpgradeCountAt14

theorem validOneTwoFourUpgradeCode_card : Fintype.card ValidOneTwoFourUpgradeCode = 4963 := by
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, ← naturalCoordinateSum_eq_sum]
  change naturalCoordinateSum oneTwoFourUpgradeCount = 4963
  have equal := funext oneTwoFourUpgradeCounts_checked
  rw [equal]
  decide +kernel

/-- The integral matrix for the one two four upgrade computation. -/
def oneTwoFourUpgradeMatrix (c : OneTwoFourUpgradeCode) : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, oneTwoFourUpgradeA c 0], ![0, 2, 0, oneTwoFourUpgradeA c 1],
    ![0, 0, 4, oneTwoFourUpgradeA c 2], ![0, 0, 0, 14]]

/-- The integral quadratic form used for one two four upgrade form. -/
def oneTwoFourUpgradeForm (c : OneTwoFourUpgradeCode) : QuadraticForm ℤ (Fin 4 → ℤ) :=
  (oneTwoFourUpgradeMatrix c).toQuadraticForm'

theorem oneTwoFourUpgradeForm_apply (c : OneTwoFourUpgradeCode) (u : Fin 4 → ℤ) :
    oneTwoFourUpgradeForm c u = u 0 ^ 2 + 2 * u 1 ^ 2 + 4 * u 2 ^ 2 + 14 * u 3 ^ 2 +
      oneTwoFourUpgradeA c 0 * u 0 * u 3 + oneTwoFourUpgradeA c 1 * u 1 * u 3 +
      oneTwoFourUpgradeA c 2 * u 2 * u 3 := by
  rw [oneTwoFourUpgradeForm, ← matrixValue_eq_form]
  simp [matrixValue, oneTwoFourUpgradeMatrix, Fin.sum_univ_succ, pow_two]
  ring

theorem oneTwoFourUpgrade_represents_of_seed {c : OneTwoFourUpgradeCode} {n : ℕ}
    (h : Represents oneTwoFour n) : Represents (oneTwoFourUpgradeForm c) n := by
  obtain ⟨x, hx⟩ := h
  refine ⟨![x 0, x 1, x 2, 0], ?_⟩
  rw [oneTwoFourUpgradeForm_apply]
  simpa [oneTwoFour_apply] using hx

/-- The orthogonal-tail input or witness data for one two four upgrade orthogonal step. -/
def oneTwoFourUpgradeOrthogonalStep (c : OneTwoFourUpgradeCode) : ℤ :=
  if oneTwoFourUpgradeA c 0 % 2 = 0 ∧ oneTwoFourUpgradeA c 1 % 4 = 0 ∧
      oneTwoFourUpgradeA c 2 % 8 = 0 then 1
    else if oneTwoFourUpgradeA c 1 % 2 = 0 ∧ oneTwoFourUpgradeA c 2 % 4 = 0 then 2
    else if oneTwoFourUpgradeA c 2 % 2 = 0 then 4 else 8

/-- The one two four upgrade tail coefficient data used in the quadratic-form certificates. -/
def oneTwoFourUpgradeTailCoefficient (c : OneTwoFourUpgradeCode) : ℕ :=
  (oneTwoFourUpgradeDelta c * oneTwoFourUpgradeOrthogonalStep c ^ 2 / 16).toNat

/-- The orthogonal-tail input or witness data for one two four upgrade orthogonal change. -/
def oneTwoFourUpgradeOrthogonalChange (c : OneTwoFourUpgradeCode) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -(oneTwoFourUpgradeA c 0 * oneTwoFourUpgradeOrthogonalStep c) / 2],
    ![0, 1, 0, -(oneTwoFourUpgradeA c 1 * oneTwoFourUpgradeOrthogonalStep c) / 4],
    ![0, 0, 1, -(oneTwoFourUpgradeA c 2 * oneTwoFourUpgradeOrthogonalStep c) / 8],
    ![0, 0, 0, oneTwoFourUpgradeOrthogonalStep c]]

/-- The one two four upgrade coset coordinate data used in the quadratic-form certificates. -/
def oneTwoFourUpgradeCosetCoordinate (c : OneTwoFourUpgradeCode) : ℤ :=
  oneTwoFourUpgradeOrthogonalStep c / 2

/-- The one two four upgrade coset offsets data used in the quadratic-form certificates. -/
def oneTwoFourUpgradeCosetOffsets (c : OneTwoFourUpgradeCode) : Fin 3 → ℤ :=
  ![oneTwoFourUpgradeA c 0 * oneTwoFourUpgradeCosetCoordinate c / 2,
    oneTwoFourUpgradeA c 1 * oneTwoFourUpgradeCosetCoordinate c / 4,
    oneTwoFourUpgradeA c 2 * oneTwoFourUpgradeCosetCoordinate c / 4]

/-- The one two four upgrade coset constant data used in the quadratic-form certificates. -/
def oneTwoFourUpgradeCosetConstant (c : OneTwoFourUpgradeCode) : ℕ :=
  oneTwoFourUpgradeTailCoefficient c / 4

/-- The proposition expressing one two four upgrade coset condition for the 290 theorem. -/
def OneTwoFourUpgradeCosetCondition (c : OneTwoFourUpgradeCode) : Prop :=
  (∀ i : Fin 3, oneTwoFourUpgradeA c i * oneTwoFourUpgradeCosetCoordinate c =
    (![2, 4, 4] : Fin 3 → ℤ) i * oneTwoFourUpgradeCosetOffsets c i) ∧
  oneTwoFourUpgradeCosetOffsets c 2 % 2 = 1 ∧
  14 * oneTwoFourUpgradeCosetCoordinate c ^ 2 - oneTwoFourUpgradeCosetOffsets c 0 ^ 2 -
    2 * oneTwoFourUpgradeCosetOffsets c 1 ^ 2 - oneTwoFourUpgradeCosetOffsets c 2 ^ 2 =
      (oneTwoFourUpgradeCosetConstant c : ℤ) ∧
  oneTwoFourUpgradeCosetConstant c % 8 = 4 ∧
  oneTwoFourUpgradeCosetConstant c ≤ 4 * oneTwoFourUpgradeTailCoefficient c

instance (c : OneTwoFourUpgradeCode) : Decidable (OneTwoFourUpgradeCosetCondition c) :=
  inferInstanceAs (Decidable (
    (∀ i : Fin 3, oneTwoFourUpgradeA c i * oneTwoFourUpgradeCosetCoordinate c =
      (![2, 4, 4] : Fin 3 → ℤ) i * oneTwoFourUpgradeCosetOffsets c i) ∧
    oneTwoFourUpgradeCosetOffsets c 2 % 2 = 1 ∧
    14 * oneTwoFourUpgradeCosetCoordinate c ^ 2 - oneTwoFourUpgradeCosetOffsets c 0 ^ 2 -
      2 * oneTwoFourUpgradeCosetOffsets c 1 ^ 2 - oneTwoFourUpgradeCosetOffsets c 2 ^ 2 =
        (oneTwoFourUpgradeCosetConstant c : ℤ) ∧
    oneTwoFourUpgradeCosetConstant c % 8 = 4 ∧
    oneTwoFourUpgradeCosetConstant c ≤ 4 * oneTwoFourUpgradeTailCoefficient c))

/-- The opposite-parity pair gives the two odd unit coordinates required by the 124 coset. -/
theorem oneTwoFourUpgrade_coset_eval {c : OneTwoFourUpgradeCode}
    (hc : OneTwoFourUpgradeCosetCondition c) (s u v : ℤ) (huv : u % 2 ≠ v % 2) :
    oneTwoFourUpgradeForm c
        ![u + v - oneTwoFourUpgradeCosetOffsets c 0,
          s - oneTwoFourUpgradeCosetOffsets c 1,
          (u - v - oneTwoFourUpgradeCosetOffsets c 2) / 2,
          oneTwoFourUpgradeCosetCoordinate c] =
      2 * (s ^ 2 + u ^ 2 + v ^ 2) + (oneTwoFourUpgradeCosetConstant c : ℤ) := by
  obtain ⟨ha, hγ, he, _, _⟩ := hc
  let α := oneTwoFourUpgradeCosetOffsets c 0
  let β := oneTwoFourUpgradeCosetOffsets c 1
  let γ := oneTwoFourUpgradeCosetOffsets c 2
  let w := oneTwoFourUpgradeCosetCoordinate c
  let x := u + v - α
  let y := s - β
  let z := (u - v - γ) / 2
  have hz : 2 * z + γ = u - v := by dsimp [z, γ]; omega
  have hax : oneTwoFourUpgradeA c 0 * x * w = 2 * α * x := by
    calc
      _ = (oneTwoFourUpgradeA c 0 * w) * x := by ring
      _ = _ := by rw [ha 0]; norm_num [α]
  have hby : oneTwoFourUpgradeA c 1 * y * w = 4 * β * y := by
    calc
      _ = (oneTwoFourUpgradeA c 1 * w) * y := by ring
      _ = _ := by rw [ha 1]; norm_num [β]
  have hcz : oneTwoFourUpgradeA c 2 * z * w = 4 * γ * z := by
    calc
      _ = (oneTwoFourUpgradeA c 2 * w) * z := by ring
      _ = _ := by rw [ha 2]; norm_num [γ]
  rw [oneTwoFourUpgradeForm_apply]
  change x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 14 * w ^ 2 +
      oneTwoFourUpgradeA c 0 * x * w + oneTwoFourUpgradeA c 1 * y * w +
      oneTwoFourUpgradeA c 2 * z * w = _
  rw [hax, hby, hcz]
  have hz₂ := congrArg (fun r : ℤ ↦ r ^ 2) hz
  change 14 * w ^ 2 - α ^ 2 - 2 * β ^ 2 - γ ^ 2 = _ at he
  dsimp [x, y]
  nlinarith [hz₂]

theorem oneTwoFourUpgrade_coset_represents {c : OneTwoFourUpgradeCode} {n : ℕ}
    (hc : OneTwoFourUpgradeCosetCondition c) (hn : n % 16 = 14)
    (hbound : 4 * oneTwoFourUpgradeTailCoefficient c < n) :
    Represents (oneTwoFourUpgradeForm c) n := by
  have he := hc.2.2.2.1
  have hle := hc.2.2.2.2
  let k := (n - oneTwoFourUpgradeCosetConstant c) / 2
  have hk4 : k % 4 = 1 := by dsimp [k]; omega
  have hk8 : k % 8 = 1 ∨ k % 8 = 5 := by omega
  have hrep : Represents threeSquares k :=
    threeSquares_of_admissible_odd_residue (hk8.elim Or.inl (fun h ↦ Or.inr (Or.inr h)))
  obtain ⟨s, u, v, huv, hpar⟩ := threeSquares_opposite_parity_of_mod_four hrep hk4
  have heq : n = 2 * k + oneTwoFourUpgradeCosetConstant c := by dsimp [k]; omega
  have heqZ : (n : ℤ) = 2 * (k : ℤ) + (oneTwoFourUpgradeCosetConstant c : ℤ) := by
    exact_mod_cast heq
  refine ⟨![u + v - oneTwoFourUpgradeCosetOffsets c 0,
    s - oneTwoFourUpgradeCosetOffsets c 1,
    (u - v - oneTwoFourUpgradeCosetOffsets c 2) / 2,
    oneTwoFourUpgradeCosetCoordinate c], ?_⟩
  rw [oneTwoFourUpgrade_coset_eval hc s u v hpar, huv]
  exact heqZ.symm

/-- The condition checked during replay of the one two four upgrade tail certificate. -/
def oneTwoFourUpgradeTailCheck (c : OneTwoFourUpgradeCode) : Bool :=
  decide (0 < oneTwoFourUpgradeTailCoefficient c ∧
    oneTwoFourUpgradeTailCoefficient c ≤ 892 ∧
    ((¬ 16 ∣ oneTwoFourUpgradeTailCoefficient c ∧
      matrixSubformCheck (oneTwoFourUpgradeMatrix c)
        (oneTwoFourPlusMatrix (oneTwoFourUpgradeTailCoefficient c))
        (oneTwoFourUpgradeOrthogonalChange c) = true) ∨
      OneTwoFourUpgradeCosetCondition c))

/-- The condition checked during replay of the one two four upgrade witness certificate. -/
def oneTwoFourUpgradeWitnessCheck (c : OneTwoFourUpgradeCode)
    (w : Fin (oneTwoFourUpgradeTailCoefficient c / 4 + 1) → (Fin 4 → ℤ)) : Bool :=
  decide (∀ k : Fin (oneTwoFourUpgradeTailCoefficient c / 4 + 1),
    16 * k.val + 14 ≤ 4 * oneTwoFourUpgradeTailCoefficient c → 16 * k.val + 14 ≠ 30 →
      matrixValue (oneTwoFourUpgradeMatrix c) (w k) = ((16 * k.val + 14 : ℕ) : ℤ))

theorem oneTwoFourUpgradeWitnessCheck_sound {c : OneTwoFourUpgradeCode}
    {w : Fin (oneTwoFourUpgradeTailCoefficient c / 4 + 1) → (Fin 4 → ℤ)}
    (h : oneTwoFourUpgradeWitnessCheck c w = true) :
    Checks (oneTwoFourUpgradeForm c)
      ((squarefreeTests (4 * oneTwoFourUpgradeTailCoefficient c)).erase 30) := by
  have hw : ∀ k : Fin (oneTwoFourUpgradeTailCoefficient c / 4 + 1),
      16 * k.val + 14 ≤ 4 * oneTwoFourUpgradeTailCoefficient c → 16 * k.val + 14 ≠ 30 →
        matrixValue (oneTwoFourUpgradeMatrix c) (w k) = ((16 * k.val + 14 : ℕ) : ℤ) :=
    of_decide_eq_true h
  intro n hn
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hn
  obtain ⟨hIcc, hs⟩ := Finset.mem_filter.mp hmem
  have hle := (Finset.mem_Icc.mp hIcc).2
  by_cases h14 : n % 16 = 14
  · let k : Fin (oneTwoFourUpgradeTailCoefficient c / 4 + 1) := ⟨n / 16, by omega⟩
    have hb : 16 * k.val + 14 ≤ 4 * oneTwoFourUpgradeTailCoefficient c := by dsimp [k]; omega
    have heq : 16 * k.val + 14 = n := by dsimp [k]; omega
    have hkne : 16 * k.val + 14 ≠ 30 := by omega
    refine ⟨w k, (matrixValue_eq_form (oneTwoFourUpgradeMatrix c) (w k)).symm.trans ?_⟩
    rw [hw k hb hkne, heq]
  · exact oneTwoFourUpgrade_represents_of_seed
      ((oneTwoFour_represents_iff n).mpr
        (squarefree_oneOneTwo_of_mod_sixteen_ne_fourteen hs h14))

/-- The data used to verify one two four upgrade certificate. -/
abbrev OneTwoFourUpgradeCertificate :=
  CheckedTailWitnessVector OneTwoFourUpgradeCode (Fin 4 → ℤ)
    OneTwoFourUpgradeValid oneTwoFourUpgradeTailCheck
    (fun code => oneTwoFourUpgradeTailCoefficient code / 4 + 1) oneTwoFourUpgradeWitnessCheck

theorem OneTwoFourUpgradeCertificate.represents_squarefree_of_ne_thirty
    (C : OneTwoFourUpgradeCertificate) {n : ℕ} (hn : 0 < n) (hs : Squarefree n)
    (hne : n ≠ 30) : Represents (oneTwoFourUpgradeForm C.code) n := by
  by_cases hle : n ≤ 4 * oneTwoFourUpgradeTailCoefficient C.code
  · exact oneTwoFourUpgradeWitnessCheck_sound C.checked n
      (Finset.mem_erase.mpr ⟨hne,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, hle⟩, hs⟩⟩)
  · have h : 0 < oneTwoFourUpgradeTailCoefficient C.code ∧
        oneTwoFourUpgradeTailCoefficient C.code ≤ 892 ∧
        ((¬ 16 ∣ oneTwoFourUpgradeTailCoefficient C.code ∧
          matrixSubformCheck (oneTwoFourUpgradeMatrix C.code)
            (oneTwoFourPlusMatrix (oneTwoFourUpgradeTailCoefficient C.code))
            (oneTwoFourUpgradeOrthogonalChange C.code) = true) ∨
          OneTwoFourUpgradeCosetCondition C.code) := of_decide_eq_true C.tail_checked
    rcases h.2.2 with hregular | hcoset
    · apply matrixSubformCheck_represents hregular.2
      rw [oneTwoFourPlusMatrix_form_eq]
      exact oneTwoFourPlus_represents_squarefree_tail h.1 hregular.1 hs (by omega)
    · by_cases h14 : n % 16 = 14
      · exact oneTwoFourUpgrade_coset_represents hcoset h14 (by omega)
      · exact oneTwoFourUpgrade_represents_of_seed
          ((oneTwoFour_represents_iff n).mpr
            (squarefree_oneOneTwo_of_mod_sixteen_ne_fourteen hs h14))

theorem OneTwoFourUpgradeCertificate.universal_of_thirty
    (C : OneTwoFourUpgradeCertificate) (h30 : Represents (oneTwoFourUpgradeForm C.code) 30) :
    Universal (oneTwoFourUpgradeForm C.code) := by
  apply universal_iff_squarefree_representation.mpr
  intro n hn hs
  by_cases h : n = 30
  · simpa only [h] using h30
  · exact C.represents_squarefree_of_ne_thirty hn hs h

end Freely290
