/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.TernarySubformCover
public import LeanPool.Freely290.QuaternaryEscalation
public import LeanPool.Freely290.IntegralEquivalence

/-! # Candidate 23 full upgrade core

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 23 full seed computation. -/
def candidate23FullSeedMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![1, 0, -2], ![0, 2, -1], ![0, 0, 5]]

/-- The data used to verify candidate 23 full seed. -/
def candidate23FullSeed : QuadraticForm ℤ (Fin 3 → ℤ) :=
  candidate23FullSeedMatrix.toQuadraticForm'

theorem candidate23FullSeed_apply (x : Fin 3 → ℤ) :
    candidate23FullSeed x =
      x 0 ^ 2 + 2 * x 1 ^ 2 + 5 * x 2 ^ 2 + (-2) * x 0 * x 2 + (-1) * x 1 * x 2 :=
  by
  rw [candidate23FullSeed, ← matrixValue_eq_form]
  simp [matrixValue, candidate23FullSeedMatrix, Fin.sum_univ_succ]
  ring

theorem candidate23FullSeed_eq_candidate :
    candidate23FullSeed = ternarySubformCandidateForm 23 := by
  exact
    matrixQuadraticEqCheck_sound (A := candidate23FullSeedMatrix) (B :=
      ternaryUpperMatrix (ternarySubformCandidateCode 23)) (by decide +kernel)

theorem candidate23FullSeed_posDef : candidate23FullSeed.PosDef :=
  by
  rw [candidate23FullSeed_eq_candidate]
  exact ternarySubformCandidateForm_posDef 23

theorem candidate23FullSeed_truant : Truant candidate23FullSeed 31 :=
  by
  rw [candidate23FullSeed_eq_candidate]
  exact ternarySubformCandidateForm_truant 23

/-- The finite indices used in the candidate 23 full upgrade table. -/
abbrev Candidate23FullUpgradeCode :=
  Fin 23 × Fin 31 × Fin 49

/-- The candidate 23 full upgrade a data used in the quadratic-form certificates. -/
def candidate23FullUpgradeA (c : Candidate23FullUpgradeCode) : Fin 3 → ℤ :=
  ![(c.1.val : ℤ) - 11, (c.2.1.val : ℤ) - 15, (c.2.2.val : ℤ) - 24]

/-- The candidate 23 full upgrade adjugate cross data used in the quadratic-form certificates. -/
def candidate23FullUpgradeAdjugateCross (c : Candidate23FullUpgradeCode) : Fin 3 → ℤ :=
  ![39 * candidate23FullUpgradeA c 0 + 2 * candidate23FullUpgradeA c 1 +
      8 * candidate23FullUpgradeA c 2,
    2 * candidate23FullUpgradeA c 0 + 16 * candidate23FullUpgradeA c 1 +
      2 * candidate23FullUpgradeA c 2,
    8 * candidate23FullUpgradeA c 0 + 2 * candidate23FullUpgradeA c 1 +
      8 * candidate23FullUpgradeA c 2]

/-- The candidate 23 full upgrade delta data used in the quadratic-form certificates. -/
def candidate23FullUpgradeDelta (c : Candidate23FullUpgradeCode) : ℤ :=
  3844 - candidate23FullUpgradeA c 0 * candidate23FullUpgradeAdjugateCross c 0 -
      candidate23FullUpgradeA c 1 * candidate23FullUpgradeAdjugateCross c 1 -
    candidate23FullUpgradeA c 2 * candidate23FullUpgradeAdjugateCross c 2

/-- The condition checked during replay of the candidate 23 full upgrade certificate. -/
def Candidate23FullUpgradeValid (c : Candidate23FullUpgradeCode) : Prop :=
  0 ≤ candidate23FullUpgradeDelta c

instance (c : Candidate23FullUpgradeCode) : Decidable (Candidate23FullUpgradeValid c) :=
  inferInstanceAs (Decidable (0 ≤ candidate23FullUpgradeDelta c))

/-- The integral matrix for the candidate 23 full upgrade computation. -/
def candidate23FullUpgradeMatrix (c : Candidate23FullUpgradeCode) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, -2, candidate23FullUpgradeA c 0], ![0, 2, -1, candidate23FullUpgradeA c 1],
    ![0, 0, 5, candidate23FullUpgradeA c 2], ![0, 0, 0, 31]]

/-- The integral quadratic form used for candidate 23 full upgrade form. -/
def candidate23FullUpgradeForm (c : Candidate23FullUpgradeCode) :
    QuadraticForm ℤ (Fin 4 → ℤ) :=
  (candidate23FullUpgradeMatrix c).toQuadraticForm'

theorem candidate23FullUpgradeForm_apply (c : Candidate23FullUpgradeCode)
    (x : Fin 4 → ℤ) :
    candidate23FullUpgradeForm c x =
      x 0 ^ 2 + 2 * x 1 ^ 2 + 5 * x 2 ^ 2 + (-2) * x 0 * x 2 + (-1) * x 1 * x 2 +
              31 * x 3 ^ 2 +
            candidate23FullUpgradeA c 0 * x 0 * x 3 +
          candidate23FullUpgradeA c 1 * x 1 * x 3 +
        candidate23FullUpgradeA c 2 * x 2 * x 3 :=
  by
  rw [candidate23FullUpgradeForm, ← matrixValue_eq_form]
  simp [matrixValue, candidate23FullUpgradeMatrix, Fin.sum_univ_succ]
  ring

theorem candidate23FullUpgrade_valid_of_nonneg (c : Candidate23FullUpgradeCode)
    (h : ∀ x, 0 ≤ candidate23FullUpgradeForm c x) : Candidate23FullUpgradeValid c :=
  by
  let j := candidate23FullUpgradeAdjugateCross c
  have he :
    candidate23FullUpgradeForm c ![-j 0, -j 1, -j 2, 62] =
      31 * candidate23FullUpgradeDelta c :=
    by
    rw [candidate23FullUpgradeForm_apply]
    simp [candidate23FullUpgradeDelta, candidate23FullUpgradeAdjugateCross, j]
    ring
  have hnonneg : 0 ≤ 31 * candidate23FullUpgradeDelta c := he ▸ h _
  change 0 ≤ candidate23FullUpgradeDelta c
  omega

end Freely290
