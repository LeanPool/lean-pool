/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GeneratedOneTwoThreeNeighborTenLookup00
public import LeanPool.Freely290.GeneratedOneTwoThreeNeighborTenLookup01
public import LeanPool.Freely290.GeneratedOneTwoThreeNeighborTenLookup02
public import LeanPool.Freely290.GeneratedOneTwoThreeNeighborTenLookup03
public import LeanPool.Freely290.GeneratedOneTwoThreeNeighborTenLookup04
public import LeanPool.Freely290.GeneratedOneTwoThreeNeighborTenLookup05
public import LeanPool.Freely290.GeneratedOneTwoThreeNeighborTenLookup06
public import LeanPool.Freely290.GeneratedOneTwoThreeNeighborTenLookup07
public import LeanPool.Freely290.GeneratedOneTwoThreeNeighborTenLookup08

/-! # One two three neighbor ten escalation -/


@[expose] public section

namespace Freely290

/-- The one two three neighbor ten upgrade lookup table for finite certificate replay. -/
def oneTwoThreeNeighborTenUpgradeLookup : Fin 9 → Fin 13 → Fin 15 → (Fin 119 × Fin 8) :=
  ![oneTwoThreeNeighborTenUpgradeLookupBlock00,
    oneTwoThreeNeighborTenUpgradeLookupBlock01,
    oneTwoThreeNeighborTenUpgradeLookupBlock02,
    oneTwoThreeNeighborTenUpgradeLookupBlock03,
    oneTwoThreeNeighborTenUpgradeLookupBlock04,
    oneTwoThreeNeighborTenUpgradeLookupBlock05,
    oneTwoThreeNeighborTenUpgradeLookupBlock06,
    oneTwoThreeNeighborTenUpgradeLookupBlock07,
    oneTwoThreeNeighborTenUpgradeLookupBlock08]
theorem oneTwoThreeNeighborTenUpgradeLookup_checked (i : Fin 9) (j : Fin 13) :
    ∀ k : Fin 15,
      OneTwoThreeNeighborTenUpgradeValid (i, j, k) →
        matrixSubformCheck (oneTwoThreeNeighborTenUpgradeMatrix (i, j, k))
            (oneTwoThreeNeighborTenUpgradeMatrix
              (oneTwoThreeNeighborTenUpgradeRepresentativeCodes
                (oneTwoThreeNeighborTenUpgradeLookup i j k).1))
            (oneTwoThreeNeighborTenUpgradeAutomorphisms
              (oneTwoThreeNeighborTenUpgradeLookup i j k).2) =
          true :=
  by
  fin_cases i
  · fin_cases j
    · exact oneTwoThreeNeighborTenUpgradeLookup00At00_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup00At01_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup00At02_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup00At03_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup00At04_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup00At05_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup00At06_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup00At07_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup00At08_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup00At09_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup00At10_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup00At11_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup00At12_checked
  · fin_cases j
    · exact oneTwoThreeNeighborTenUpgradeLookup01At00_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup01At01_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup01At02_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup01At03_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup01At04_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup01At05_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup01At06_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup01At07_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup01At08_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup01At09_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup01At10_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup01At11_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup01At12_checked
  · fin_cases j
    · exact oneTwoThreeNeighborTenUpgradeLookup02At00_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup02At01_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup02At02_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup02At03_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup02At04_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup02At05_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup02At06_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup02At07_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup02At08_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup02At09_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup02At10_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup02At11_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup02At12_checked
  · fin_cases j
    · exact oneTwoThreeNeighborTenUpgradeLookup03At00_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup03At01_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup03At02_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup03At03_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup03At04_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup03At05_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup03At06_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup03At07_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup03At08_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup03At09_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup03At10_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup03At11_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup03At12_checked
  · fin_cases j
    · exact oneTwoThreeNeighborTenUpgradeLookup04At00_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup04At01_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup04At02_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup04At03_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup04At04_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup04At05_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup04At06_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup04At07_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup04At08_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup04At09_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup04At10_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup04At11_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup04At12_checked
  · fin_cases j
    · exact oneTwoThreeNeighborTenUpgradeLookup05At00_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup05At01_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup05At02_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup05At03_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup05At04_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup05At05_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup05At06_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup05At07_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup05At08_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup05At09_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup05At10_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup05At11_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup05At12_checked
  · fin_cases j
    · exact oneTwoThreeNeighborTenUpgradeLookup06At00_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup06At01_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup06At02_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup06At03_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup06At04_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup06At05_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup06At06_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup06At07_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup06At08_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup06At09_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup06At10_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup06At11_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup06At12_checked
  · fin_cases j
    · exact oneTwoThreeNeighborTenUpgradeLookup07At00_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup07At01_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup07At02_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup07At03_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup07At04_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup07At05_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup07At06_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup07At07_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup07At08_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup07At09_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup07At10_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup07At11_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup07At12_checked
  · fin_cases j
    · exact oneTwoThreeNeighborTenUpgradeLookup08At00_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup08At01_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup08At02_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup08At03_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup08At04_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup08At05_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup08At06_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup08At07_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup08At08_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup08At09_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup08At10_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup08At11_checked
    · exact oneTwoThreeNeighborTenUpgradeLookup08At12_checked

variable {M : Type*} [AddCommGroup M]

theorem oneTwoThreeNeighborTenUpgrade_universal_of_comp {Q : QuadraticForm ℤ M}
    (hQ : ∀ x, 0 ≤ Q x) (hchecks : Checks Q critical)
    (c : OneTwoThreeNeighborTenUpgradeCode) (hc : OneTwoThreeNeighborTenUpgradeValid c)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M) (hf : Q.comp f = oneTwoThreeNeighborTenUpgradeForm c) :
    Universal Q :=
  by
  have h := oneTwoThreeNeighborTenUpgradeLookup_checked c.1 c.2.1 c.2.2 hc
  let i := (oneTwoThreeNeighborTenUpgradeLookup c.1 c.2.1 c.2.2).1
  let T :=
    oneTwoThreeNeighborTenUpgradeAutomorphisms
      (oneTwoThreeNeighborTenUpgradeLookup c.1 c.2.1 c.2.2).2
  apply
    oneTwoThreeNeighborTenUpgradeRepresentative_universal_of_comp hQ hchecks i
      (f.comp T.toLin')
  apply QuadraticMap.ext
  intro x
  change
    Q (f (T.toLin' x)) =
      (oneTwoThreeNeighborTenUpgradeForm
          (oneTwoThreeNeighborTenUpgradeRepresentativeCodes i))
        x
  exact
    (congrArg (fun R : QuadraticForm ℤ (Fin 4 → ℤ) ↦ R (T.toLin' x)) hf).trans
      (congrArg (fun R : QuadraticForm ℤ (Fin 4 → ℤ) ↦ R x) (matrixSubformCheck_sound h))

end Freely290
