/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26Aux14Rational239Substitutions
public import LeanPool.Freely290.RationalSubstitutionRow
public import LeanPool.Freely290.SplitPrimeOrthogonalCost
public import LeanPool.Freely290.Candidate26FourteenTargets
public import LeanPool.Freely290.BalancedFiniteBool

/-! # Candidate 26 aux 14 rational 239 rows

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

private def candidate26Aux14Rational239Coeff : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 14, 0, -1, -3, -2, -2, -2⟩
private theorem candidate26Aux14Rational239Coeff_eq :
    compactQuaternaryCoefficients candidate26Aux14Rational239Matrix =
      candidate26Aux14Rational239Coeff :=
  by decide +kernel

private theorem candidate26Aux14Rational239R000 {n : ℕ} (hr : n % 16 = 14)
    (_ : Squarefree n) :
    Represents candidate26Aux14Rational239Matrix.toQuadraticForm' n :=
  by
  by_cases hc : 0 ≤ n
  · exact
      rationalSubstitution_represents_on_row (candidate26Aux14Rational239Criteria 0)
        (candidate26Aux14Rational239Pieces 0) hr (by decide +kernel) (by decide +kernel)
        ⟨0, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hc
  · have he := Nat.div_add_mod n 16
    rw [hr] at he
    omega

theorem candidate26Aux14Rational239_represents {n : ℕ} (hs : Squarefree n)
    (hz : n % 16 = 14) : Represents (candidate26FourteenTarget 239).toQuadraticForm' n :=
  by
  rw [matrixQuadraticEqCheck_sound (A := candidate26FourteenTarget 239) (B :=
      candidate26Aux14Rational239Matrix) (by decide +kernel)]
  have hmod : (n % 16) % 16 = 14 := by rwa [Nat.mod_mod_of_dvd n (by decide : 16 ∣ 16)]
  let j : Fin 1 := ⟨n % 16 / 16, by omega⟩
  have he : n % 16 = 16 * j.val + 14 := by dsimp [j]; omega
  have allRows :
    ∀ b : Fin 1,
      n % 16 = 16 * b.val + 14 →
        Represents candidate26Aux14Rational239Matrix.toQuadraticForm' n :=
    by
    intro b
    fin_cases b
    · exact fun h ↦ candidate26Aux14Rational239R000 h hs
  exact allRows j he

end Freely290
