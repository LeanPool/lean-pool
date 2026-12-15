/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate26Aux14Rational294Substitutions
public import LeanPool.Freely290.RationalSubstitutionRow
public import LeanPool.Freely290.SplitPrimeOrthogonalCost
public import LeanPool.Freely290.Candidate26FourteenTargets
public import LeanPool.Freely290.BalancedFiniteBool

/-! # Candidate 26 aux 14 rational 294 rows

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

private def candidate26Aux14Rational294Coeff : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 14, 0, -1, -2, -2, -2, 2⟩
private theorem candidate26Aux14Rational294Coeff_eq :
    compactQuaternaryCoefficients candidate26Aux14Rational294Matrix =
      candidate26Aux14Rational294Coeff :=
  by decide +kernel

private theorem candidate26Aux14Rational294R000 {n : ℕ} (hr : n % 80 = 14)
    (_ : Squarefree n) :
    Represents candidate26Aux14Rational294Matrix.toQuadraticForm' n :=
  by
  by_cases hc : 0 ≤ n
  · exact
      rationalSubstitution_represents_on_row (candidate26Aux14Rational294Criteria 0)
        (candidate26Aux14Rational294Pieces 0) hr (by decide +kernel) (by decide +kernel)
        ⟨0, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hc
  · have he := Nat.div_add_mod n 80
    rw [hr] at he
    omega

private theorem candidate26Aux14Rational294R001 {n : ℕ} (hr : n % 80 = 30)
    (_ : Squarefree n) :
    Represents candidate26Aux14Rational294Matrix.toQuadraticForm' n :=
  by
  by_cases hc : 17 ≤ n
  · exact
      rationalSubstitution_represents_on_row (candidate26Aux14Rational294Criteria 0)
        (candidate26Aux14Rational294Pieces 0) hr (by decide +kernel) (by decide +kernel)
        ⟨1, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hc
  · have he := Nat.div_add_mod n 80
    rw [hr] at he
    omega

private theorem candidate26Aux14Rational294R002 {n : ℕ} (hr : n % 80 = 46)
    (_ : Squarefree n) :
    Represents candidate26Aux14Rational294Matrix.toQuadraticForm' n :=
  by
  by_cases hc : 0 ≤ n
  · exact
      rationalSubstitution_represents_on_row (candidate26Aux14Rational294Criteria 0)
        (candidate26Aux14Rational294Pieces 0) hr (by decide +kernel) (by decide +kernel)
        ⟨0, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hc
  · have he := Nat.div_add_mod n 80
    rw [hr] at he
    omega

private theorem candidate26Aux14Rational294R003 {n : ℕ} (hr : n % 80 = 62)
    (_ : Squarefree n) :
    Represents candidate26Aux14Rational294Matrix.toQuadraticForm' n :=
  by
  by_cases hc : 0 ≤ n
  · exact
      rationalSubstitution_represents_on_row (candidate26Aux14Rational294Criteria 0)
        (candidate26Aux14Rational294Pieces 0) hr (by decide +kernel) (by decide +kernel)
        ⟨0, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hc
  · have he := Nat.div_add_mod n 80
    rw [hr] at he
    omega

private theorem candidate26Aux14Rational294R004 {n : ℕ} (hr : n % 80 = 78)
    (_ : Squarefree n) :
    Represents candidate26Aux14Rational294Matrix.toQuadraticForm' n :=
  by
  by_cases hc : 0 ≤ n
  · exact
      rationalSubstitution_represents_on_row (candidate26Aux14Rational294Criteria 0)
        (candidate26Aux14Rational294Pieces 0) hr (by decide +kernel) (by decide +kernel)
        ⟨0, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hc
  · have he := Nat.div_add_mod n 80
    rw [hr] at he
    omega

theorem candidate26Aux14Rational294_represents {n : ℕ} (hs : Squarefree n)
    (hz : n % 16 = 14) : Represents (candidate26FourteenTarget 294).toQuadraticForm' n :=
  by
  rw [matrixQuadraticEqCheck_sound (A := candidate26FourteenTarget 294) (B :=
      candidate26Aux14Rational294Matrix) (by decide +kernel)]
  have hmod : (n % 80) % 16 = 14 := by rwa [Nat.mod_mod_of_dvd n (by decide : 16 ∣ 80)]
  let j : Fin 5 := ⟨n % 80 / 16, by omega⟩
  have he : n % 80 = 16 * j.val + 14 := by dsimp [j]; omega
  have allRows :
    ∀ b : Fin 5,
      n % 80 = 16 * b.val + 14 →
        Represents candidate26Aux14Rational294Matrix.toQuadraticForm' n :=
    by
    intro b
    fin_cases b
    · exact fun h ↦ candidate26Aux14Rational294R000 h hs
    · exact fun h ↦ candidate26Aux14Rational294R001 h hs
    · exact fun h ↦ candidate26Aux14Rational294R002 h hs
    · exact fun h ↦ candidate26Aux14Rational294R003 h hs
    · exact fun h ↦ candidate26Aux14Rational294R004 h hs
  exact allRows j he

end Freely290
