/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.HigherAbc.HeightInequality
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.HigherAbc.ProjectiveInvariance
import LeanPool.BealConjecture.Transcendence.Shared.MvPolynomial.Support

/-! # Dehomogenization for Higher Abc -/

namespace OAI.NumberTheory.Vojta.Unbounded.HigherAbc
open MvPolynomial

public lemma slice {m : ℕ} (hm : 1 ≤ m) {P : MvPolynomial (Fin (m + 1)) ℚ}
    (hne : P ≠ 0) (hp : P.IsHomogeneous P.totalDegree) :
    ∃ q : MvPolynomial (Fin m) ℚ, q ≠ 0 ∧ q.totalDegree ≤ P.totalDegree ∧
      ∀ (E : Type) [Field E] [CharZero E] (x : Fin (m + 1) → E),
        x 0 = 1 → aeval (x ∘ Fin.succ) q = aeval x P := by
  let rows : Fin (m + 1) → MvPolynomial (Fin m) ℚ := Fin.cons 1 X
  let q := aeval rows P
  have he (E : Type) [Field E] [CharZero E] (x : Fin (m + 1) → E) (hx : x 0 = 1) :
      aeval (x ∘ Fin.succ) q = aeval x P := by
    dsimp only [q]
    rw [comp_aeval_apply]
    congr 2
    funext i
    induction i using Fin.cases <;> simp [rows, hx]
  refine ⟨q, ?_, ?_, he⟩
  · obtain ⟨a, _, hn, h⟩ := avoiding (by omega) hne
    let t := (a 0)⁻¹
    have ht : t ≠ 0 := inv_ne_zero (hn _)
    have hx : (t • a) (Fin.castSucc 0) = 1 := inv_mul_cancel₀ (hn _)
    intro hz
    apply (avoid_smul_iff hp a ht).mpr h
    rw [← he ℚ _ hx, hz, map_zero]
  · simpa only [mul_one] using totalDegree_bind₁_le (x := rows)
      (n := 1) (by intro i; induction i using Fin.cases <;> simp [rows]) P

end OAI.NumberTheory.Vojta.Unbounded.HigherAbc
