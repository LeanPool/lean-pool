/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Freely290.MatrixCertificate

/-! Replay the truant search in a half-box using the ternary polynomial. -/

@[expose] public section

namespace Freely290.TernaryTruantReplay

/-- Evaluate the ternary polynomial, with the constant and linear terms in the last coordinate
factored so that a search can share them across that coordinate. -/
def value (A : Matrix (Fin 3) (Fin 3) ℤ) (x y z : ℤ) : ℤ :=
  A 0 0 * x * x + A 1 1 * y * y + (A 0 1 + A 1 0) * x * y +
    z * ((A 0 2 + A 2 0) * x + (A 1 2 + A 2 1) * y + A 2 2 * z)

theorem value_eq_matrixValue (A : Matrix (Fin 3) (Fin 3) ℤ) (x : Fin 3 → ℤ) :
    value A (x 0) (x 1) (x 2) = matrixValue A x := by
  simp only [value, matrixValue, Fin.sum_univ_three]
  ring

private theorem matrixValue_neg (A : Matrix (Fin 3) (Fin 3) ℤ) (x : Fin 3 → ℤ) :
    matrixValue A (-x) = matrixValue A x := by
  simp only [matrixValue, Pi.neg_apply, mul_neg, neg_mul, neg_neg]

/-- Choose nonnegative last coordinates, since reversing all three signs preserves the value. -/
def halfBoxSearch (A : Matrix (Fin 3) (Fin 3) ℤ) (radius : Fin 3 → ℕ) (n : ℕ) : Bool :=
  (List.range (2 * radius 0 + 1)).any fun i ↦
    (List.range (2 * radius 1 + 1)).any fun j ↦
      (List.range (radius 2 + 1)).any fun k ↦
        value A ((i : ℤ) - radius 0) ((j : ℤ) - radius 1) (k : ℤ) == (n : ℤ)

private theorem offset_index (radius : ℕ) (x : ℤ)
    (bounds : -(radius : ℤ) ≤ x ∧ x ≤ (radius : ℤ)) :
    ∃ i : ℕ, i < 2 * radius + 1 ∧ (i : ℤ) - radius = x := by
  exact ⟨(x + radius).toNat, by omega, by omega⟩

theorem halfBoxSearch_eq (A : Matrix (Fin 3) (Fin 3) ℤ) (radius : Fin 3 → ℕ) (n : ℕ) :
    halfBoxSearch A radius n = boxSearch A radius n := by
  apply Bool.eq_iff_iff.mpr
  rw [boxSearch_eq_true_iff]
  simp only [halfBoxSearch, List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨i, hi, j, hj, k, hk, checked⟩
    let x : Fin 3 → ℤ := ![(i : ℤ) - radius 0, (j : ℤ) - radius 1, (k : ℤ)]
    have bounds (t : Fin 3) : -(radius t : ℤ) ≤ x t ∧ x t ≤ (radius t : ℤ) := by
      fin_cases t
      · change -(radius 0 : ℤ) ≤ (i : ℤ) - radius 0 ∧ (i : ℤ) - radius 0 ≤ radius 0
        omega
      · change -(radius 1 : ℤ) ≤ (j : ℤ) - radius 1 ∧ (j : ℤ) - radius 1 ≤ radius 1
        omega
      · change -(radius 2 : ℤ) ≤ (k : ℤ) ∧ (k : ℤ) ≤ (radius 2 : ℤ)
        omega
    refine ⟨fun t ↦ ⟨x t, Finset.mem_Icc.mpr (bounds t)⟩, ?_⟩
    change matrixValue A x = (n : ℤ)
    rw [← value_eq_matrixValue]
    exact checked
  · rintro ⟨witness, hw⟩
    let x := boxVector witness
    let y := if 0 ≤ x 2 then x else -x
    have bounds (t : Fin 3) : -(radius t : ℤ) ≤ y t ∧ y t ≤ (radius t : ℤ) := by
      have hx : -(radius t : ℤ) ≤ x t ∧ x t ≤ (radius t : ℤ) :=
        Finset.mem_Icc.mp (witness t).property
      unfold y
      split
      · exact hx
      · simp only [Pi.neg_apply]
        omega
    have lastNonneg : 0 ≤ y 2 := by
      unfold y
      split
      · assumption
      · simp only [Pi.neg_apply]
        omega
    have hy : matrixValue A y = (n : ℤ) := by
      unfold y
      split
      · exact hw
      · rw [matrixValue_neg]
        exact hw
    obtain ⟨i, hi, ei⟩ := offset_index (radius 0) (y 0) (bounds 0)
    obtain ⟨j, hj, ej⟩ := offset_index (radius 1) (y 1) (bounds 1)
    refine ⟨i, hi, j, hj, (y 2).toNat, by have := (bounds 2).2; omega, ?_⟩
    rw [ei, ej, Int.toNat_of_nonneg lastNonneg, value_eq_matrixValue]
    exact hy

/-- Check ternary truant data by the same coefficient and witness tests and the reduced box. -/
def truantCheck (A : Matrix (Fin 3) (Fin 3) ℤ) (T : MatrixTruantData 3) : Bool :=
  decide (0 < T.truant) && matrixBoundCheck A T.coordinates &&
    ((List.finRange T.truant).all fun n ↦
      let x := T.witnesses n
      value A (x 0) (x 1) (x 2) == (n.val : ℤ)) &&
    !(halfBoxSearch A (T.radius T.truant) T.truant)

theorem truantCheck_eq (A : Matrix (Fin 3) (Fin 3) ℤ) (T : MatrixTruantData 3) :
    truantCheck A T = matrixTruantCheck A T := by
  apply Bool.eq_iff_iff.mpr
  simp only [truantCheck, matrixTruantCheck, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq,
    value_eq_matrixValue, halfBoxSearch_eq, and_assoc]

/-- Select the symmetric half-box when replaying the ternary certificates. -/
scoped instance (priority := high) truantDecidable (A : Matrix (Fin 3) (Fin 3) ℤ)
    (T : MatrixTruantData 3) : Decidable (matrixTruantCheck A T = true) :=
  decidable_of_iff (truantCheck A T = true) (by rw [truantCheck_eq])

end Freely290.TernaryTruantReplay
