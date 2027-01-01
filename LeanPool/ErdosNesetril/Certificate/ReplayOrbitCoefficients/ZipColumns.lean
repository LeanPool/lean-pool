/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.Columns

/-! Check coefficients aggregated over the orbits of flag representatives. -/

@[expose] public section

namespace EN.Certificate

/-- Traverse the checked numerator row by a single list slice. -/
def orbitRowSliceZip {n : ℕ} {A : Type*} (orbit : Fin n → Fin n → A)
    (i : Fin n) (row : List ℤ) (denominator : ℚ) (start count : ℕ)
    (h : start + count ≤ n) : List (A × ℚ) :=
  List.zipWith (fun r (z : ℤ) => (r, (z : ℚ) / denominator))
    (List.ofFn fun j : Fin count => orbit i ⟨start + j.val, by have := j.isLt; omega⟩)
    ((row.drop start).take count)

theorem orbitRowSlice_eq_zip {n : ℕ} {A : Type*} (q : Fin n → Fin n → ℚ)
    (orbit : Fin n → Fin n → A) (i : Fin n) (row : List ℤ) (denominator : ℚ)
    (start count : ℕ) (h : start + count ≤ n) (hrow : start + count ≤ row.length)
    (hq : ∀ j : Fin n, q i j = ((row[j.val]?.getD 0 : ℤ) : ℚ) / denominator) :
    orbitRowSlice q orbit i start count h =
      orbitRowSliceZip orbit i row denominator start count h := by
  apply List.ext_getElem?
  intro j
  simp only [orbitRowSlice, orbitRowSliceZip, List.getElem?_ofFn, List.getElem?_zipWith]
  by_cases hj : j < count
  · have hindex : start + j < row.length := by omega
    simp only [dite_eq_left hj, List.getElem?_take_of_lt hj, List.getElem?_drop,
      hq, List.getElem?_eq_getElem hindex, Option.getD_some]
  · simp [hj]

end EN.Certificate
