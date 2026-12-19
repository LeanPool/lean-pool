/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.Upper

/-! Read weighted coefficient rows from the exact integer data and the row scale. -/

/- Traverse a numerator row once, preserving the choice of orbit and the
   weight of each column. Missing entries have the original default zero. -/
@[expose] public section
namespace EN.Certificate.StreamRow

/-- Read a fixed number of coefficients starting at the given index, padding with zero. -/
def read (f : ℕ → ℤ → ℕ × ℚ) : ℕ → ℕ → List ℤ → List (ℕ × ℚ)
  | 0, _, _ => []
  | n+1, j, [] => f j 0 :: read f n (j+1) []
  | n+1, j, z :: zs => f j z :: read f n (j+1) zs

private theorem read_eq (f : ℕ → ℤ → ℕ × ℚ) (count start : ℕ) (zs : List ℤ) :
    read f count start zs =
      List.ofFn (fun k : Fin count => f (start + k.val) (zs[k.val]?.getD 0)) := by
  induction count generalizing start zs with
  | zero => simp [read]
  | succ n ih =>
    rw [List.ofFn_succ]
    cases zs <;> simp [read, ih, Nat.add_assoc, Nat.add_comm 1]

/-- Decode a rational coefficient, doubling an off-diagonal entry used in an upper-triangular
sum. -/
def coeff (d : ℕ) (i : ℕ) (upper : Bool) (j : ℕ) (z : ℤ) : ℚ :=
  mkRat (if upper && decide (i ≠ j) then z+z else z) d

theorem read_slice {n : ℕ} (q : Fin n → Fin n → ℚ)
    (orbit : Fin n → Fin n → ℕ) (i : Fin n) (row : List ℤ) (d : ℕ)
    (upper : Bool) (start count : ℕ) (h : start + count ≤ n)
    (hq : ∀ j : Fin n, q i j = ((row[j.val]?.getD 0 : ℤ) : ℚ) / (d : ℚ)) :
    orbitRowSlice (if upper then UpperOrbit.weighted q else q) orbit i start count h =
      read (fun j z => (orbit i (if h : j < n then ⟨j,h⟩ else i), coeff d i.val upper j z))
        count start (row.drop start) := by
  rw [read_eq, orbitRowSlice]
  apply congrArg List.ofFn
  funext k
  have hk : start + k.val < n := by omega
  simp only [dite_eq_left hk, List.getElem?_drop, coeff, Rat.mkRat_eq_div]
  cases upper
  · simp [hq]
  · simp only [ite_true, UpperOrbit.weighted, hq]
    split
    · rename_i he
      have he' := congrArg Fin.val he
      simp at he'
      simp [he']
    · rename_i he
      have he' : i.val ≠ start + k.val := fun hv => he (Fin.ext hv)
      simp [he', add_div]

end EN.Certificate.StreamRow
