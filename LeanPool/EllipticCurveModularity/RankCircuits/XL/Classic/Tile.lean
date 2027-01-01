/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FinCases

/-! The positive-index quadruple sum shared by crossing and Lambert-product formulas. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

/-- The product of the signs of the first and third entries of an integer quadruple. -/
def sign (x : Fin 4 → ℤ) := (x 0).sign * (x 2).sign

/-- Reduction of an integer quadruple modulo `N`. -/
def res (N : ℕ) (x : Fin 4 → ℤ) : Fin 4 → ZMod N := fun i => x i

/-- The integer quadruples with `x0*x1` and `x2*x3` positive and `x0*x1 + x2*x3 = n`. -/
def tiles (n : ℕ) : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n).filter
    fun x => 0 < x 0 * x 1 ∧ 0 < x 2 * x 3 ∧ x 0 * x 1 + x 2 * x 3 = n

theorem mem_tiles {x : Fin 4 → ℤ} {n} :
    x ∈ tiles n ↔ 0 < x 0 * x 1 ∧ 0 < x 2 * x 3 ∧ x 0 * x 1 + x 2 * x 3 = n := by
  simp only [tiles, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, ← abs_le]
  refine and_iff_right_of_imp ?_
  rintro ⟨ha, hb, he⟩ i
  have aux {m z : ℤ} (hm : 0 < m) (hd : z ∣ m) (hle : m ≤ n) : |z| ≤ n :=
    le_trans (Int.le_of_dvd hm (by rcases abs_choice z with h | h <;> simp [h, hd])) hle
  fin_cases i
  · exact aux ha (dvd_mul_right ..) (by omega)
  · exact aux ha (dvd_mul_left ..) (by omega)
  · exact aux hb (dvd_mul_right ..) (by omega)
  · exact aux hb (dvd_mul_left ..) (by omega)

end OAI.NumberTheory.RankCircuits.XL.Classic
