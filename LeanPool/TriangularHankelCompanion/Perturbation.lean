/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.TriangularHankelCompanion.Hankel
public import TauCeti.Algebra.LinearRecurrence.Basic
import Mathlib.Tactic.Ring

/-! # Hankel determinants of geometric perturbations -/

namespace LeanPool.TriangularHankelCompanion

public section

/-- The Mathlib recurrence with coefficients `-q` and `2` in increasing shift order. -/
@[expose] def transferRecurrence (q : Rat) : LinearRecurrence Rat :=
  ⟨2, ![-q, 2]⟩

/-- The explicit second-order recurrence is the solution equation of `transferRecurrence`. -/
theorem transferRecurrence_isSolution (q : Rat) (m : Nat → Rat) :
    (transferRecurrence q).IsSolution m ↔
      ∀ n, m (n + 2) = 2 * m (n + 1) - q * m n := by
  change (∀ n, m (n + 2) = ∑ i : Fin 2, ![-q, 2] i * m (n + i)) ↔ _
  simp only [Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.val_zero, Fin.val_one, Nat.add_zero, neg_mul, sub_eq_add_neg, add_comm]

/-- The characteristic polynomial evaluated at a proposed exponential rate. -/
theorem transferRecurrence_charPoly_eval (q rate : Rat) :
    (transferRecurrence q).charPoly.eval rate = rate ^ 2 - 2 * rate + q := by
  rw [transferRecurrence, LinearRecurrence.charPoly_mk_two]
  simp [sub_eq_add_neg]

/-- Adding a geometric sequence to a second-order solution gives a rank-one update of
the order-three Hankel block. The update multiplies the order-two determinant by the
mode's local amplitude and the square of the characteristic polynomial at its rate. -/
theorem hankel3_add_geometric {q : Rat} {m : Nat → Rat}
    (hrec : (transferRecurrence q).IsSolution m) (amplitude rate : Rat) (n : Nat) :
    hankel3 (fun k => m k + amplitude * rate ^ k) n =
      amplitude * rate ^ n * hankel2 m n * ((transferRecurrence q).charPoly.eval rate) ^ 2 := by
  have hstep := (transferRecurrence_isSolution q m).mp hrec
  have h₂ := hstep n
  have h₃ : m (n + 3) = 2 * m (n + 2) - q * m (n + 1) := hstep (n + 1)
  have h₄ : m (n + 4) = 2 * m (n + 3) - q * m (n + 2) := hstep (n + 2)
  rw [hankel3_apply, hankel2_apply, transferRecurrence_charPoly_eval]
  simp only [pow_add, pow_one, h₄, h₃, h₂]
  ring

/-- At offset zero, a nonzero added geometric mode is invisible to the order-three
determinant of a nondegenerate order-two block exactly at a characteristic root. -/
theorem hankel3_add_geometric_zero_iff {q : Rat} {m : Nat → Rat} {amplitude : Rat}
    (hrec : (transferRecurrence q).IsSolution m) (hblock : hankel2 m 0 ≠ 0)
    (hamplitude : amplitude ≠ 0) (rate : Rat) :
    hankel3 (fun k => m k + amplitude * rate ^ k) 0 = 0 ↔
      (transferRecurrence q).charPoly.eval rate = 0 := by
  rw [hankel3_add_geometric hrec]
  simp [hblock, hamplitude]

end

end LeanPool.TriangularHankelCompanion
