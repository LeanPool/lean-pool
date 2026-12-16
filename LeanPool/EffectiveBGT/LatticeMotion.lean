/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.QuasipolyGlobalStatement
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.GroupTheory.OrderOfElement

/-! The integer lattice with coordinate permutations, as in
Eberhard's example for nonabelian Freiman–Ruzsa (arXiv:1511.06758).
The nilpotent obstruction below will only need integer differences. -/

@[expose] public noncomputable section
namespace BGT.Lattice
open Equiv Finset
open scoped Pointwise commutatorElement

/-- A permutation of the coordinate axes followed by a lattice translation. -/
structure Motion (n : ℕ) where
  /-- The permutation part of a lattice motion. -/
  rot : Perm (Fin n)
  /-- The translation vector of a lattice motion. -/
  vec : Fin n → ℤ
  deriving DecidableEq

variable {n : ℕ}

@[ext] theorem Motion.ext {x y : Motion n} (r : x.rot = y.rot) (v : ∀ i, x.vec i = y.vec i) :
    x = y := by
  cases x
  cases y
  simp only [Motion.mk.injEq]
  exact ⟨r, funext v⟩

instance : Group (Motion n) where
  one := ⟨1, fun _ => 0⟩
  mul x y := ⟨x.rot * y.rot, fun i => x.vec i + y.vec (x.rot.symm i)⟩
  inv x := ⟨x.rot⁻¹, fun i => -x.vec (x.rot i)⟩
  one_mul x := Motion.ext (one_mul _) (fun _ => zero_add _)
  mul_one x := Motion.ext (mul_one _) (fun _ => add_zero _)
  mul_assoc x y z := Motion.ext (mul_assoc _ _ _) (fun _ => add_assoc _ _ _)
  inv_mul_cancel x := Motion.ext (inv_mul_cancel _) (fun _ => neg_add_cancel _)

/-- The lattice motion with specified translation vector and trivial permutation. -/
def trans (v : Fin n → ℤ) : Motion n := ⟨1, v⟩
/-- The lattice motion with specified permutation and zero translation. -/
def perm (p : Perm (Fin n)) : Motion n := ⟨p, fun _ => 0⟩

@[simp] theorem rot_one : (1 : Motion n).rot = 1 := rfl
@[simp] theorem rot_mul (a b : Motion n) : (a * b).rot = a.rot * b.rot := rfl
@[simp] theorem rot_inv (a : Motion n) : a⁻¹.rot = a.rot⁻¹ := rfl
@[simp] theorem vec_one (i : Fin n) : (1 : Motion n).vec i = 0 := rfl
@[simp] theorem vec_mul (a b : Motion n) (i : Fin n) :
    (a * b).vec i = a.vec i + b.vec (a.rot.symm i) := rfl
@[simp] theorem vec_inv (a : Motion n) (i : Fin n) : a⁻¹.vec i = -a.vec (a.rot i) := rfl
@[simp] theorem rot_trans (v : Fin n → ℤ) : (trans v).rot = 1 := rfl
@[simp] theorem vec_trans (v : Fin n → ℤ) : (trans v).vec = v := rfl
@[simp] theorem rot_perm (p : Perm (Fin n)) : (perm p).rot = p := rfl
@[simp] theorem vec_perm (p : Perm (Fin n)) (i : Fin n) : (perm p).vec i = 0 := rfl

theorem trans_mul (v w : Fin n → ℤ) : trans v * trans w = trans (v + w) := by
  ext <;> simp [Equiv.Perm.one_def]

theorem trans_inv (v : Fin n → ℤ) : (trans v)⁻¹ = trans (-v) := by
  ext <;> simp

theorem trans_pow (v : Fin n → ℤ) (m : ℕ) (i : Fin n) :
    ((trans v) ^ m).vec i = (m : ℤ) * v i := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', vec_mul, rot_trans, show (1 : Perm (Fin n)).symm i = i by rfl, ih]
                 simp [add_mul, add_comm]

/-- The difference between a permuted lattice vector and the original vector. -/
def diff (p : Perm (Fin n)) (v : Fin n → ℤ) := fun i => v (p.symm i) - v i

theorem comm_trans (a : Motion n) (v : Fin n → ℤ) :
    ⁅a, trans v⁆ = trans (diff a.rot v) := by
  rw [commutatorElement_def]
  ext <;> simp [diff, sub_eq_add_neg, add_comm, add_left_comm]

end BGT.Lattice
