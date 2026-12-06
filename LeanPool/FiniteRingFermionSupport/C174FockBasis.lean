/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteRingFermionSupport.C174Fock
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Data.Fintype.BigOperators

/-!
# Concrete basis facts for the finite CAR matrices
-/

@[expose] public section

namespace C174Fock

variable {N : ℕ}

theorem card_config (N : ℕ) : Fintype.card (Config N) = 2 ^ N := by
  rw [Fintype.card_pi_const Bool N, Fintype.card_bool]

theorem flip_ne (i : Fin N) (q : Config N) : flip i q ≠ q := by
  intro h
  have hi := congrFun h i
  cases hq : q i <;> simp [hq] at hi

@[simp] theorem ladder_diag_zero (i : Fin N) (b : Bool) (q : Config N) :
    ladder i b q q = 0 := by
  simp [ladder_apply, (flip_ne i q).symm]

@[simp] theorem trace_ladder (i : Fin N) (b : Bool) : Matrix.trace (ladder i b) = 0 := by
  simp [Matrix.trace, Matrix.diag_apply]

theorem ladder_smul_ne_scalar (i : Fin N) (b : Bool) (a : ℂ) (ha : a ≠ 0) (z : ℂ) :
    a • ladder i b ≠ z • (1 : Op N) := by
  intro h
  let q : Config N := fun _ => b
  have hentry := congrArg (fun M : Op N => M (flip i q) q) h
  change a * ladder i b (flip i q) q = z * (1 : Op N) (flip i q) q at hentry
  have hb : q i = b := rfl
  rw [Matrix.one_apply_ne (flip_ne i q), mul_zero, ladder_apply, ite_eq_left rfl,
    ite_eq_left hb] at hentry
  exact (mul_ne_zero ha (jwSign_ne_zero i q)) hentry

theorem ladder_ne_zero (i : Fin N) (b : Bool) : ladder i b ≠ 0 := by
  simpa using ladder_smul_ne_scalar i b 1 one_ne_zero 0

end C174Fock

end
