/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta336Definitions

/-! # Generated candidate 22 delta 336 initial 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The candidate 22 delta 336 block 000 entry in the finite verification table. -/
def candidate22Delta336Block000 : Fin 32 → (Fin 4 → ℤ) := fun r ↦
  (#[![0, 0, 0, 0], ![-1, 0, 0, 0], ![0, -1, 0, 0], ![-1, -1, 0, 0], ![-1, -1, -1, 0],
          ![-2, -1, -1, 0], ![-2, -1, 0, 0], ![0, 0, 0, 1], ![-1, -2, -1, 0],
          ![-2, -2, -1, 0], ![0, 3, 0, 1], ![-3, -1, 0, 0], ![-3, -2, -1, 0],
          ![-4, -1, -1, 0], ![-2, -1, -2, 0], ![-3, -1, -2, 0], ![-2, -2, -2, 0],
          ![-3, -2, -2, 0], ![-4, -1, -2, 0], ![-1, -3, 0, 0], ![-4, -2, -2, 0],
          ![-3, -1, -1, 1], ![-2, -3, -2, 0], ![-3, -3, -2, 0], ![-5, -2, -1, 0],
          ![-5, -2, -2, 0], ![-4, -3, -2, 0], ![-3, -3, 0, 0], ![-1, -4, -1, 0],
          ![-2, -4, -1, 0], ![-6, -1, -2, 0], ![-5, -3, -2, 0]] :
        Array (Fin 4 → ℤ)).getD
    r.val 0

theorem candidate22Delta336Block000_checked :
    ∀ r : Fin 32,
      32 * 0 + r.val ≤ 63 →
        matrixValue candidate22Delta336Matrix (candidate22Delta336Block000 r) =
          (32 * 0 + r.val : ℕ) :=
  by decide +kernel

theorem candidate22Delta336Block000_represents (r : Fin 32) (hr : 32 * 0 + r.val ≤ 63) :
    Represents candidate22Delta336Matrix.toQuadraticForm' (32 * 0 + r.val) :=
  ⟨candidate22Delta336Block000 r,
    (matrixValue_eq_form _ _).symm.trans (candidate22Delta336Block000_checked r hr)⟩

/-- The candidate 22 delta 336 block 001 entry in the finite verification table. -/
def candidate22Delta336Block001 : Fin 32 → (Fin 4 → ℤ) := fun r ↦
  (#[![-3, -2, -3, 0], ![-4, -2, -3, 0], ![-4, -3, 0, 0], ![-2, -2, -2, 1],
          ![-3, -3, -3, 0], ![-4, -3, -3, 0], ![-6, -3, -2, 0], ![-7, -1, -2, 0],
          ![-5, -3, -3, 0], ![-6, -2, -3, 0], ![-6, 1, -2, 1], ![-5, -3, 0, 0],
          ![-3, -4, -3, 0], ![-4, -4, -3, 0], ![-2, -5, -2, 0], ![-3, -5, -2, 0],
          ![-5, -4, -3, 0], ![-7, 0, 0, 0], ![-4, -5, -2, 0], ![-1, -5, 0, 0],
          ![-7, -3, -3, 0], ![-6, -4, -3, 0], ![-2, -5, 0, 0], ![-5, -5, -2, 0],
          ![-4, -2, -4, 0], ![-5, -2, -4, 0], ![-4, -3, -4, 0], ![-5, -3, -4, 0],
          ![-6, -2, -4, 0], ![-8, -3, -3, 0], ![-6, -3, -4, 0], ![-9, -1, -2, 0]] :
        Array (Fin 4 → ℤ)).getD
    r.val 0

theorem candidate22Delta336Block001_checked :
    ∀ r : Fin 32,
      32 * 1 + r.val ≤ 63 →
        matrixValue candidate22Delta336Matrix (candidate22Delta336Block001 r) =
          (32 * 1 + r.val : ℕ) :=
  by decide +kernel

theorem candidate22Delta336Block001_represents (r : Fin 32) (hr : 32 * 1 + r.val ≤ 63) :
    Represents candidate22Delta336Matrix.toQuadraticForm' (32 * 1 + r.val) :=
  ⟨candidate22Delta336Block001 r,
    (matrixValue_eq_form _ _).symm.trans (candidate22Delta336Block001_checked r hr)⟩

end Freely290
