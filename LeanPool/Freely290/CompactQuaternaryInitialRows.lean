/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.ScaledPeriodicResidueInitialRows

/-! A direct ten-coefficient evaluator for the existing initial-row proposition.
The conversion to the matrix evaluator is proved once by polynomial identity. -/

@[expose] public section
namespace Freely290

/-- The data and indices for compact quaternary vector. -/
structure CompactQuaternaryVector where
  /-- The x 0 used in this certificate. -/
  x0 : ℤ
  /-- The x 1 used in this certificate. -/
  x1 : ℤ
  /-- The x 2 used in this certificate. -/
  x2 : ℤ
  /-- The x 3 used in this certificate. -/
  x3 : ℤ

/-- The to fin data used in the quadratic-form certificates. -/
def CompactQuaternaryVector.toFin (x : CompactQuaternaryVector) : Fin 4 → ℤ :=
  ![x.x0, x.x1, x.x2, x.x3]

/-- The data and indices for compact quaternary coefficients. -/
structure CompactQuaternaryCoefficients where
  /-- The a 0 used in this certificate. -/
  a0 : ℤ
  /-- The a 1 used in this certificate. -/
  a1 : ℤ
  /-- The a 2 used in this certificate. -/
  a2 : ℤ
  /-- The a 3 used in this certificate. -/
  a3 : ℤ
  /-- The b 01 used in this certificate. -/
  b01 : ℤ
  /-- The b 02 used in this certificate. -/
  b02 : ℤ
  /-- The b 03 used in this certificate. -/
  b03 : ℤ
  /-- The b 12 used in this certificate. -/
  b12 : ℤ
  /-- The b 13 used in this certificate. -/
  b13 : ℤ
  /-- The b 23 used in this certificate. -/
  b23 : ℤ
  deriving DecidableEq

/-- The integer coefficients or test values used in compact quaternary coefficients. -/
def compactQuaternaryCoefficients (A : Matrix (Fin 4) (Fin 4) ℤ) :
    CompactQuaternaryCoefficients :=
  ⟨A 0 0, A 1 1, A 2 2, A 3 3, A 0 1 + A 1 0, A 0 2 + A 2 0,
    A 0 3 + A 3 0, A 1 2 + A 2 1, A 1 3 + A 3 1, A 2 3 + A 3 2⟩

/-- The compact quaternary value data used in the quadratic-form certificates. -/
def compactQuaternaryValue (C : CompactQuaternaryCoefficients)
    (x : CompactQuaternaryVector) : ℤ :=
  C.a0 * x.x0 ^ 2 + C.a1 * x.x1 ^ 2 + C.a2 * x.x2 ^ 2 + C.a3 * x.x3 ^ 2 +
    C.b01 * x.x0 * x.x1 + C.b02 * x.x0 * x.x2 + C.b03 * x.x0 * x.x3 +
    C.b12 * x.x1 * x.x2 + C.b13 * x.x1 * x.x3 + C.b23 * x.x2 * x.x3

theorem compactQuaternaryValue_eq_matrixValue (A : Matrix (Fin 4) (Fin 4) ℤ)
    (x : CompactQuaternaryVector) :
    compactQuaternaryValue (compactQuaternaryCoefficients A) x = matrixValue A x.toFin := by
  simp [compactQuaternaryValue, compactQuaternaryCoefficients, matrixValue,
    CompactQuaternaryVector.toFin, Fin.sum_univ_succ]
  ring

/-- The condition checked during replay of the compact quaternary initial row certificate. -/
def compactQuaternaryInitialRowCheck {period : ℕ}
    (C : CompactQuaternaryCoefficients) (scale bound b : ℕ)
    (row : Fin period) (w : Fin 32 → CompactQuaternaryVector) : Bool :=
  decide (∀ r : Fin 32,
    0 < period * (32 * b + r.val) + row.val →
    period * (32 * b + r.val) + row.val ≤ bound →
      compactQuaternaryValue C (w r) =
        (scale * (period * (32 * b + r.val) + row.val) : ℕ))

theorem scaledPeriodicResidueInitialRowCheck_of_compact {period : ℕ}
    (A : Matrix (Fin 4) (Fin 4) ℤ) (C : CompactQuaternaryCoefficients)
    (hc : compactQuaternaryCoefficients A = C) (scale bound b : ℕ)
    (row : Fin period) (w : Fin 32 → CompactQuaternaryVector)
    (h : compactQuaternaryInitialRowCheck C scale bound b row w = true) :
    scaledPeriodicResidueInitialRowCheck A scale bound b row
      (fun r ↦ (w r).toFin) = true := by
  unfold scaledPeriodicResidueInitialRowCheck
  apply decide_eq_true
  intro r hn hb
  unfold compactQuaternaryInitialRowCheck at h
  have hv := of_decide_eq_true h r hn hb
  rw [← hc, compactQuaternaryValue_eq_matrixValue] at hv
  exact hv

end Freely290
