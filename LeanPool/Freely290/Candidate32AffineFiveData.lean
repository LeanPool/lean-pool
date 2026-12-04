/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Core

/-! # Candidate 32 affine five data

Finite checks and representation data for escalation candidate 32.
-/



@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 32 affine five computation. -/
def candidate32AffineFiveMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 2, -1, -2], ![0, 0, 5, -1], ![0, 0, 0, 13]]

/-- The indexed forms or coordinate frames used in candidate 32 affine five frames. -/
def candidate32AffineFiveFrames (i : Fin 24) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![0, 0, 5, 0], ![2, 3, 0, -14], ![0, 0, 0, -50], ![-1, 1, 0, -3]],
          ![![0, 0, 5, 0], ![2, 3, 0, 14], ![0, 0, 0, 50], ![-1, 1, 0, 3]],
          ![![0, 5, 0, 0], ![2, 0, 3, -14], ![0, 0, 0, -50], ![-1, 0, 1, -3]],
          ![![0, 5, 0, 0], ![2, 0, 3, 14], ![0, 0, 0, 50], ![-1, 0, 1, 3]],
          ![![0, 5, 0, 0], ![2, 0, -3, -14], ![0, 0, 0, -50], ![-1, 0, -1, -3]],
          ![![0, 5, 0, 0], ![2, 0, -3, 14], ![0, 0, 0, 50], ![-1, 0, -1, 3]],
          ![![0, 0, 5, 0], ![2, -3, 0, -14], ![0, 0, 0, -50], ![-1, -1, 0, -3]],
          ![![0, 0, 5, 0], ![2, -3, 0, 14], ![0, 0, 0, 50], ![-1, -1, 0, 3]],
          ![![0, 0, 5, 0], ![3, 2, 0, -14], ![0, 0, 0, -50], ![1, -1, 0, -3]],
          ![![0, 0, 5, 0], ![3, 2, 0, 14], ![0, 0, 0, 50], ![1, -1, 0, 3]],
          ![![0, 5, 0, 0], ![3, 0, 2, -14], ![0, 0, 0, -50], ![1, 0, -1, -3]],
          ![![0, 5, 0, 0], ![3, 0, 2, 14], ![0, 0, 0, 50], ![1, 0, -1, 3]],
          ![![0, 5, 0, 0], ![3, 0, -2, -14], ![0, 0, 0, -50], ![1, 0, 1, -3]],
          ![![0, 5, 0, 0], ![3, 0, -2, 14], ![0, 0, 0, 50], ![1, 0, 1, 3]],
          ![![0, 0, 5, 0], ![3, -2, 0, -14], ![0, 0, 0, -50], ![1, 1, 0, -3]],
          ![![0, 0, 5, 0], ![3, -2, 0, 14], ![0, 0, 0, 50], ![1, 1, 0, 3]],
          ![![5, 0, 0, 0], ![0, 2, 3, -14], ![0, 0, 0, -50], ![0, -1, 1, -3]],
          ![![5, 0, 0, 0], ![0, 2, 3, 14], ![0, 0, 0, 50], ![0, -1, 1, 3]],
          ![![5, 0, 0, 0], ![0, 2, -3, -14], ![0, 0, 0, -50], ![0, -1, -1, -3]],
          ![![5, 0, 0, 0], ![0, 2, -3, 14], ![0, 0, 0, 50], ![0, -1, -1, 3]],
          ![![5, 0, 0, 0], ![0, 3, 2, -14], ![0, 0, 0, -50], ![0, 1, -1, -3]],
          ![![5, 0, 0, 0], ![0, 3, 2, 14], ![0, 0, 0, 50], ![0, 1, -1, 3]],
          ![![5, 0, 0, 0], ![0, 3, -2, -14], ![0, 0, 0, -50], ![0, 1, 1, -3]],
          ![![5, 0, 0, 0], ![0, 3, -2, 14], ![0, 0, 0, 50], ![0, 1, 1, 3]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    i.val 0

/-- The candidate 32 affine five good data used in the quadratic-form certificates. -/
def candidate32AffineFiveGood (w : Fin 11) (n : ℤ) : Bool :=
  if w = 0 then decide (n % 5 ≠ 0)
  else
    if w = 2 then decide (n % 5 = 3 ∨ n % 5 = 4)
    else if w = 6 then decide (n % 5 = 1 ∨ n % 5 = 2) else false

/-- The candidate 32 affine five lines data used in the quadratic-form certificates. -/
def candidate32AffineFiveLines (i : Fin 24) : Fin 4 → ℤ :=
  (#[![2, 3, 0, 1], ![2, 3, 0, 4], ![2, 0, 3, 1], ![2, 0, 3, 4], ![2, 0, 2, 1],
          ![2, 0, 2, 4], ![2, 2, 0, 1], ![2, 2, 0, 4], ![3, 2, 0, 1], ![3, 2, 0, 4],
          ![3, 0, 2, 1], ![3, 0, 2, 4], ![3, 0, 3, 1], ![3, 0, 3, 4], ![3, 3, 0, 1],
          ![3, 3, 0, 4], ![0, 2, 3, 1], ![0, 2, 3, 4], ![0, 2, 2, 1], ![0, 2, 2, 4],
          ![0, 3, 2, 1], ![0, 3, 2, 4], ![0, 3, 3, 1], ![0, 3, 3, 4]] :
        Array (Fin 4 → ℤ)).getD
    i.val 0

/-- The candidate 32 affine five line data used in the quadratic-form certificates. -/
def candidate32AffineFiveLine (i : Fin 24) (a b c h : ℤ) : ℤ :=
  candidate32AffineFiveLines i 0 * a + candidate32AffineFiveLines i 1 * b +
      candidate32AffineFiveLines i 2 * c +
    candidate32AffineFiveLines i 3 * h

/-- The candidate 32 affine five mult data used in the quadratic-form certificates. -/
def candidate32AffineFiveMult : Fin 4 → ℤ :=
  ![0, 1, 0, 2]

/-- The finite choice of a certified representation in the candidate 32 affine five selector table.
-/
def candidate32AffineFiveSelector (w : Fin 11) (a b c : Fin 5) : Fin 24 :=
  if w = 0 then
    (#[0, 0, 0, 0, 0, 2, 16, 0, 0, 18, 2, 0, 16, 18, 0, 2, 0, 18, 16, 0, 2, 18, 0, 0, 16,
            16, 2, 0, 0, 4, 0, 0, 0, 0, 0, 0, 2, 16, 18, 4, 0, 2, 18, 16, 4, 6, 2, 6, 6,
            4, 16, 0, 2, 4, 0, 0, 16, 2, 4, 18, 0, 0, 0, 0, 0, 6, 6, 2, 4, 6, 0, 18, 2, 4,
            16, 16, 0, 4, 2, 0, 0, 16, 4, 2, 18, 6, 6, 4, 2, 6, 0, 0, 0, 0, 0, 0, 18, 4,
            2, 16, 16, 4, 0, 0, 2, 6, 4, 6, 6, 2, 0, 4, 16, 18, 2, 0, 4, 18, 16, 2, 0, 0,
            0, 0, 0] :
          Array (Fin 24)).getD
      (25 * a.val + 5 * b.val + c.val) 0
  else
    if w = 2 then
      (#[0, 2, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1,
              0, 0, 1, 3, 0, 2, 4, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 6, 3, 0, 2, 4, 0, 0, 0,
              0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 5, 0, 0,
              0, 0, 0, 0, 4, 0, 0, 2, 0, 0, 1, 1, 0, 0, 0, 3, 5, 0, 0, 0, 0, 0, 0, 0, 0,
              0, 0, 0, 2, 0, 5, 3, 0, 0, 7, 0, 0, 7, 0, 1, 0, 0, 1, 2, 0, 5, 3, 0] :
            Array (Fin 24)).getD
        (25 * a.val + 5 * b.val + c.val) 0
    else
      if w = 6 then
        (#[0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                0, 0, 0, 0, 0, 4, 0, 0, 2, 0, 0, 5, 3, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0,
                0, 0, 0, 0, 0, 0, 7, 7, 0, 2, 5, 0, 0, 3, 2, 5, 0, 0, 3, 0, 0, 1, 1, 0, 1,
                0, 1, 1, 0, 0, 0, 0, 0, 0, 3, 2, 0, 0, 4, 3, 2, 0, 0, 4, 0, 0, 6, 6, 0, 0,
                0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 4, 0, 0, 3, 0, 0, 5] :
              Array (Fin 24)).getD
          (25 * a.val + 5 * b.val + c.val) 0
      else 0

end Freely290
