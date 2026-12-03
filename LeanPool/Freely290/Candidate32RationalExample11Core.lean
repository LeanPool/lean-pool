/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.RationalThreeSquaresTailCertificate

/-! # Candidate 32 rational example 11 core

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section

namespace Freely290

/-- The integral matrix for the candidate 32 rational example 11 computation. -/
def candidate32RationalExample11Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -4], ![0, 2, -1, -3], ![0, 0, 5, 2], ![0, 0, 0, 13]]

/-- The candidate 32 rational example 11 changes data used in the quadratic-form certificates. -/
def candidate32RationalExample11Changes (i : Fin 27) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![-24, -12, -12, -12], ![0, 8, -16, -16], ![0, 2, 2, -46], ![0, -6, -6, -6]],
          ![![-12, -24, -12, 12], ![8, 0, -16, 16], ![2, 0, 2, 46], ![-6, 0, -6, 6]],
          ![![-12, 12, -24, -12], ![8, 16, 0, -16], ![2, -2, 0, -46], ![-6, 6, 0, -6]],
          ![![-24, -12, 12, -12], ![0, 8, 16, -16], ![0, 2, -2, -46], ![0, -6, 6, -6]],
          ![![-12, -24, 12, 12], ![8, 0, 16, 16], ![2, 0, -2, 46], ![-6, 0, 6, 6]],
          ![![-12, -12, -24, -12], ![8, -16, 0, -16], ![2, 2, 0, -46], ![-6, -6, 0, -6]],
          ![![-24, -4, -8, -64], ![0, -8, -16, 16], ![0, -10, 4, 8], ![0, -2, -4, -32]],
          ![![-24, -8, -4, -64], ![0, -16, -8, 16], ![0, 4, -10, 8], ![0, -4, -2, -32]],
          ![![-24, -12, -12, 12], ![0, -12, 0, -60], ![0, 6, -6, -30], ![0, -6, -6, 6]],
          ![![-4, -24, -8, -64], ![-8, 0, -16, 16], ![-10, 0, 4, 8], ![-2, 0, -4, -32]],
          ![![-4, 8, -24, 64], ![-8, 16, 0, -16], ![-10, -4, 0, -8], ![-2, 4, 0, 32]],
          ![![-12, -12, -24, 12], ![-12, 0, 0, -60], ![6, -6, 0, -30], ![-6, -6, 0, 6]],
          ![![-8, -24, 4, -64], ![-16, 0, 8, 16], ![4, 0, 10, 8], ![-4, 0, 2, -32]],
          ![![-8, -4, -24, 64], ![-16, -8, 0, -16], ![4, -10, 0, -8], ![-4, -2, 0, 32]],
          ![![-12, -24, -12, -12], ![0, 0, -12, 60], ![-6, 0, 6, 30], ![-6, 0, -6, -6]],
          ![![-24, -12, 12, 12], ![0, 8, 16, 16], ![0, 2, -2, 46], ![0, -6, 6, 6]],
          ![![-24, -12, -12, 12], ![0, 8, -16, 16], ![0, 2, 2, 46], ![0, -6, -6, 6]],
          ![![-24, -4, 8, -64], ![0, -8, 16, 16], ![0, -10, -4, 8], ![0, -2, 4, -32]],
          ![![-24, -8, 4, 64], ![0, -16, 8, -16], ![0, 4, 10, -8], ![0, -4, 2, 32]],
          ![![-12, -24, -12, 12], ![0, 0, -12, -60], ![-6, 0, 6, -30], ![-6, 0, -6, 6]],
          ![![-24, -12, -12, -12], ![0, -12, 0, 60], ![0, 6, -6, 30], ![0, -6, -6, -6]],
          ![![-4, -24, 8, -64], ![-8, 0, 16, 16], ![-10, 0, -4, 8], ![-2, 0, 4, -32]],
          ![![-12, -12, -24, -12], ![-12, 0, 0, 60], ![6, -6, 0, 30], ![-6, -6, 0, -6]],
          ![![-8, -24, -4, -64], ![-16, 0, -8, 16], ![4, 0, -10, 8], ![-4, 0, -2, -32]],
          ![![-8, -4, -24, -64], ![-16, -8, 0, 16], ![4, -10, 0, 8], ![-4, -2, 0, -32]],
          ![![-12, -12, -24, 12], ![8, -16, 0, 16], ![2, 2, 0, 46], ![-6, -6, 0, 6]],
          ![![-12, 12, -24, 12], ![8, 16, 0, 16], ![2, -2, 0, 46], ![-6, 6, 0, 6]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    i.val 0

theorem candidate32RationalExample11Changes_checked :
    ∀ i : Fin 27,
      scaledMatrixTransferCheck candidate32RationalExample11Matrix
          (threeSquaresPlusMatrix 19) (candidate32RationalExample11Changes i) 24 =
        true :=
  by decide +kernel

/-- The candidate 32 rational example 11 good data used in the quadratic-form certificates. -/
def candidate32RationalExample11Good (w : Fin 7) (t : ℤ) : Bool :=
  decide
    ((w.val, t % 24) ∈
      ([(0, 1), (0, 3), (0, 6), (0, 9), (0, 17), (0, 19), (0, 21), (0, 22), (1, 5),
          (1, 13), (2, 2), (2, 15), (2, 18), (2, 23), (4, 11), (4, 14), (6, 7), (6, 10)] :
        List (ℕ × ℤ)))

theorem candidate32RationalExample11Good_periodic (w : Fin 7) (t : ℤ) :
    candidate32RationalExample11Good w (t % 24) = candidate32RationalExample11Good w t :=
  by simp only [candidate32RationalExample11Good, Int.emod_emod]

/-- The finite residue data for candidate 32 rational example 11. -/
def candidate32RationalExample11Rows (r : Fin 24) : Fin 7 :=
  (#[0, 0, 2, 0, 0, 1, 0, 6, 0, 0, 6, 4, 0, 1, 4, 2, 0, 0, 2, 0, 0, 0, 0, 2] :
        Array (Fin 7)).getD
    r.val 0

theorem candidate32RationalExample11Rows_checked :
    rationalThreeSquaresTailRowCheck 19 684 candidate32RationalExample11Rows
        candidate32RationalExample11Good =
      true :=
  by decide +kernel

end Freely290
