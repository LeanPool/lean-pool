/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.ReducedTernary

/-! # Candidate 32 det 140 core

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section

namespace Freely290

open scoped Matrix

/-- The finite indices used in the candidate 32 det 140 table. -/
def candidate32Det140Code : Fin 46 → Fin 6 → ℤ :=
  ![![2, 10, 10, -1, -1, -4], ![2, 10, 10, -1, -1, 5], ![2, 4, 20, -1, 0, 0],
    ![2, 10, 10, -1, 1, -5], ![2, 10, 10, -1, 1, 4], ![2, 2, 36, 0, -1, -1],
    ![2, 2, 36, 0, -1, 1], ![2, 4, 18, 0, -1, 0], ![2, 2, 36, 0, 1, -1],
    ![2, 2, 36, 0, 1, 1], ![2, 4, 18, 0, 1, 0], ![2, 10, 10, 1, -1, -5],
    ![2, 10, 10, 1, -1, 4], ![2, 4, 20, 1, 0, 0], ![2, 10, 10, 1, 1, -4],
    ![2, 10, 10, 1, 1, 5], ![4, 6, 8, -2, -2, 1], ![4, 4, 12, -2, -1, 0],
    ![4, 4, 12, -2, -1, 1], ![4, 4, 12, -2, 0, -1], ![4, 4, 12, -2, 0, 1],
    ![4, 4, 12, -2, 1, -1], ![4, 4, 12, -2, 1, 0], ![4, 6, 8, -2, 2, -1],
    ![4, 4, 10, -1, -1, -1], ![4, 4, 10, -1, 1, 1], ![4, 4, 10, 0, -2, -1],
    ![4, 4, 10, 0, -2, 1], ![4, 4, 10, 0, -1, -2], ![4, 4, 10, 0, -1, 2],
    ![4, 6, 6, 0, 0, -1], ![4, 6, 6, 0, 0, 1], ![4, 4, 10, 0, 1, -2],
    ![4, 4, 10, 0, 1, 2], ![4, 4, 10, 0, 2, -1], ![4, 4, 10, 0, 2, 1],
    ![4, 4, 10, 1, -1, 1], ![4, 4, 10, 1, 1, -1], ![4, 6, 8, 2, -2, -1],
    ![4, 4, 12, 2, -1, -1], ![4, 4, 12, 2, -1, 0], ![4, 4, 12, 2, 0, -1],
    ![4, 4, 12, 2, 0, 1], ![4, 4, 12, 2, 1, 0], ![4, 4, 12, 2, 1, 1], ![4, 6, 8, 2, 2, 1]]

/-- The candidate 32 det 140 classes data used in the quadratic-form certificates. -/
def candidate32Det140Classes : Fin 9 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![integralTernaryMatrix 2 10 10 (-1) (-1) (-4), integralTernaryMatrix 2 4 20 (-1) 0 0,
    integralTernaryMatrix 2 2 36 0 (-1) (-1), integralTernaryMatrix 2 4 18 0 (-1) 0,
    integralTernaryMatrix 4 6 8 (-2) (-2) 1, integralTernaryMatrix 4 4 12 (-2) (-1) 0,
    integralTernaryMatrix 4 4 10 (-1) (-1) (-1), integralTernaryMatrix 4 4 10 0 (-2) (-1),
    integralTernaryMatrix 4 6 6 0 0 (-1)]

/-- The candidate 32 det 140 index data used in the quadratic-form certificates. -/
def candidate32Det140Index : Fin 46 → Fin 9 :=
  ![0, 0, 1, 0, 0, 2, 2, 3, 2, 2, 3, 0, 0, 1, 0, 0, 4, 5, 5, 5, 5, 5, 5, 4, 6, 6, 7, 7, 7,
    7, 8, 8, 7, 7, 7, 7, 6, 6, 4, 5, 5, 5, 5, 5, 5, 4]

/-- The integral matrix for the candidate 32 det 140 change computation. -/
def candidate32Det140Change : Fin 46 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![![-1, 0, 1], ![0, -1, 0], ![0, 0, 1]],
    ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![![1, 0, -1], ![0, 1, 0], ![0, 0, 1]],
    ![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]], ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
    ![![1, 0, 0], ![0, 1, -1], ![0, 0, 1]], ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
    ![![-1, 0, 0], ![0, -1, 1], ![0, 0, 1]], ![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]],
    ![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]], ![![-1, 0, 1], ![0, 0, -1], ![0, -1, 0]],
    ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]], ![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]],
    ![![-1, 0, 0], ![0, 0, 1], ![0, 1, 0]], ![![1, 0, -1], ![0, 0, 1], ![0, -1, 0]],
    ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
    ![![-1, 1, 0], ![0, 1, 0], ![0, 0, -1]], ![![1, -1, 0], ![1, 0, 0], ![0, 0, 1]],
    ![![-1, 1, 0], ![-1, 0, 0], ![0, 0, 1]], ![![1, -1, 0], ![0, -1, 0], ![0, 0, -1]],
    ![![1, 0, 0], ![1, -1, 0], ![0, 0, -1]], ![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]],
    ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]],
    ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![![-1, 0, 1], ![0, -1, 0], ![0, 0, 1]],
    ![![0, -1, 0], ![-1, 0, 0], ![0, 0, -1]], ![![0, -1, 0], ![-1, 0, 1], ![0, 0, -1]],
    ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]],
    ![![0, 1, 0], ![1, 0, -1], ![0, 0, -1]], ![![0, 1, 0], ![1, 0, 0], ![0, 0, -1]],
    ![![1, 0, -1], ![0, 1, 0], ![0, 0, 1]], ![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]],
    ![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]], ![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]],
    ![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]], ![![1, -1, 0], ![0, 1, 0], ![0, 0, 1]],
    ![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]], ![![1, -1, 0], ![-1, 0, 0], ![0, 0, -1]],
    ![![-1, 1, 0], ![1, 0, 0], ![0, 0, -1]], ![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]],
    ![![-1, 1, 0], ![0, -1, 0], ![0, 0, 1]], ![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]]]

theorem candidate32Det140Checked :
    ∀ i : Fin 46,
      (candidate32Det140Change i).det = 1 ∧
        (candidate32Det140Change i)ᵀ *
              reducedTernaryFromCoefficients (candidate32Det140Code i) *
            candidate32Det140Change i =
          candidate32Det140Classes (candidate32Det140Index i) :=
  by decide +kernel

/-- The candidate 32 det 140 last data used in the quadratic-form certificates. -/
def candidate32Det140Last (a b r s t : ℤ) :=
  (((a * 140 + (a * t - r * s) ^ 2) / (a * b - r ^ 2) + s ^ 2) / a)

/-- The candidate 32 det 140 occurs data used in the quadratic-form certificates. -/
def candidate32Det140Occurs (a b c r s t : ℤ) : Bool :=
  decide
    (a ≤ b ∧
      b % 2 = 0 ∧
        c % 2 = 0 ∧
          2 * |r| ≤ a ∧
            2 * |s| ≤ a ∧
              2 * |a * t - r * s| ≤ a * b - r ^ 2 ∧
                a * b - r ^ 2 ≤ a * c - s ^ 2 ∧
                  (a * b - r ^ 2) * (a * c - s ^ 2) - (a * t - r * s) ^ 2 = a * 140 ∧
                    3 * (a * b - r ^ 2) ^ 2 ≤ 4 * a * 140)

/-- The proposition expressing candidate 32 det 140 group for the 290 theorem. -/
def candidate32Det140Group (i : Fin 3) (j : Fin 7) : Prop :=
  ∀ (l : Fin 7) (v : Fin 22) (h : Fin 25),
    let a := 2 * ((i.val : ℤ) + 1);
    let b := (v.val : ℤ);
    let r := (j.val : ℤ) - 3;
    let s := (l.val : ℤ) - 3;
    let t := (h.val : ℤ) - 12
    let c := candidate32Det140Last a b r s t
    candidate32Det140Occurs a b c r s t = true →
      ∃ k : Fin 46, (![a, b, c, r, s, t] : Fin 6 → ℤ) = candidate32Det140Code k

instance (i : Fin 3) (j : Fin 7) : Decidable (candidate32Det140Group i j) :=
  by
  unfold candidate32Det140Group
  infer_instance

end Freely290
