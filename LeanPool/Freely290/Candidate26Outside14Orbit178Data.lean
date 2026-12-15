/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SplitPrimeOrthogonalTail
public import LeanPool.Freely290.SparseNaturalShiftInitial
public import LeanPool.Freely290.Candidate26OrdinaryD3Periodic
public import LeanPool.Freely290.Candidate26OrdinaryD7Periodic

/-! # Candidate 26 outside 14 orbit 178 data

Finite checks and representation data for escalation candidate 26.
-/


@[expose] public section
namespace Freely290

/-- The candidate 26 outside 14 orbit 178 criterion entry in the finite verification table. -/
def candidate26Outside14Orbit178Criterion :
    PeriodicTernaryRepresentation candidate26FullSeedMatrix :=
  (splitPrimePeriodicUnion candidate26OrdinaryD3Periodic candidate26OrdinaryD7Periodic 336
    (by decide) (by decide) (by decide))

/-- The packed integer data used for candidate 26 outside 14 orbit 178 shift words. -/
def candidate26Outside14Orbit178ShiftWords : Array ℕ :=
  #[2148017152, 545259524, 262656, 4718722, 537004032, 136577088, 2147484800, 67239968,
    134251072, 34078720, 32]

/-- The candidate 26 outside 14 orbit 178 shift entry in the finite verification table. -/
def candidate26Outside14Orbit178Shift (r : Fin 336) : ℕ :=
  ((candidate26Outside14Orbit178ShiftWords.getD (r.val / 32) 0) >>> (1 * (r.val % 32))) %
    2

/-- The candidate 26 outside 14 orbit 178 row entry in the finite verification table. -/
def candidate26Outside14Orbit178Row (r : Fin 336) : Prop :=
  r.val % 16 ≠ 14 →
    Squarefree (Nat.gcd r.val 336) →
      2176 * (candidate26Outside14Orbit178Shift r) ^ 2 ≤ 2176 ∧
        candidate26Outside14Orbit178Criterion.good
            ((((r.val : ℤ) -
                  ((2176 * (candidate26Outside14Orbit178Shift r) ^ 2 : ℕ) : ℤ)) %
                336).toNat) =
          true

instance (r : Fin 336) : Decidable (candidate26Outside14Orbit178Row r) := by
  unfold candidate26Outside14Orbit178Row; infer_instance

end Freely290
