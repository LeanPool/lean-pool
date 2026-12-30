/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32CompactAuxiliary2562Core

/-! # Candidate 32 compact auxiliary 2562 signatures

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

/-- The candidate 32 compact auxiliary 2562 sigs data used in the quadratic-form certificates. -/
def candidate32CompactAuxiliary2562Sigs : Fin 2 → ℕ × ℕ × ℕ :=
  ![(0, 0, 0), (0, 0, 1)]
/-- The candidate 32 compact auxiliary 2562 sig index part 0 entry in the finite verification table.
-/
def candidate32CompactAuxiliary2562SigIndexPart0 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 1 entry in the finite verification table.
-/
def candidate32CompactAuxiliary2562SigIndexPart1 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 1, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 2 entry in the finite verification table.
-/
def candidate32CompactAuxiliary2562SigIndexPart2 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 3 entry in the finite verification table.
-/
def candidate32CompactAuxiliary2562SigIndexPart3 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 4 entry in the finite verification table.
-/
def candidate32CompactAuxiliary2562SigIndexPart4 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 5 entry in the finite verification table.
-/
def candidate32CompactAuxiliary2562SigIndexPart5 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 6 entry in the finite verification table.
-/
def candidate32CompactAuxiliary2562SigIndexPart6 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 7 entry in the finite verification table.
-/
def candidate32CompactAuxiliary2562SigIndexPart7 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 8 entry in the finite verification table.
-/
def candidate32CompactAuxiliary2562SigIndexPart8 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 9 entry in the finite verification table.
-/
def candidate32CompactAuxiliary2562SigIndexPart9 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 10 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart10 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 11 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart11 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 12 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart12 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 13 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart13 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 14 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart14 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 15 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart15 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 16 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart16 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 17 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart17 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 18 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart18 : Array ℕ :=
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 19 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart19 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 20 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart20 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 21 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart21 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1]
/-- The candidate 32 compact auxiliary 2562 sig index part 22 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart22 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 23 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart23 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 24 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart24 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 25 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart25 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 26 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart26 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 27 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart27 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 28 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart28 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 29 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart29 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 30 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart30 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 31 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart31 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 32 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart32 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 33 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart33 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 34 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart34 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 35 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart35 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 36 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart36 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 37 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart37 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 38 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart38 : Array ℕ :=
  #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 39 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart39 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 2562 sig index part 40 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary2562SigIndexPart40 : Array ℕ :=
  #[0, 0]

/-- The candidate 32 compact auxiliary 2562 sig index data used in the quadratic-form certificates.
-/
def candidate32CompactAuxiliary2562SigIndex (j : ℕ) : ℕ :=
  let part :=
    match j / 64 with
    | 0 => candidate32CompactAuxiliary2562SigIndexPart0
    | 1 => candidate32CompactAuxiliary2562SigIndexPart1
    | 2 => candidate32CompactAuxiliary2562SigIndexPart2
    | 3 => candidate32CompactAuxiliary2562SigIndexPart3
    | 4 => candidate32CompactAuxiliary2562SigIndexPart4
    | 5 => candidate32CompactAuxiliary2562SigIndexPart5
    | 6 => candidate32CompactAuxiliary2562SigIndexPart6
    | 7 => candidate32CompactAuxiliary2562SigIndexPart7
    | 8 => candidate32CompactAuxiliary2562SigIndexPart8
    | 9 => candidate32CompactAuxiliary2562SigIndexPart9
    | 10 => candidate32CompactAuxiliary2562SigIndexPart10
    | 11 => candidate32CompactAuxiliary2562SigIndexPart11
    | 12 => candidate32CompactAuxiliary2562SigIndexPart12
    | 13 => candidate32CompactAuxiliary2562SigIndexPart13
    | 14 => candidate32CompactAuxiliary2562SigIndexPart14
    | 15 => candidate32CompactAuxiliary2562SigIndexPart15
    | 16 => candidate32CompactAuxiliary2562SigIndexPart16
    | 17 => candidate32CompactAuxiliary2562SigIndexPart17
    | 18 => candidate32CompactAuxiliary2562SigIndexPart18
    | 19 => candidate32CompactAuxiliary2562SigIndexPart19
    | 20 => candidate32CompactAuxiliary2562SigIndexPart20
    | 21 => candidate32CompactAuxiliary2562SigIndexPart21
    | 22 => candidate32CompactAuxiliary2562SigIndexPart22
    | 23 => candidate32CompactAuxiliary2562SigIndexPart23
    | 24 => candidate32CompactAuxiliary2562SigIndexPart24
    | 25 => candidate32CompactAuxiliary2562SigIndexPart25
    | 26 => candidate32CompactAuxiliary2562SigIndexPart26
    | 27 => candidate32CompactAuxiliary2562SigIndexPart27
    | 28 => candidate32CompactAuxiliary2562SigIndexPart28
    | 29 => candidate32CompactAuxiliary2562SigIndexPart29
    | 30 => candidate32CompactAuxiliary2562SigIndexPart30
    | 31 => candidate32CompactAuxiliary2562SigIndexPart31
    | 32 => candidate32CompactAuxiliary2562SigIndexPart32
    | 33 => candidate32CompactAuxiliary2562SigIndexPart33
    | 34 => candidate32CompactAuxiliary2562SigIndexPart34
    | 35 => candidate32CompactAuxiliary2562SigIndexPart35
    | 36 => candidate32CompactAuxiliary2562SigIndexPart36
    | 37 => candidate32CompactAuxiliary2562SigIndexPart37
    | 38 => candidate32CompactAuxiliary2562SigIndexPart38
    | 39 => candidate32CompactAuxiliary2562SigIndexPart39
    | 40 => candidate32CompactAuxiliary2562SigIndexPart40
    | _ => #[]
  part.getD (j % 64) 0

/-- The candidate 32 compact auxiliary 2562 sig data used in the quadratic-form certificates. -/
def candidate32CompactAuxiliary2562Sig (r : Fin 2562) : Fin 2 :=
  ⟨candidate32CompactAuxiliary2562SigIndex r.val % 2, Nat.mod_lt _ (by decide)⟩

theorem candidate32CompactAuxiliary2562Matches :
    ∀ r : Fin 2562,
      ([0, 42, 126, 147, 168, 210, 231, 357, 378, 441, 483, 504, 546, 588, 609, 630, 651,
                  672, 693, 735, 777, 798, 840, 903, 924, 1050, 1071, 1113, 1134, 1155,
                  1239] :
                List ℕ).contains
            (r.val % 1281) =
          true →
        (candidate32CompactAuxiliary2562Q6Code (r.val % 6),
            candidate32CompactAuxiliary2562Q7Code (r.val % 7),
            candidate32CompactAuxiliary2562Q61Code (r.val % 61)) =
          candidate32CompactAuxiliary2562Sigs (candidate32CompactAuxiliary2562Sig r) :=
  forall_fin_of_balanced_decide 12 (by decide) (by decide +kernel)

end Freely290
