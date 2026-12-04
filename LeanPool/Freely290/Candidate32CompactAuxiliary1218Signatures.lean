/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32CompactAuxiliary1218Core

/-! # Candidate 32 compact auxiliary 1218 signatures

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

/-- The candidate 32 compact auxiliary 1218 sigs data used in the quadratic-form certificates. -/
def candidate32CompactAuxiliary1218Sigs : Fin 2 → ℕ × ℕ × ℕ :=
  ![(0, 0, 0), (0, 0, 1)]
/-- The candidate 32 compact auxiliary 1218 sig index part 0 entry in the finite verification table.
-/
def candidate32CompactAuxiliary1218SigIndexPart0 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1]
/-- The candidate 32 compact auxiliary 1218 sig index part 1 entry in the finite verification table.
-/
def candidate32CompactAuxiliary1218SigIndexPart1 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 1218 sig index part 2 entry in the finite verification table.
-/
def candidate32CompactAuxiliary1218SigIndexPart2 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 1218 sig index part 3 entry in the finite verification table.
-/
def candidate32CompactAuxiliary1218SigIndexPart3 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 0, 0, 0]
/-- The candidate 32 compact auxiliary 1218 sig index part 4 entry in the finite verification table.
-/
def candidate32CompactAuxiliary1218SigIndexPart4 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 1218 sig index part 5 entry in the finite verification table.
-/
def candidate32CompactAuxiliary1218SigIndexPart5 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 1218 sig index part 6 entry in the finite verification table.
-/
def candidate32CompactAuxiliary1218SigIndexPart6 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 1218 sig index part 7 entry in the finite verification table.
-/
def candidate32CompactAuxiliary1218SigIndexPart7 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 1218 sig index part 8 entry in the finite verification table.
-/
def candidate32CompactAuxiliary1218SigIndexPart8 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 1218 sig index part 9 entry in the finite verification table.
-/
def candidate32CompactAuxiliary1218SigIndexPart9 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 1218 sig index part 10 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary1218SigIndexPart10 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 1218 sig index part 11 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary1218SigIndexPart11 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 1218 sig index part 12 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary1218SigIndexPart12 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 1218 sig index part 13 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary1218SigIndexPart13 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 1218 sig index part 14 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary1218SigIndexPart14 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 1218 sig index part 15 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary1218SigIndexPart15 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 1218 sig index part 16 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary1218SigIndexPart16 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 1218 sig index part 17 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary1218SigIndexPart17 : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 1218 sig index part 18 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary1218SigIndexPart18 : Array ℕ :=
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]
/-- The candidate 32 compact auxiliary 1218 sig index part 19 entry in the finite verification
table.
-/
def candidate32CompactAuxiliary1218SigIndexPart19 : Array ℕ :=
  #[0, 0]

/-- The candidate 32 compact auxiliary 1218 sig index data used in the quadratic-form certificates.
-/
def candidate32CompactAuxiliary1218SigIndex (j : ℕ) : ℕ :=
  let part :=
    match j / 64 with
    | 0 => candidate32CompactAuxiliary1218SigIndexPart0
    | 1 => candidate32CompactAuxiliary1218SigIndexPart1
    | 2 => candidate32CompactAuxiliary1218SigIndexPart2
    | 3 => candidate32CompactAuxiliary1218SigIndexPart3
    | 4 => candidate32CompactAuxiliary1218SigIndexPart4
    | 5 => candidate32CompactAuxiliary1218SigIndexPart5
    | 6 => candidate32CompactAuxiliary1218SigIndexPart6
    | 7 => candidate32CompactAuxiliary1218SigIndexPart7
    | 8 => candidate32CompactAuxiliary1218SigIndexPart8
    | 9 => candidate32CompactAuxiliary1218SigIndexPart9
    | 10 => candidate32CompactAuxiliary1218SigIndexPart10
    | 11 => candidate32CompactAuxiliary1218SigIndexPart11
    | 12 => candidate32CompactAuxiliary1218SigIndexPart12
    | 13 => candidate32CompactAuxiliary1218SigIndexPart13
    | 14 => candidate32CompactAuxiliary1218SigIndexPart14
    | 15 => candidate32CompactAuxiliary1218SigIndexPart15
    | 16 => candidate32CompactAuxiliary1218SigIndexPart16
    | 17 => candidate32CompactAuxiliary1218SigIndexPart17
    | 18 => candidate32CompactAuxiliary1218SigIndexPart18
    | 19 => candidate32CompactAuxiliary1218SigIndexPart19
    | _ => #[]
  part.getD (j % 64) 0

/-- The candidate 32 compact auxiliary 1218 sig data used in the quadratic-form certificates. -/
def candidate32CompactAuxiliary1218Sig (r : Fin 1218) : Fin 2 :=
  ⟨candidate32CompactAuxiliary1218SigIndex r.val % 2, Nat.mod_lt _ (by decide)⟩

theorem candidate32CompactAuxiliary1218Matches :
    ∀ r : Fin 1218,
      ([0, 42, 63, 168, 210, 231, 252, 294, 315, 357, 378, 399, 441, 546, 567] :
                List ℕ).contains
            (r.val % 609) =
          true →
        (candidate32CompactAuxiliary1218Q6Code (r.val % 6),
            candidate32CompactAuxiliary1218Q7Code (r.val % 7),
            candidate32CompactAuxiliary1218Q29Code (r.val % 29)) =
          candidate32CompactAuxiliary1218Sigs (candidate32CompactAuxiliary1218Sig r) :=
  by decide +kernel

end Freely290
