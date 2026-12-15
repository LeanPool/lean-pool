/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GeneratedCandidate12RegularRationalExample01Residues
public import LeanPool.Freely290.GeneratedCandidate12RegularRationalExample01Initial

/-! # Candidate 12 regular rational example 01 certificate

Finite checks and representation data for escalation candidate 12.
-/


@[expose] public section

namespace Freely290

/-- The candidate 12 regular rational example 01 initial group 00 data used in the quadratic-form
certificates.
-/
def candidate12RegularRationalExample01InitialGroup00 : Fin 1 → Fin 32 → (Fin 4 → ℤ) :=
  ![candidate12RegularRationalExample01InitialBlock000]

theorem candidate12RegularRationalExample01InitialGroup00_checked :
    ∀ j : Fin 1,
      periodicTailInitialBlockCheck candidate12RegularRationalExample01Matrix 7
          (0 + j.val) (candidate12RegularRationalExample01InitialGroup00 j) =
        true :=
  by
  intro j
  fin_cases j
  · exact candidate12RegularRationalExample01InitialBlock000_checked

/-- The supplied integer witnesses for candidate 12 regular rational example 01. -/
def candidate12RegularRationalExample01Witnesses (b : Fin 1) : Fin 32 → (Fin 4 → ℤ) :=
  candidate12RegularRationalExample01InitialGroup00 b

theorem candidate12RegularRationalExample01Witnesses_checked (b : Fin 1) :
    periodicTailInitialBlockCheck candidate12RegularRationalExample01Matrix 7 b.val
        (candidate12RegularRationalExample01Witnesses b) =
      true :=
  by
  have h := candidate12RegularRationalExample01InitialGroup00_checked b
  rw [Nat.zero_add] at h
  exact h

/-- The candidate 12 regular rational example 01 initial data used to prove representability. -/
def candidate12RegularRationalExample01Initial :
    PeriodicTailInitialRepresentationCertificate candidate12RegularRationalExample01Matrix
      7
    where
  blocks := 1
  covers := by decide
  witnesses := candidate12RegularRationalExample01Witnesses
  checked := candidate12RegularRationalExample01Witnesses_checked

theorem candidate12RegularRationalExample01_universal :
    Universal candidate12RegularRationalExample01Matrix.toQuadraticForm' :=
  candidate12RegularRationalExample01Tail.universal_of_initial_checks
    candidate12RegularRationalExample01Initial.checks

end Freely290
