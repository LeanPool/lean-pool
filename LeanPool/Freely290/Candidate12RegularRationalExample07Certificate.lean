/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GeneratedCandidate12RegularRationalExample07Residues
public import LeanPool.Freely290.GeneratedCandidate12RegularRationalExample07Initial

/-! # Candidate 12 regular rational example 07 certificate

Finite checks and representation data for escalation candidate 12.
-/


@[expose] public section

namespace Freely290

/-- The candidate 12 regular rational example 07 initial group 00 data used in the quadratic-form
certificates.
-/
def candidate12RegularRationalExample07InitialGroup00 : Fin 8 → Fin 32 → (Fin 4 → ℤ) :=
  ![candidate12RegularRationalExample07InitialBlock000,
    candidate12RegularRationalExample07InitialBlock001,
    candidate12RegularRationalExample07InitialBlock002,
    candidate12RegularRationalExample07InitialBlock003,
    candidate12RegularRationalExample07InitialBlock004,
    candidate12RegularRationalExample07InitialBlock005,
    candidate12RegularRationalExample07InitialBlock006,
    candidate12RegularRationalExample07InitialBlock007]

theorem candidate12RegularRationalExample07InitialGroup00_checked :
    ∀ j : Fin 8,
      periodicTailInitialBlockCheck candidate12RegularRationalExample07Matrix 224
          (0 + j.val) (candidate12RegularRationalExample07InitialGroup00 j) =
        true :=
  by
  intro j
  fin_cases j
  · exact candidate12RegularRationalExample07InitialBlock000_checked
  · exact candidate12RegularRationalExample07InitialBlock001_checked
  · exact candidate12RegularRationalExample07InitialBlock002_checked
  · exact candidate12RegularRationalExample07InitialBlock003_checked
  · exact candidate12RegularRationalExample07InitialBlock004_checked
  · exact candidate12RegularRationalExample07InitialBlock005_checked
  · exact candidate12RegularRationalExample07InitialBlock006_checked
  · exact candidate12RegularRationalExample07InitialBlock007_checked

/-- The supplied integer witnesses for candidate 12 regular rational example 07. -/
def candidate12RegularRationalExample07Witnesses (b : Fin 8) : Fin 32 → (Fin 4 → ℤ) :=
  candidate12RegularRationalExample07InitialGroup00 b

theorem candidate12RegularRationalExample07Witnesses_checked (b : Fin 8) :
    periodicTailInitialBlockCheck candidate12RegularRationalExample07Matrix 224 b.val
        (candidate12RegularRationalExample07Witnesses b) =
      true :=
  by
  have h := candidate12RegularRationalExample07InitialGroup00_checked b
  rw [Nat.zero_add] at h
  exact h

/-- The candidate 12 regular rational example 07 initial data used to prove representability. -/
def candidate12RegularRationalExample07Initial :
    PeriodicTailInitialRepresentationCertificate candidate12RegularRationalExample07Matrix
      224
    where
  blocks := 8
  covers := by decide
  witnesses := candidate12RegularRationalExample07Witnesses
  checked := candidate12RegularRationalExample07Witnesses_checked

theorem candidate12RegularRationalExample07_universal :
    Universal candidate12RegularRationalExample07Matrix.toQuadraticForm' :=
  candidate12RegularRationalExample07Tail.universal_of_initial_checks
    candidate12RegularRationalExample07Initial.checks

end Freely290
