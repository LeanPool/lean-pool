/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GeneratedCandidate12RationalExample00Residues
public import LeanPool.Freely290.GeneratedCandidate12RationalExample00Initial

/-! # Candidate 12 rational example 00 certificate

Finite checks and representation data for escalation candidate 12.
-/


@[expose] public section

namespace Freely290

/-- The candidate 12 rational example 00 initial group 00 data used in the quadratic-form
certificates.
-/
def candidate12RationalExample00InitialGroup00 : Fin 1 → Fin 32 → (Fin 4 → ℤ) :=
  ![candidate12RationalExample00InitialBlock000]

theorem candidate12RationalExample00InitialGroup00_checked :
    ∀ j : Fin 1,
      periodicTailInitialBlockCheck candidate12RationalExample00Matrix 12 (0 + j.val)
          (candidate12RationalExample00InitialGroup00 j) =
        true :=
  by
  intro j
  fin_cases j
  · exact candidate12RationalExample00InitialBlock000_checked

/-- The supplied integer witnesses for candidate 12 rational example 00. -/
def candidate12RationalExample00Witnesses (b : Fin 1) : Fin 32 → (Fin 4 → ℤ) :=
  candidate12RationalExample00InitialGroup00 b

theorem candidate12RationalExample00Witnesses_checked (b : Fin 1) :
    periodicTailInitialBlockCheck candidate12RationalExample00Matrix 12 b.val
        (candidate12RationalExample00Witnesses b) =
      true :=
  by
  have h := candidate12RationalExample00InitialGroup00_checked b
  rw [Nat.zero_add] at h
  exact h

/-- The candidate 12 rational example 00 initial data used to prove representability. -/
def candidate12RationalExample00Initial :
    PeriodicTailInitialRepresentationCertificate candidate12RationalExample00Matrix 12
    where
  blocks := 1
  covers := by decide
  witnesses := candidate12RationalExample00Witnesses
  checked := candidate12RationalExample00Witnesses_checked

theorem candidate12RationalExample00_universal :
    Universal candidate12RationalExample00Matrix.toQuadraticForm' :=
  candidate12RationalExample00Tail.universal_of_initial_checks
    candidate12RationalExample00Initial.checks

end Freely290
