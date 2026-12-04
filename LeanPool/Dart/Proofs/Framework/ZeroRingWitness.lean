/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Socle.Socle
public import Mathlib.RingTheory.SimpleRing.Congr
public import Mathlib.Algebra.Field.ULift
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.Tactic.Positivity.Finset

/-! # A field in an arbitrary universe, and the facts the `MP7` refutations need

`MP7` quantifies its ring over `Type u`, so refuting `MP7 P` (via `CornerZero.lean`'s `e = 0`
argument) needs a witness ring living in `Type u` — a concrete `ℚ`/`ℝ`/`ℂ` will not do.  `QWitness`
is `ULift ℚ`; being a field, it satisfies the great majority of the DART properties whose
predicates force `Nontrivial`, so it is the witness for almost every refutation.

The few facts collected here are the ones needed by more than one property's `Meta.lean`.
DART-unrecorded infrastructure. -/

@[expose] public section

universe u

namespace DartLean



/-- A field in `Type u`, for any `u`: `ULift ℚ`.  All the `Field`/`CommRing`/`IsDomain`/
`IsPrincipalIdealRing`/… instances come from Mathlib's `ULift.field`. -/
abbrev QWitness : Type u := ULift.{u} ℚ

/-- The Jacobson radical of a field is `⊥`. -/
theorem QWitness.jacobson_eq_bot : Ring.jacobson QWitness.{u} = ⊥ :=
  IsSimpleModule.jacobson_eq_bot QWitness.{u} QWitness.{u}

/-- `R ⧸ J(R)` is simple for `R` a field (`J = ⊥` and `R ⧸ ⊥ ≅ R`) — the witness half of the
`P28`/`P29`/`P30` refutations. -/
theorem QWitness.quotient_jacobson_isSimpleRing :
    IsSimpleRing (QWitness.{u} ⧸ Ring.jacobson QWitness.{u}) :=
  IsSimpleRing.of_ringEquiv
    ((RingEquiv.quotientBot QWitness.{u}).symm.trans
      (Ideal.quotEquivOfEq QWitness.jacobson_eq_bot.symm)) inferInstance

/-- `R ⧸ J(R)` is Artinian for `R` a field. -/
theorem QWitness.quotient_jacobson_isArtinianRing :
    IsArtinianRing (QWitness.{u} ⧸ Ring.jacobson QWitness.{u}) := by
  rw [QWitness.jacobson_eq_bot]
  exact RingEquiv.isArtinianRing (RingEquiv.quotientBot QWitness.{u}).symm

/-- The socle of a field is everything (a field is semisimple as a module over itself). -/
theorem QWitness.socle_eq_top : Ring.socle QWitness.{u} = ⊤ :=
  (socle_eq_top_iff_isSemisimpleRing QWitness.{u}).2 inferInstance

/-- A subsingleton ring's `R ⧸ J(R)` is subsingleton — the failure half of the `P28`/`P29`/
`P30` refutations. -/
theorem subsingleton_quotient_jacobson {R : Type u} [Ring R] (_ : Subsingleton R) :
    Subsingleton (R ⧸ Ring.jacobson R) :=
  Quotient.instSubsingletonQuotient _

end DartLean
