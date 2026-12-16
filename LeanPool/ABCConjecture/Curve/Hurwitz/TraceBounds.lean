/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.Curve.Hurwitz.Filtration
public import Mathlib.RingTheory.Trace.Basic

/-!
# Local and global bounds for the cokernel of the trace pairing

Compute the dimension of the cokernel of the trace pairing. On the
one hand each exceptional fiber contributes at most its defect to the
dimension. On the other hand, the filtration and reduced-top hypothesis
force the dimension to be at least `2 * N + 2 * g - 2`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ABC.Curve.Hurwitz

open Polynomial Module

/-- Cokernel of trace pairing over `k[X]`. -/
abbrev Coker (k A : Type*) [Field k] [CommRing A] [Algebra k[X] A] :=
  Dual k[X] A ⧸ LinearMap.range (Algebra.traceForm k[X] A)

/-- Local bound and fiber sizes. -/
def FiberDefectBound : Prop :=
  ∀ {k A : Type} [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A]
    [Module.Free k[X] A] [Module.Finite k[X] A] {N : ℕ},
    HasCyclicCotangentSpaces A → finrank k[X] A = N →
      FiberSizes k A N ∧ Module.Finite k (Coker k A) ∧
      ∃ s : Finset k, finrank k (Coker k A) ≤ ∑ a ∈ s, (N - (fiber A a).ncard)

/-- Global bound. -/
def HurwitzFromFiberDefects : Prop :=
  FiberDefectBound → AffineHurwitzBound

end OAI.NumberTheory.ABC.Curve.Hurwitz
