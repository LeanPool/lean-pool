/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P24.Def
public import LeanPool.Dart.Proofs.RingProperties.P27.Def
public import LeanPool.Dart.Proofs.Regular.StableRange

/-! # Database of Ring Theory logic entry 000099 -/

@[expose] public section

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000099`: a semilocal ring has stable range 1 (**Bass**).

`P24 R` is "`R ⧸ J(R)` is Artinian" and `P27 R` is stable range 1. The proof is the classical
two-step reduction:

* `R ⧸ J(R)` is Artinian and semiprimitive, hence semisimple;
* semisimple rings have stable range 1 — `isStableRange1_of_isSemisimpleRing` in
  `DartLean/Slop/Regular/StableRange.lean`, which goes through Artin–Wedderburn and unit
    regularity of
  `Mₙ(D)` (every square matrix over a division ring is `w * e` with `e` idempotent and `w`
  invertible, by rank-nullity), plus "unit regular ⟹ stable range 1";
* stable range 1 lifts along `R ↠ R ⧸ J(R)` because units lift modulo the Jacobson radical
  (`isStableRange1_of_quotient_jacobson`). -/
@[dart_ring_theorem]
theorem T99 : P24 R → P27 R := by
  intro h
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := h
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  exact isStableRange1_of_quotient_jacobson (isStableRange1_of_isSemisimpleRing _)

end DartLean
