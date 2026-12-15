/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P25.Def
public import LeanPool.Dart.Proofs.Regular.MatrixClean
public import LeanPool.Dart.Proofs.Regular.StableRange

/-! # Database of Ring Theory logic entry 000101 -/

@[expose] public section

namespace DartLean

namespace T101

variable {R : Type u} [Ring R]

/-- Every semisimple ring is clean: by Artin–Wedderburn it is a finite product of matrix rings
over division rings, and `Mₙ(D) ≃+* End_{Dᵐᵒᵖ}((Dᵐᵒᵖ)ⁿ)`. -/
theorem isClean_of_isSemisimpleRing (S : Type u) [Ring S] [IsSemisimpleRing S] : IsClean S :=
  isClean_of_isSemisimpleRing_of_moduleEnd (fun K W _ _ _ _ ↦
    DartLean.MatrixClean.isClean_moduleEnd K W) S

end T101

variable {R : Type u} [Ring R]

open T101 in
/-- DART's `LOG_000101`: "ring is semiperfect ===> ring is clean" (Nicholson 1977).

`P25` (semiperfect) is `IsArtinianRing (R ⧸ J(R))` together with the lifting of idempotents
modulo `J(R)` (`P25.LiftRad`). Since `R ⧸ J(R)` is semiprimitive, Artinian makes it semisimple,
hence clean; `isClean_of_quotient_jacobson` (`DartLean/Slop/Regular/StableRange.lean`) pushes a
    clean
decomposition back up to `R`, using `P25.LiftRad` for the idempotent and the fact that units lift
modulo the radical for the unit.

The Artin–Wedderburn input `DartLean.MatrixClean.isClean_moduleEnd` — cleanness of `End K W` for a
finite-dimensional vector space `W` over a division ring — is proved in
`DartLean/Slop/Regular/MatrixClean.lean`. -/
@[dart_ring_theorem]
theorem T101 : P25 R → P52 R := by
  rintro ⟨hart, hlift⟩
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := hart
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  refine isClean_of_quotient_jacobson (fun b hb ↦ ?_) (isClean_of_isSemisimpleRing _)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact hlift x hb

end DartLean
