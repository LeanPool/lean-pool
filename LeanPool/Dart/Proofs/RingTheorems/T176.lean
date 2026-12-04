/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P21.Def
public import LeanPool.Dart.Proofs.RingProperties.P28.Def
public import LeanPool.Dart.Proofs.RingProperties.P30.Def

/-! # Database of Ring Theory logic entry 000176 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000176`: *"ring is primary `<==>` ring is nilpotent radical AND ring is top simple
Artinian."*

All three properties are `symmetric: true` in DART and `SymmetricRingProperty` here, so there is
no sidedness to resolve: the raw rule's `ring_deduced` calls all carry side code `0`.

Unfolding the definitions in this repo, the statement is

* `P28 R` = `IsSemiprimaryRing R ∧ IsSimpleRing (R ⧸ J(R))`, where `IsSemiprimaryRing R` is
  Mathlib's `IsSemisimpleRing (R ⧸ J(R)) ∧ IsNilpotent (J(R))`;
* `P21 R` = `IsNilpotent (J(R))`;
* `P30 R` = `IsSimpleRing (R ⧸ J(R)) ∧ IsArtinianRing (R ⧸ J(R))`.

So — unlike `T105`/`T93`, where the right-hand side was *literally* the conjunction defining the
left-hand side — this one is **not** an `Iff.rfl`. `P28`'s `Def.lean` builds "primary" out of
`P20` ("semiprimary") and `P29` ("top simple"), which is DART's `LOG_000175`; `LOG_000176`
replaces "semiprimary" by "nilpotent radical" and strengthens "top simple" to "top simple
Artinian", so after cancelling the common `IsNilpotent (J(R))` and `IsSimpleRing (R ⧸ J(R))`
conjuncts the real content is

  for a *simple* ring `S`:  `IsSemisimpleRing S ↔ IsArtinianRing S`,

taken at `S = R ⧸ J(R)`. That is one half of the Artin–Wedderburn circle of ideas and is in
Mathlib as `IsSimpleRing.isSemisimpleRing_iff_isArtinianRing` (a simple ring is semisimple iff it
is Artinian iff it has a minimal left ideal). The `→` direction alone is the generic instance
`IsSemisimpleRing → IsArtinianRing`; the `←` direction is where the simplicity hypothesis is
used. -/
@[dart_ring_theorem]
theorem T176 : P28 R ↔ P21 R ∧ P30 R := by
  dsimp [P21, P28, P30]
  constructor
  · rintro ⟨hsp, hsimple⟩
    have _ : IsSemiprimaryRing R := hsp
    have _ : IsSimpleRing (R ⧸ Ring.jacobson R) := hsimple
    exact ⟨hsp.isNilpotent, hsimple, inferInstance⟩
  · rintro ⟨hnil, hsimple, hart⟩
    have _ : IsSimpleRing (R ⧸ Ring.jacobson R) := hsimple
    exact ⟨⟨IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr hart, hnil⟩, hsimple⟩

end DartLean
