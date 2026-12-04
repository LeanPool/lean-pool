/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P64.Def
public import LeanPool.Dart.Proofs.RingProperties.P15.Def
public import LeanPool.Dart.Proofs.RingProperties.P93.Def

/-! # Database of Ring Theory logic entry 000191 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000191`: *Noetherian and semifir ⟹ fir*.

`P64` (Noetherian) is a plain `RingProperty`, so it appears as `P64.left R` (this repo's
left-handed convention: `IsNoetherianRing R` is left-Noetherian); `P15` (semifir) is a
`SymmetricRingProperty`; `P93` (fir) is again plain, so `P93.left R`.

The content is immediate once both sides are unfolded: a semifir has all *finitely generated*
ideals free plus IBN, and over a left-Noetherian ring every left ideal is finitely generated
(`IsNoetherian.noetherian`), so *all* ideals are free. IBN is carried over verbatim. -/
@[dart_ring_theorem]
theorem T191 : P64.left R ∧ P15 R → P93.left R := by
  dsimp [P64, P15, P93, P44]
  rintro ⟨hnoeth, hfree, hibn⟩
  exact ⟨fun I ↦ hfree I (IsNoetherian.noetherian I), hibn⟩

end DartLean
