/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P64.Def
public import LeanPool.Dart.Proofs.RingProperties.P133.Def

/-! # Database of Ring Theory logic entry 000465 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000465`: *"ring is Grothendieck `===>` ring is Noetherian on the left and right."*

`P133` ("Grothendieck", a G-ring) is by definition `IsNoetherianRing R` together with geometric
regularity of the formal fibers of every localization `R_p`, so the Noetherian half is a direct
projection. DART's side code `1` ("on the left and right") on `PROP_000064` is formalized as
`P64.left R ∧ P64.right R`; since `P133` is `commutative_only`, the ring is commutative and the
right-handed half follows from the left one via `RingProperty.right_of_isMulCommutative`. -/
@[dart_ring_theorem]
theorem T465 : P133 R → P64.left R ∧ P64.right R := by
  dsimp only [P133, SymmetricRingProperty.coe_apply, IsGrothendieckRing]
  rintro ⟨hcomm, hnoeth, -⟩
  have hl : P64.left R := hnoeth
  exact ⟨hl, RingProperty.right_of_isMulCommutative hcomm hl⟩

end DartLean
