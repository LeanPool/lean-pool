/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P66.Def
public import LeanPool.Dart.RingProperties.P149.Def
public import LeanPool.Dart.Proofs.RingProperties.P168.Def
public import LeanPool.Dart.Proofs.Valuation.FGCStructure

/-! # Database of Ring Theory logic entry 000538 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000538`: *"ring is countable AND ring is FGC `===>` ring is principal ideal ring
on the left and right."*

Sidedness: the conclusion carries DART side code 1 ("on the left and right"), so it is
`P66.left R ∧ P66.right R` per this repo's convention. `P168` (FGC) is `commutative_only`, so
the right-handed half is free from the left-handed one via
`RingProperty.right_of_isMulCommutative`; all the content is in `P66.left R`.

The proof is Shores–Wiegand's Theorem 6.9 in two moves: an FGC ring is Bézout, and a countable
FGC ring is Noetherian (`DartLean.IsFGCRing.isNoetherianRing_of_countable`, proved in
`DartLean/Slop/Valuation/FGCStructure.lean` from the structure theorem; its cardinality core is
`DartLean/Slop/Completion/CountableMaximal.lean`). -/
@[dart_ring_theorem]
theorem T538 : P149 R ∧ P168 R → P66.left R ∧ P66.right R := by
  dsimp [P149, P168, P66, RingProperty.left, RingProperty.right]
  rintro ⟨hcount, hcomm, hfgc⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hleft : IsPrincipalIdealRing R := by
    have : Countable R := hcount
    have : IsNoetherianRing R := DartLean.IsFGCRing.isNoetherianRing_of_countable hfgc
    have : IsBezout R := isBezout_of_isFGCRing hfgc
    exact isPrincipalIdealRing_of_isNoetherianRing_of_isBezout
  exact ⟨hleft, RingProperty.right_of_isMulCommutative (P := P66) hcomm hleft⟩

end DartLean
