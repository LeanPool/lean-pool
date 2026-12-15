/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P127.Def

/-! # Database of Ring Theory logic entry 000298 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T298 : P111 R → P127 R := by
  dsimp [P111, P127]
  rintro ⟨hcomm, hD⟩
  let : CommRing R := IsMulCommutative.instCommRing
  refine ⟨hcomm, hD.toIsDomain, ?_⟩
  exact (isIntegrallyClosed_iff_isIntegralClosure (FractionRing R)).mpr
    hD.toIsDedekindRing.toIsIntegralClosure

end DartLean
