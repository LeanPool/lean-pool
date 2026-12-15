/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P5.Def
public import LeanPool.Dart.Proofs.RingProperties.P7.Def

/-! # Database of Ring Theory logic entry 000021 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000021`: "ring is semisimple ===> ring is Baer".

`IsSemisimpleRing R` is by definition `ComplementedLattice (Ideal R)`, so *every* left ideal —
in particular every left annihilator `leftAnnihilator X` — is a direct summand of `R`. -/
@[dart_ring_theorem]
theorem T21 : P5 R → P7 R := by
  dsimp [P5, P7]
  intro _ X
  exact exists_isCompl (leftAnnihilator X)

end DartLean
