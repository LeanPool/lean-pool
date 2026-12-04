/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P26.Def
public import LeanPool.Dart.Proofs.RingProperties.P146.Def

/-! # Database of Ring Theory logic entry 000377 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000377`: *"ring is potent `<==>` ring is `I₀` AND ring is lift/rad"*.

All three properties are `SymmetricRingProperty`s (`P146` is "potent", `P48` is `I₀`/semipotent,
`P26` is "lift/rad"), so no sidedness question arises.

This is essentially Nicholson's *definition* of a potent ring (W. K. Nicholson, *Lifting
idempotents and exchange rings*, Trans. Amer. Math. Soc. **229** (1977), 269–278, §1): `R` is
potent iff idempotents lift modulo `J(R)` and every left ideal not contained in `J(R)` contains a
nonzero idempotent. Accordingly `P146` in this repo is already *defined* as
`P48 R ∧ P146.LiftRad R`, and the only content left here is that `P146.LiftRad` (stated for
elements `x : R` whose class `mk x` is idempotent) agrees with `P26` (stated for idempotents
`e'` of the quotient ring `R ⧸ J(R)`). That is just surjectivity of `Ideal.Quotient.mk`. -/
@[dart_ring_theorem]
theorem T377 : P146 R ↔ P48 R ∧ P26 R := by
  dsimp [P146, P48, P26, P146.LiftRad]
  refine and_congr_right fun _ => ⟨fun h e' he' => ?_, fun h x hx => ?_⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective e'
    exact h x he'
  · exact h _ hx

end DartLean
