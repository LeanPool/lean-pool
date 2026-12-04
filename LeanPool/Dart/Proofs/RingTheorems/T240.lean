/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P48.Def
public import LeanPool.Dart.Proofs.RingProperties.P85.Def
public import LeanPool.Dart.Proofs.RingProperties.P25.Def
public import LeanPool.Dart.Proofs.ChainConditions.LocalIdempotents

/-! # Database of Ring Theory logic entry 000240 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- Left-handed core of DART `LOG_000240`: a semipotent (`I₀`) ring of finite (left) uniform
dimension is semiperfect.

This is **Nicholson's theorem** (W. K. Nicholson, *Semiregular modules and rings*, Canad. J. Math.
**28** (1976), 1105–1120; *Lifting idempotents and exchange rings*, Trans. Amer. Math. Soc. **229**
(1977), 269–278): `R` is semiperfect iff `R` is `I₀` and orthogonally finite.  The proof lives in
`DartLean/Slop/ChainConditions/LocalIdempotents.lean`; here we only

* turn `P85.left` (no infinite independent family of nonzero left ideals) into orthogonal
  finiteness — the left ideals `R eₙ` of an infinite orthogonal family of nonzero idempotents are
  nonzero and independent (`orthogonallyFinite_of_no_infinite_iSupIndep`); and
* unfold `IsSemiperfectRing` into DART's `P25 = P24 ∧ lift/rad` shape.
-/
private theorem T240_core (h48 : P48 R) (h85 : P85.left R) : P25 R := by
  have hI0 : IsSemipotentRing R := isSemipotentRing_iff.mpr h48
  have hsp : IsSemiperfectRing R :=
    isSemiperfectRing_of_isSemipotentRing hI0 (orthogonallyFinite_of_no_infinite_iSupIndep h85)
  obtain ⟨hart, hlift⟩ := isSemiperfectRing_iff_isArtinianRing.mp hsp
  exact ⟨hart, P25.liftRad_iff.mpr fun x hx => hlift x hx⟩

/-- DART `LOG_000240` (`variety = 0`, `app = "ring"`, `active = true`):
*"ring is $I_0$ AND ring is finite uniform dimension on the left or right `===>` ring is
semiperfect"*.

DART gives `PROP_000085` ("finite uniform dimension") side code `4`, i.e. the *disjunction* of the
two one-sided readings, and records it `symmetric: false`; since `P85` is a plain `RingProperty`
the hypothesis is spelled `P85.left R ∨ P85.right R` (cf. `T119`). The other two properties have
side code `0` and are symmetric.

The right-hand case reduces to the left-hand one: `P85.right R` is by definition
`P85.left Rᵐᵒᵖ`, and both `P48` and `P25` are `SymmetricRingProperty`s, so `T240_core` at
`Rᵐᵒᵖ` transports back along `SymmetricRingProperty.symmetric_iff`. That reduction is proved
here; the remaining gap is entirely in `T240_core`. -/
@[dart_ring_theorem]
theorem T240 : P48 R ∧ (P85.left R ∨ P85.right R) → P25 R := by
  rintro ⟨h48, h85 | h85⟩
  · exact T240_core h48 h85
  · exact (P25.symmetric_iff R).mpr (T240_core (R := Rᵐᵒᵖ) (P48.symmetric h48) h85)

end DartLean
