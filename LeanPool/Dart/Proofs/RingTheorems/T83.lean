/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P78.Def

/-! # Database of Ring Theory logic entry 000083 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000083`: *"ring is pseudo-Frobenius on the right `<==>` ring is finitely
cogenerated on the right **and** ring is self-injective on the right."*

All three properties involved (`PROP_000078` pseudo-Frobenius, `PROP_000103` finitely
cogenerated, `PROP_000080` self-injective) are recorded `symmetric: false` by DART, so each is
a plain `RingProperty` and each occurrence is spelled `.left`, following this repo's settled
left-handed convention (Mathlib's `Module.Injective R R` and `Ideal R = Submodule R R` are both
about the left module structure). Because the rule is stated uniformly "on the right" on both
sides of the `<==>`, mirroring every occurrence at once is exactly DART's statement read in a
mirror, so the left-handed reading is faithful.

The content is nil: this repo's `P78` is *defined* as `P80.left R ∧ P103.left R`, i.e. DART's
own definition of pseudo-Frobenius ("right self-injective and finitely cogenerated as a right
module"). So `LOG_000083` is DART restating that definition as a logic rule, and the proof is
just commuting the conjunction. This is Osofsky's characterization taken as the definition;
nothing beyond `And.comm` is needed. -/
@[dart_ring_theorem]
theorem T83 : P78.left R ↔ P103.left R ∧ P80.left R := by
  dsimp [P78, P80, P103]
  exact and_comm

end DartLean
