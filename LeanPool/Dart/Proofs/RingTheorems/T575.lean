/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P100.Def
public import LeanPool.Dart.Proofs.RingProperties.P107.Def

/-! # Database of Ring Theory logic entry 000575 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000575`: *"ring is not nonzero socle on the right `===>` ring is simple-injective
on the right."*

**This rule is degenerate (vacuously true), not real content.** DART's hypothesis is recorded as
`lacks` `PROP_000100`, so it is negated: `¬ P100.left R`, i.e. `socle R = ⊥`. The conclusion
`P107` (simple-injective) quantifies over pairs `(T, f)` with `T` an ideal, `f : T →ₗ[R] R` and
`LinearMap.range f` *simple*. But a simple submodule of `R` is by definition one of the ideals
whose supremum is the socle, so it is `≤ socle R = ⊥`, contradicting the nontriviality built into
`IsSimpleModule`. Hence there is **no** such pair `(T, f)` at all and the conclusion holds with
an empty quantifier — nothing about extension of homomorphisms is ever proved.

Handedness: both terms are DART-right, uniformly one-sided, so per this repo's settled
left-handed convention we state the `.left` version; the right-handed fact is the same theorem
instantiated at `Rᵐᵒᵖ`.

DART accuracy: unlike the closely related `LOG_000156` (false
for the zero ring), this rule needs **no** extra hypothesis — the zero ring satisfies it, since
`socle 0 = ⊥` and `P107.left 0` also holds vacuously. The rule is accurate but empty. -/
@[dart_ring_theorem]
theorem T575 : ¬ P100.left R → P107.left R := by
  dsimp [P100, P107]
  intro h T f hsimple
  rw [not_not] at h
  exact absurd (le_bot_iff.mp (h ▸ TauCeti.le_socle hsimple))
    (isSimpleModule_iff_isAtom.mp hsimple).1

end DartLean
