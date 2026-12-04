/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P82.Def

/-! # Database of Ring Theory logic entry 000105 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000105`: *"ring is perfect on the right `<==>` ring is T-nilpotent radical on the
right AND ring is semilocal."*

Sidedness in the raw rule: the hypothesis is `PROP_000082` (perfect) with side code `3`
("on the right"), and the conclusions are `PROP_000097` (T-nilpotent radical) with side code `3`
and `PROP_000024` (semilocal) with side code `0` (no side — `PROP_000024` is `symmetric: true`).
Per this repo's left-handed convention (see `DartLean/RingProperty.lean`) we formalize the
*left*-handed reading of both one-sided properties: `P82.left R ↔ P97.left R ∧ P24 R`, i.e.
"`R` is left perfect iff `J(R)` is left T-nilpotent and `R` is semilocal". The right-handed
statement DART literally writes is the instantiation of this at `R := Rᵐᵒᵖ`, since `P.right R`
is *by definition* `P.left Rᵐᵒᵖ` and `P24` is symmetric (`P24.symmetric_iff`).

Mathematically this rule is not Bass's Theorem P — it is Bass's *definition* of a (one-sided)
perfect ring, and `DartLean/Slop/RingProperties/P82/Def.lean` formalizes `P82` in exactly that
way, as the conjunction of the `P24` and `P97` predicates. So the equivalence holds
definitionally and the proof is just commuting the two conjuncts into DART's stated order.

For the descending-chain consequence of perfectness, see
`DartLean.IsLeftPerfectRing.isDCCPrincipalRight` and `DartLean.T104`. -/
@[dart_ring_theorem]
theorem T105 : P82.left R ↔ P97.left R ∧ P24 R := by
  dsimp [P24, P82, P97]
  exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩

/-- The right-handed form DART literally states, obtained from `T105` at `Rᵐᵒᵖ` together with
symmetry of `P24`. Recorded to make explicit that the left-handed convention loses nothing here. -/
theorem T105_right : P82.right R ↔ P97.right R ∧ P24 R :=
  T105.trans (and_congr_right fun _ ↦ (P24.symmetric_iff R).symm)

end DartLean
