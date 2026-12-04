/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P5.Def
public import LeanPool.Dart.RingProperties.P64.Def
public import LeanPool.Dart.Proofs.RingProperties.P14.Def

/-! # Database of Ring Theory logic entry 000188 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000188`: *"ring is Noetherian on the left or right AND ring is von Neumann regular
===> ring is semisimple."*

DART records the first hypothesis with side code `4` ("on the left or right"), i.e. a genuine
*disjunction* of the two one-sided readings of `PROP_000064` (Noetherian). `PROP_000064` is not
symmetric (there are right- but not left-Noetherian rings), so `P64` is a plain `RingProperty` and
the hypothesis is spelled `P64.left R ∨ P64.right R`. The second hypothesis `PROP_000014` (von
Neumann regular) and the conclusion `PROP_000005` (semisimple) are both symmetric, which is what
lets the disjunction collapse.

The mathematical content is `isSemisimpleRing_of_isNoetherianRing_of_vonNeumannRegular`
(`DartLean/Slop/Regular/VonNeumannRegular.lean`): von Neumann regularity makes every principal
    left ideal
idempotent-generated, this is closed under finite sums, and left Noetherian makes every left ideal
finitely generated — so every left ideal is `R ∙ e` for an idempotent `e`, with complement
`R ∙ (1 - e)`.

The right branch is that same lemma instantiated at `R := Rᵐᵒᵖ` (`P64.right R` is by definition
`P64.left Rᵐᵒᵖ`, and `P14 Rᵐᵒᵖ` follows from `P14.symmetric`), transported back along
`SymmetricRingProperty.symmetric_iff` for `P5`. -/
@[dart_ring_theorem]
theorem T188 : (P64.left R ∨ P64.right R) ∧ P14 R → P5 R := by
  rintro ⟨hN | hN, hV⟩
  · dsimp [RingProperty.left, P64, P14, P5] at *
    exact @isSemisimpleRing_of_isNoetherianRing_of_vonNeumannRegular R _ hN hV
  · refine (SymmetricRingProperty.symmetric_iff R P5).mpr ?_
    have hV' : P14 Rᵐᵒᵖ := P14.symmetric hV
    dsimp [RingProperty.right, P64, P14, P5] at *
    exact @isSemisimpleRing_of_isNoetherianRing_of_vonNeumannRegular Rᵐᵒᵖ _ hN hV'

end DartLean
