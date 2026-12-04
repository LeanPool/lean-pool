/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P6.Def
public import LeanPool.Dart.Proofs.RingProperties.P74.Def

public import Mathlib.RingTheory.Jacobson.Semiprimary

/-! # Database of Ring Theory logic entry 000067 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- The left half of DART `LOG_000067`: a **left** primitive ring is semiprimitive.

If `M` is a faithful simple left `R`-module then `M` is in particular semisimple, so
`IsSemisimpleModule.jacobson_le_annihilator` gives `Ring.jacobson R ≤ Module.annihilator R M`,
and `Module.annihilator_eq_bot.mpr` turns faithfulness into `Module.annihilator R M = ⊥`. -/
theorem T67_of_left (h : P74.left R) : P6 R := by
  dsimp [P74, P6] at h ⊢
  obtain ⟨M, _, _, hsimple, hfaithful⟩ := h
  have : IsSimpleModule R M := hsimple
  have : FaithfulSMul R M := hfaithful
  refine le_bot_iff.mp ((IsSemisimpleModule.jacobson_le_annihilator (R := R) (M := M)).trans ?_)
  exact le_of_eq (Module.annihilator_eq_bot.mpr ‹_›)

/-- DART `LOG_000067`: *"ring is primitive on the left or right ===> ring is semiprimitive."*

DART records the hypothesis with side code `4` ("on the left or right"), i.e. a genuine
*disjunction* of the two one-sided readings of `PROP_000074` (primitive) — not the `L&R`
conjunction and not a bare two-sided property. `PROP_000074` is `symmetric: false` in DART (left
primitive ≠ right primitive, by Bergman's example), so `P74` is a plain `RingProperty` and the
hypothesis has to be spelled out as `P74.left R ∨ P74.right R`.

The conclusion `PROP_000006` (semiprimitive) *is* symmetric — `P6 : SymmetricRingProperty` — which
is exactly what makes the disjunctive hypothesis collapse: the left branch is `T67_of_left`, and
the right branch is `T67_of_left` instantiated at `Rᵐᵒᵖ` (`P74.right R` is by definition
`P74.left Rᵐᵒᵖ`), transported back along `SymmetricRingProperty.symmetric_iff`. Without `P6`'s
symmetry the right branch would only yield `P6.right R`. -/
@[dart_ring_theorem]
theorem T67 : P74.left R ∨ P74.right R → P6 R := by
  rintro (h | h)
  · exact T67_of_left h
  · exact (SymmetricRingProperty.symmetric_iff R P6).mpr (T67_of_left (R := Rᵐᵒᵖ) h)

end DartLean
