/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P5.Def
public import LeanPool.Dart.Proofs.RingProperties.P147.Def
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-! # Database of Ring Theory logic entry 000383 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000383`: *"ring is semisimple `===>` ring is PCI ring on the left and right."*

`P5` (semisimple) is a `SymmetricRingProperty`; `P147` (PCI = "proper cyclics are injective") is
a plain `RingProperty`, and DART records the conclusion with side code `1` ("left and right"),
i.e. a genuine **conjunction** — hence `P147.left R ∧ P147.right R` rather than the usual
single-sided `.left`.  Both conjuncts are available because `P5` is symmetric: `.right R` is by
definition `.left Rᵐᵒᵖ`, and `IsSemisimpleRing Rᵐᵒᵖ` follows from `P5.symmetric`.

**The rule is true but nearly degenerate.** Over a semisimple ring *every* module is injective
(`Module.injective_of_isSemisimpleRing`, itself a consequence of every module being semisimple),
so the properness side condition `¬ Nonempty ((R ⧸ I) ≃ₗ[R] R)` in `P147` is never used: the
quotients `R ⧸ I` are injective whether proper or not.  In the literature "PCI ring" is
interesting only in the guise of Faith's theorem (*right PCI and not semisimple ⟹ right PCI
domain*), where semisimple rings are the trivial examples; DART's rule records exactly that
triviality.

The zero ring is semisimple and satisfies the conclusion, every module over it being
injective. -/
@[dart_ring_theorem]
theorem T383 : P5 R → P147.left R ∧ P147.right R := by
  dsimp [P5, P147]
  intro h
  have : IsSemisimpleRing R := h
  have : IsSemisimpleRing Rᵐᵒᵖ := P5.symmetric h
  exact ⟨fun I _ => Module.injective_of_isSemisimpleRing R _,
         fun I _ => Module.injective_of_isSemisimpleRing Rᵐᵒᵖ _⟩

end DartLean
