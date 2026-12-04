/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P81.Def
public import LeanPool.Dart.Proofs.RingProperties.P100.Def

/-! # Database of Ring Theory logic entry 000092 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- `LOG_000092`: "ring is Kasch on the right ===> ring is nonzero socle on the right"
(`P81 ⟹ P100`).

Per this repo's left-handed convention both sides are read on the **left**: `P81` is
"every simple left `R`-module is isomorphic to a minimal left ideal of `R`" and `P100` is
"the left socle `sSup {p : Submodule R R | IsSimpleModule R p}` is nonzero". Both are
`symmetric: false` in DART, and DART's literal right-handed reading of the rule is this theorem
instantiated at `R := Sᵐᵒᵖ` (`P.right S` is by definition `P.left Sᵐᵒᵖ`).

The argument is short: by **Krull's theorem** a nonzero ring has a
maximal left ideal `m` (`Ideal.exists_maximal`); `R ⧸ m` is then a simple left module
(`isSimpleModule_iff_quot_maximal`); Kasch supplies a left ideal `I` with `↥I` simple and
`R ⧸ m ≃ₗ[R] ↥I`; a simple module is nontrivial, so `I ≠ ⊥`
(`Submodule.nontrivial_iff_ne_bot`); and `I ≤ sSup {p | IsSimpleModule R p}` forces that socle to
be nonzero.

## Nontriviality

DaRT works with nontrivial rings. If the implication is extended to all Lean rings, the zero ring
is Kasch because it has no simple modules, and its socle is zero for the same reason.
The proof uses `[Nontrivial R]` to obtain a maximal left ideal and hence a simple quotient. -/
@[dart_ring_theorem]
theorem T92 [Nontrivial R] : P81.left R → P100.left R := by
  dsimp [P81, P100]
  intro h
  -- Krull: a nonzero ring has a maximal left ideal, and `R ⧸ m` is then a simple left module.
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  have hsimple : IsSimpleModule R (R ⧸ m) :=
    isSimpleModule_iff_quot_maximal.mpr ⟨m, hm, ⟨LinearEquiv.refl _ _⟩⟩
  -- Kasch: it is isomorphic to a minimal left ideal `I`, which is therefore nonzero.
  obtain ⟨I, hI, -⟩ := h (R ⧸ m) hsimple
  have hIne : I ≠ ⊥ := Submodule.nontrivial_iff_ne_bot.mp (@IsSimpleModule.nontrivial R _ I _ _ hI)
  -- The socle dominates `I`, hence is nonzero.
  intro hbot
  exact hIne (le_bot_iff.mp (hbot ▸ TauCeti.le_socle hI))

end DartLean
