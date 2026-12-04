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

## Extra hypothesis: `[Nontrivial R]` (DART does not state it)

**As DART states it, this rule is false for the zero ring.** Over `R = 0` every module is trivial,
so there are *no* simple left `R`-modules at all and `P81`'s universally quantified statement holds
**vacuously** — the zero ring is Kasch on both sides. But `Submodule R R` is then the one-element
lattice `{⊥}`, `IsSimpleModule R ↥⊥` is false (simple modules are nontrivial), so
`{p : Submodule R R | IsSimpleModule R p} = ∅` and the socle is `sSup ∅ = ⊥`: `P100` **fails**. So
`R = 0` is a genuine counterexample to the unrestricted implication, and `[Nontrivial R]` is
assumed here and flagged rather than smuggled in silently. Nontriviality is exactly what Krull's
theorem needs, and it is the only place it is used.

This is the same zero-ring boundary case already documented for `LOG_000071`/`LOG_000072` in
`DartLean/Slop/RingTheorems/T71` and `T72`; DART carries no zero-ring example, so in practice this
is a boundary case its data never exercises rather than a substantive error in the database. -/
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
