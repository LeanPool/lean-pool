/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P5.Def
public import LeanPool.Dart.Proofs.RingProperties.P148.Def

/-! # Database of Ring Theory logic entry 000385 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000385`: *"ring is semisimple ===> ring is max ring on the left and right."*

**Sides.**  The hypothesis `PROP_000005` (semisimple) carries side code `0` and is
`symmetric : true` in DART, so it is the bare `P5 R`.  The conclusion `PROP_000148` (max ring)
carries side code `1`, "on the left and right", i.e. the conjunction `P148.left R ∧ P148.right R`.
`P148` is a plain `RingProperty` (`symmetric : false` in DART), so both conjuncts have to be
stated.  Since `P5` is a `SymmetricRingProperty`, `SymmetricRingProperty.imp_left_and_right`
reduces the pair to the single left-handed implication, applied at `R` and at `Rᵐᵒᵖ`.

**Proof.**  `P148.left R` says: every nonzero left `R`-module has a maximal submodule, spelled
order-theoretically as `∃ N : Submodule R M, IsCoatom N`.  Over a semisimple ring every module is
semisimple, so `Submodule R M` is a complemented modular lattice and in particular `IsCoatomic`;
for `M` nonzero the lattice `Submodule R M` is nontrivial, and `IsCoatomic.exists_coatom` produces
the coatom.  Both instances are found by typeclass inference from `IsSemisimpleRing R`.

Nothing PCI-theoretic is involved: `LOG_000385` only shares properties with the Damiano rules
(`LOG_000382`/`LOG_000384`) incidentally.  The universe-restricted reading of `P148` (see its
    docstring) is proved here in the
stronger direction — the argument works for `M` in any universe. -/
@[dart_ring_theorem]
theorem T385 : P5 R → P148.left R ∧ P148.right R := by
  refine SymmetricRingProperty.imp_left_and_right (fun S _ hS ↦ ?_)
  dsimp [P5] at hS
  dsimp [P148, RingProperty.left]
  intro M _ _ hnt
  exact IsCoatomic.exists_coatom (Submodule S M)

end DartLean
