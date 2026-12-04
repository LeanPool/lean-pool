/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P19.Def
public import LeanPool.Dart.RingProperties.P78.Def
public import LeanPool.Dart.Proofs.Modules.FinitelyCogenerated
public import LeanPool.Dart.Proofs.RingProperties.P19.Basic

/-! # Database of Ring Theory logic entry 000081 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000081`: *"ring is quasi-Frobenius `===>` ring is pseudo-Frobenius on the left and
right."*

`P19` (quasi-Frobenius) is a `SymmetricRingProperty` (`IsNoetherianRing R ∧ Module.Injective R R`)
so it is written `P19 R`. `P78` (pseudo-Frobenius) is a plain `RingProperty`, written `P78.left
    R`
per this repo's left-handed convention; DART's two-sided conclusion follows by instantiating this
theorem at `R := Rᵐᵒᵖ` (`P78.right R` is `P78.left Rᵐᵒᵖ`) and using `P19.symmetric_iff` on the
hypothesis, so nothing is lost by stating only the left half.

Unfolded, the statement is
`(IsNoetherianRing R ∧ Module.Injective R R) → (Module.Injective R R ∧ P103.left R)`,
so the self-injectivity conjunct is literally shared and the whole content is

> left Noetherian + left self-injective ⟹ `R` is finitely cogenerated as a left module.

The proof runs through Artinian-ness: a left Noetherian left self-injective ring is left Artinian
by Faith's theorem plus Hopkins–Levitzki (`isArtinianRing_of_P19`, from `T80`), and an Artinian
module is finitely cogenerated (`P103_left_of_isArtinianRing`, from
`DartLean.Slop.Modules.FinitelyCogenerated`).
Cf. Nicholson–Yousif, *Quasi-Frobenius Rings*, Lemma 1.51 and Theorem 1.56. -/
@[dart_ring_theorem]
theorem T81 : P19 R → P78.left R ∧ P78.right R := by
  refine SymmetricRingProperty.imp_left_and_right (fun R _ ↦ ?_)
  dsimp [P19, P64, P78, P80, P103]
  rintro ⟨hnoeth, hinj⟩
  refine ⟨hinj, ?_⟩
  -- `R` is finitely cogenerated as a left module over itself, because it is left Artinian.
  have : IsArtinianRing R := isArtinianRing_of_P19 ⟨hnoeth, hinj⟩
  exact P103_left_of_isArtinianRing R

end DartLean
