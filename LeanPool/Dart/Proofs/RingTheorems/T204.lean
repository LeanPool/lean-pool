/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P64.Def
public import LeanPool.Dart.RingProperties.P70.Def
public import LeanPool.Dart.RingProperties.P71.Def

/-! # Database of Ring Theory logic entry 000204 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000204`: "ring is Noetherian on the right AND ring is semihereditary on the right
⟹ ring is hereditary on the right".

`P64` (Noetherian, `IsNoetherianRing`), `P71` (semihereditary) and `P70` (hereditary) are all
plain, non-symmetric `RingProperty`s, so the sidedness is real content; every one of them is
    stated in its Mathlib-default *left*-handed reading, which is
DART's rule with "right" replaced by "left" throughout. The right-handed instance of DART's rule
is `T204` applied at `R := Rᵐᵒᵖ` (spelled out as `T204'` below).

The proof is the classical one and needs nothing beyond DART's hypotheses: over a left Noetherian
ring *every* left ideal is finitely generated (`IsNoetherian.noetherian`), so the semihereditary
hypothesis — "every finitely generated left ideal is projective" — already applies to all left
ideals, which is exactly left hereditary.

Note this is the easy, Noetherian form of "semihereditary + chain condition ⟹ hereditary". The
sibling rule `LOG_000190` (`DartLean/Slop/RingTheorems/T190.lean`) has *semiprimary* in place of
Noetherian and genuinely needs Bass's Theorem P (flat ⟹ projective over a left perfect ring) plus
a directed-colimit argument. Here the Noetherian hypothesis makes
the colimit/compactness step vacuous, so no such machinery is required. -/
@[dart_ring_theorem]
theorem T204 : P64.left R ∧ P71.left R → P70.left R := by
  rintro ⟨hnoeth, hsh⟩
  -- `hnoeth : IsNoetherianRing R`, `hsh : ∀ I : Ideal R, I.FG → Module.Projective R I`
  replace hnoeth : IsNoetherianRing R := hnoeth
  replace hsh : ∀ I : Ideal R, I.FG → Module.Projective R I := hsh
  change ∀ I : Ideal R, Module.Projective R I
  exact fun I => hsh I (IsNoetherian.noetherian I)

/-- The right-handed reading of `LOG_000204`, exactly as DART states it: it is `T204`
instantiated at `Rᵐᵒᵖ`, since `P.right R` is definitionally `P.left Rᵐᵒᵖ`. -/
theorem T204' : P64.right R ∧ P71.right R → P70.right R :=
  T204 (R := Rᵐᵒᵖ)

end DartLean
