/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P64.Def
public import LeanPool.Dart.Proofs.RingProperties.P91.Def
public import LeanPool.Dart.Proofs.RingProperties.P101.Def
public import LeanPool.Dart.Proofs.QuasiFrobenius.JohnsRing

/-! # Database of Ring Theory logic entry 000595 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000595`: *"ring is Noetherian on the right AND ring is dual on the right `===>` ring
is essential socle on the right."*

The hypothesis is exactly "`R` is a **right Johns ring**" (right Noetherian, every right ideal an
annihilator; Nicholson–Yousif, *Quasi-Frobenius Rings*, CUP 2003, Chapter 8), and the conclusion
is N&Y Theorem 8.7(4) (`CITE_000700`).

**Sides.** `P64`, `P91` and `P101` all carry DART side code `3`, mirrored uniformly to `.left`
per this repo's convention (which loses nothing, since `R ↦ Rᵐᵒᵖ` is onto up to
isomorphism): `R` left Noetherian + `R` left dual ⟹ the left socle is essential in `_R R`.

All of the mathematics lives in `DartLean/Slop/QuasiFrobenius/JohnsRing.lean`
(`isEssential_socle_of_johns`, following N&Y Lemma 8.6 and Lemma 8.7(2)(4) mirrored). -/
@[dart_ring_theorem]
theorem T595 : P64.left R ∧ P91.left R → P101.left R := by
  rintro ⟨hnoeth, hdual⟩
  have : IsNoetherianRing R := hnoeth
  exact isEssential_socle_of_johns (isLeftDualRing_iff.mp hdual)

end DartLean
