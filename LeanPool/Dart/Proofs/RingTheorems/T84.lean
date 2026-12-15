/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P78.Def
public import LeanPool.Dart.Proofs.QuasiFrobenius.PFRing

/-! # Database of Ring Theory logic entry 000084 -/

@[expose] public section

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- DART `LOG_000084`: *"ring is pseudo-Frobenius on the right `<==>` ring is Kasch on the right
**and** ring is self-injective on the right."*

`PROP_000078` (pseudo-Frobenius), `PROP_000081` (Kasch) and `PROP_000080` (self-injective) are all
recorded `symmetric: false`, so all three are plain `RingProperty`s written `.left`, per this
repo's left-handed convention. The rule is uniformly one-sided, so mirroring every
occurrence at once is faithful to DART. **Do not mirror only part of it**: the cross-handed
variant ("left self-injective + right Kasch ⟹ left PF") is a well-known *open problem*
(Nicholson–Yousif, *Quasi-Frobenius Rings*, Question 12, p. 291).

Since this repo defines `P78` as `P80 ∧ P103` (self-injective and finitely cogenerated — DART's
own definition of PF, condition (3) of Nicholson–Yousif Theorem 1.56), the self-injectivity
conjunct is shared by both sides and is discharged directly. What remains, in the presence of
left self-injectivity, is Osofsky's equivalence

> `R` is finitely cogenerated as a left module `↔` `R` is left Kasch,

and both directions live in `DartLean/Slop/QuasiFrobenius/PFRing.lean` as
`p78_left_iff_injective_and_kasch`, **fully proved** (the `⟹` direction via Utumi +
Nicholson semiperfectness and the Nakayama-permutation counting argument; the `←` direction via
`DartLean.hasFiniteUniformDimension_of_injective_of_kasch`, Osofsky's Tarski-counting finiteness
theorem, itself proved outright in that file).

**Universe note.** `P81`'s simple-module quantifier is pinned to `Type u`, `R`'s own universe, as
elsewhere in this repo (`DartLean/Slop/QuasiFrobenius/Kasch.lean`); this is no loss, since every
    simple left
`R`-module is isomorphic to some `R ⧸ m : Type u`. -/
@[dart_ring_theorem]
theorem T84 : P78.left R ↔ P81.left R ∧ P80.left R := by
  rw [p78_left_iff_injective_and_kasch]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

end DartLean
