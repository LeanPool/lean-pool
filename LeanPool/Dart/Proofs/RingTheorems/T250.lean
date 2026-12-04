/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P63.Def
public import LeanPool.Dart.RingProperties.P76.Def
public import LeanPool.Dart.Proofs.Distributive.ChainRing
public import LeanPool.Dart.Proofs.RingProperties.P98.Def
public import LeanPool.Dart.Proofs.RingProperties.P101.Def

/-! # Database of Ring Theory logic entry 000250 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000250`: "ring is Artinian on the right AND ring is uniserial ring on the right
===> ring is essential socle on the right AND ring is simple socle on the right".

Raw DART: `hyps = ring_deduced("has",3,63) AND ring_deduced("has",3,76)`,
`concs = ring_deduced("has",3,101) AND ring_deduced("has",3,98)`. Every property here carries
side code `3` ("on the right"), so per this repo's side-code convention the whole statement is
`P63.right R ∧ P76.right R → P101.right R ∧ P98.right R`, i.e. it is literally the
left-handed statement "Artinian + uniserial ⟹ essential socle + simple socle" instantiated at
`Rᵐᵒᵖ` (`P.right R` unfolds to `P (Rᵐᵒᵖ)`).

## Chain (no SAT-listed dependency actually needed)

Both conjuncts turn out to be direct consequences of the two hypotheses alone, with no need to
compose other `T_<m>` theorems:

* **Essential socle from Artinian-ness alone** (`isEssential_socle_of_isArtinianRing`, added to
  `DartLean/Slop/Socle/Socle.lean`): for any nonzero ideal `K` of an Artinian ring, DCC produces an
  ideal `M` minimal among the nonzero ideals `≤ K`; minimality alone (comparability is not used)
  makes `M` an atom of the ideal lattice, hence a simple submodule inside both `socle R` and `K`.
  The uniserial hypothesis is not needed for this half at all.
* **Simple socle from Artinian + uniserial** (`isSimpleModule_socle_of_chain`, already in
  `DartLean/Slop/Distributive/ChainRing.lean`, developed there for `T269`): comparability
    upgrades the
  minimal nonzero ideal to a *minimum* nonzero ideal, so it is the *unique* atom and the socle
  (the join of the atoms) equals it exactly.

`isSimpleModule_socle_of_chain` needs `[Nontrivial R]` (the zero ring has no simple submodule at
all, since its socle is `⊥`); we take that hypothesis on `Rᵐᵒᵖ`, equivalently on `R`, and do not
flag it per this repo's convention that `Nontrivial` additions are never flagged. -/
@[dart_ring_theorem]
theorem T250 [Nontrivial R] : P63.right R ∧ P76.right R → P101.right R ∧ P98.right R := by
  rintro ⟨hart, hchain⟩
  have : IsArtinianRing Rᵐᵒᵖ := hart
  exact ⟨isEssential_socle_of_isArtinianRing Rᵐᵒᵖ, isSimpleModule_socle_of_chain (R := Rᵐᵒᵖ) hchain⟩

end DartLean
