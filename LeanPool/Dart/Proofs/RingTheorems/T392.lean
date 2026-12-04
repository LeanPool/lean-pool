/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Socle.MaxRingPrincipal
public import LeanPool.Dart.Proofs.RingProperties.P148.Def
public import LeanPool.Dart.RingProperties.P65.Def
public import LeanPool.Dart.RingProperties.P3.Def

/-! # Database of Ring Theory logic entry 000392 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000392`: *"ring is max ring on the right AND ring is principal ideal domain on the
right `===>` ring is simple."*

**Handedness.** `P148` (max ring) and `P65` (principal ideal domain) both carry DART side code
`3` ("on the right"); per this repo's left-handed convention both appear as `.left`, i.e.
`P148.left R` is "every nonzero *left* `R`-module has a maximal submodule" and `P65.left R` is
"`R` is a domain in which every *left* ideal is principal". `P3` (simple) is symmetric.

**Mathematical content.** This is Tuganbaev, *Rings Close to Regular*, Proposition 26.13(2)
(p. 218) — DART's own citation — read in the mirror.  The conclusion is *simple*, not *division
ring*: `k(x)[∂]` is a simple principal ideal domain that is not a division ring, and the
`Q ⧸ N ≅ R ⧸ m` argument that would force a division ring is **not** available, because a
maximal left ideal of a noncommutative ring can have zero core (in `k(x)[∂]`, `∂ · x - x · ∂ = 1`
is exactly the identity that defeats it).

Tuganbaev's argument instead fixes a nonzero *two-sided* ideal `D`, writes it as `D = R d` (it is
principal as a left ideal), and works inside `⋃ₙ R d⁻ⁿ`.  Here that module is built directly as
the colimit of `R --·d--> R --·d--> ⋯` (right multiplication by `d` is a map of *left* modules),
so no Ore condition, no Goldie theory and no ring of fractions are needed.  See
`DartLean/Slop/Socle/MaxRingPrincipal.lean`. -/
@[dart_ring_theorem]
theorem T392 : P148.left R ∧ P65.left R → P3 R := by
  dsimp [P148, P65, P3]
  rintro ⟨hmax, hdom, hpir⟩
  exact MaxRingPrincipal.isSimpleRing hmax

end DartLean
