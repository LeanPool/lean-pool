/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Valuation.Kaplansky
public import LeanPool.Dart.Proofs.RingProperties.P165.Def
public import LeanPool.Dart.Proofs.RingProperties.P168.Def

/-! # Database of Ring Theory logic entry 000505 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000505`: *"ring is almost maximal valuation ring `===>` ring is FGC."*

Both `P165` (almost maximal valuation ring) and `P168` (FGC) are `SymmetricRingProperty`s built
with `ofCommRingProperty`, DART side code `0` on both, so no sidedness is involved.

This is Kaplansky, *Modules over Dedekind rings and valuation rings*, Trans. AMS **72** (1952),
Theorem 12, in the corrected form of Gill, *Almost maximal valuation rings*, J. London Math. Soc.
(2) **4** (1971) 140-146, Theorem (ii) ⟹ (iv) (= Brandal, LNM 723, Theorem 4.2; = Matlis,
*Decomposable modules*, Trans. AMS **125** (1966), Lemma 5.5).  The whole proof lives in
`DartLean/Slop/Valuation/Kaplansky.lean` as `Kaplansky.isFGCRing_of_isAlmostMaximalValuation`; see
    the
module docstring there for the route (Gill's Proposition 1, Lemma 2 and Lemma 3, Klatt-Levy's
self-injectivity criterion for the total quotient ring, and Baer's criterion). -/
@[dart_ring_theorem]
theorem T505 : P165 R → P168 R := by
  dsimp [P165, P168]
  rintro ⟨hcomm, hamv⟩
  refine ⟨hcomm, ?_⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact Kaplansky.isFGCRing_of_isAlmostMaximalValuation hamv

end DartLean
