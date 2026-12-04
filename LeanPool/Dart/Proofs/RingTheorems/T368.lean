/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P8.Def
public import LeanPool.Dart.Proofs.RingProperties.P139.Def

/-! # Database of Ring Theory logic entry 000368 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000368`: *"ring is domain AND ring is universally Japanese `===>` ring is N-2."*

All three properties are `SymmetricRingProperty`s (`P8` is `IsDomain`; `P138` and `P139` are
built with `ofCommRingProperty`), so no sidedness bookkeeping is needed.

**Proof.** Unfolding, `P139 R` says: `R` is commutative and *every* finite-type `R`-algebra which
is a domain is Japanese (N-2).  `P138 R` says: `R` is commutative, a domain, and Japanese.  So the
implication is just the instantiation of the universally-Japanese condition at the `R`-algebra
`A := R` itself — which is of finite type over itself (`Algebra.FiniteType.self`) and is a domain
by the `P8` hypothesis.  The commutativity witness needed by `P138` is taken verbatim from
`P139`'s, so the two `IsMulCommutative.instCommRing` instances agree definitionally. -/
@[dart_ring_theorem]
theorem T368 : P8 R ∧ P139 R → P138 R := by
  dsimp [P8, P138, P139]
  rintro ⟨hdom, hcomm, hJ⟩
  refine ⟨hcomm, hdom, ?_⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact hJ R inferInstance hdom

end DartLean
