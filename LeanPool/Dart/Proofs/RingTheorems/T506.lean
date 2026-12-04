/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.RingProperties.P8.Def
public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.Proofs.RingProperties.P166.Def

/-! # Database of Ring Theory logic entry 000506 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000506`: *"ring is commutative AND ring is domain AND ring is local `===>`
ring is `h`-local domain."*

All four properties (`P1`, `P8`, `P23`, `P166`) are `SymmetricRingProperty`s and DART records
side code `0` throughout, so no sidedness is involved.

**Proof.** `P166` unfolds (via `SymmetricRingProperty.ofCommRingProperty`) to
`∃ _ : IsMulCommutative R, IsDomain R ∧ IsHLocal R`. Commutativity is `P1` and the domain half
is `P8`, so only `IsHLocal R` has content, and for a local ring both of its clauses collapse
to the fact that there is exactly one maximal ideal:

* every ideal `I` with `⊥ ≠ I ≠ ⊤` is contained in only finitely many maximal ideals — the set
  of maximal ideals over `I` is a subset of the singleton `{maximalIdeal R}`
  (`IsLocalRing.eq_maximalIdeal`);
* every nonzero prime `P` lies below a *unique* maximal ideal — existence is
  `IsLocalRing.le_maximalIdeal` applied to `P.ne_top` (a prime ideal is proper), and uniqueness
  is again `IsLocalRing.eq_maximalIdeal`.

Note the hypotheses `I ≠ ⊥`, `P ≠ ⊥` are not used at all: a commutative local domain satisfies
the (stronger) unrestricted `h`-local conditions. `IsDomain` also gives `Nontrivial`, but
`IsLocalRing` already carries that.
-/
@[dart_ring_theorem]
theorem T506 : P1 R ∧ P8 R ∧ P23 R → P166 R := by
  dsimp [P1, P8, P23, P166]
  rintro ⟨hcomm, hdom, hloc⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine ⟨hcomm, hdom, ?_, ?_⟩
  · intro I _ _
    refine Set.Finite.subset (Set.finite_singleton (IsLocalRing.maximalIdeal R)) ?_
    rintro m ⟨hm, -⟩
    exact IsLocalRing.eq_maximalIdeal hm
  · intro P hP _
    refine ⟨IsLocalRing.maximalIdeal R,
      ⟨IsLocalRing.maximalIdeal.isMaximal R, IsLocalRing.le_maximalIdeal hP.ne_top⟩, ?_⟩
    rintro m ⟨hm, -⟩
    exact IsLocalRing.eq_maximalIdeal hm

end DartLean
