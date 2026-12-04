/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P3.Def
public import LeanPool.Dart.Proofs.RingProperties.P6.Def
public import LeanPool.Dart.Proofs.RingProperties.P29.Def

/-! # Database of Ring Theory logic entry 000206 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000206`: *"ring is simple ↔ ring is semiprimitive AND ring is top simple"*.

`P3` is `IsSimpleRing`, `P6` is `Ring.jacobson R = ⊥` (semiprimitive) and `P29` is
`IsSimpleRing (R ⧸ Ring.jacobson R)` (top simple).  All three are `SymmetricRingProperty`s, so
the statement is the plain two-sided equivalence with no `.left`/`.right` bookkeeping.

Proof.
* (⟹) `Ring.jacobson R` is a two-sided ideal (`Ring.instIsTwoSidedJacobson`), so simplicity of `R`
  forces it to be `⊥` or `⊤` (`isSimpleRing_iff_isTwoSided_imp`); `⊤` is impossible because a
  simple ring is nontrivial and `Ring.jacobson_lt_top` then gives `J(R) < ⊤`.  Hence `J(R) = ⊥`,
  and `R ⧸ J(R) ≃+* R ⧸ ⊥ ≃+* R` is simple.
* (←) Semiprimitivity gives `J(R) = ⊥`, so the same chain of ring isomorphisms transports
  simplicity of `R ⧸ J(R)` back to `R`.

Nontriviality is carried by `IsSimpleRing` on either `R` or `R ⧸ J(R)`. -/
@[dart_ring_theorem]
theorem T206 : P3 R ↔ P6 R ∧ P29 R := by
  dsimp [P3, P6, P29]
  constructor
  · intro h
    have hnt : Nontrivial R := (isSimpleRing_iff_isTwoSided_imp.mp h).1
    have hJ : Ring.jacobson R = ⊥ := by
      rcases (isSimpleRing_iff_isTwoSided_imp.mp h).2 (Ring.jacobson R) inferInstance with hb | ht
      · exact hb
      · exact absurd ht (Ring.jacobson_lt_top R).ne
    exact ⟨hJ, IsSimpleRing.of_ringEquiv
      ((Ideal.quotEquivOfEq hJ).trans (RingEquiv.quotientBot R)).symm h⟩
  · rintro ⟨hJ, hs⟩
    exact IsSimpleRing.of_ringEquiv
      ((Ideal.quotEquivOfEq hJ).trans (RingEquiv.quotientBot R)) hs

end DartLean
