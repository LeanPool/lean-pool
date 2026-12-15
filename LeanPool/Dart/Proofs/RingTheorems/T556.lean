/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.Proofs.RingProperties.P50.Def
public import LeanPool.Dart.Proofs.RingProperties.P177.Def
public import LeanPool.Dart.Proofs.Socle.SemiArtinian

/-! # Database of Ring Theory logic entry 000556 -/

@[expose] public section

universe u

namespace DartLean

open MulOpposite


/-- DART `LOG_000556`: *"ring is commutative AND ring is semi-Artinian on the right `===>`
ring is semiregular."*

**Sidedness.** `P1` and `P50` are `SymmetricRingProperty`s (side code `0`); `P177`
("semi-Artinian") is a plain `RingProperty` carried by DART with side code `3` ("on the right"),
which is this repo's `.right` directly (`.right := toPred Rᵐᵒᵖ`; see the corrected note in
`T417`'s docstring). Since the ambient hypothesis is commutativity the two sides coincide anyway
(`RingProperty.left_iff_right_of_isMulCommutative`), so the choice is not load-bearing here — but
`.right` is what literally matches DART's side code, and the proof converts to `.left` internally.

**Mathematical content.** `P50` ("semiregular") is the conjunction of

* `LiftRad R` — idempotents of `R ⧸ J(R)` lift to `R`, and
* `P14 (R ⧸ J(R))` — the quotient is von Neumann regular.

Both halves hold for semi-Artinian rings, and **neither of them uses DART's commutativity
hypothesis for the first half**: `J(R)` is nil (`T555` + constant sequences) and idempotents
lift along nil ideals (`exists_isIdempotentElem_eq_of_ker_isNilpotent`).  The second half is
proved here only in the commutative case, via "every prime of a commutative semi-Artinian ring
is maximal" (`isMaximal_of_isPrime_of_semiArtinian`); the general noncommutative statement
(Nastasescu–Popescu; Baccella) is not formalized. -/
@[dart_ring_theorem]
theorem T556 {R : Type u} [Ring R] : P1 R ∧ P177.right R → P50 R := by
  rintro ⟨hcomm, hsa0⟩
  have hsa : P177.left R := (RingProperty.left_iff_right_of_isMulCommutative hcomm).mpr hsa0
  dsimp [P1, P177, P50, RingProperty.left] at hcomm hsa ⊢
  have hnil : ∀ a ∈ RingHom.ker (Ideal.Quotient.mk (Ring.jacobson R)), IsNilpotent a := by
    intro a ha
    rw [Ideal.mk_ker] at ha
    exact isNilpotent_of_mem_jacobson_of_semiArtinian hsa ha
  refine ⟨?_, ?_⟩
  · -- `LiftRad R`: idempotents lift along the nil ideal `J(R)`
    intro x hx
    obtain ⟨e, he, hfe⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent
      (Ideal.Quotient.mk (Ring.jacobson R)) hnil _ ⟨x, rfl⟩ hx
    exact ⟨e, he, hfe⟩
  · -- `R ⧸ J(R)` is von Neumann regular
    let _ : CommRing R := IsMulCommutative.instCommRing
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨y, hy⟩ := exists_sub_mul_mem_jacobson_of_semiArtinian hsa x
    refine ⟨Ideal.Quotient.mk _ y, ?_⟩
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq]
    exact hy

end DartLean
