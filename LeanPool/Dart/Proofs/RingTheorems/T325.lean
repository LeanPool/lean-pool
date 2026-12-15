/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P34.Def
public import LeanPool.Dart.RingProperties.P125.Def
public import LeanPool.Dart.Proofs.RingProperties.P128.Def

/-! # Database of Ring Theory logic entry 000325 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000325`: "ring is 2-primal AND ring is Jacobson ===> ring is rad-nil".

`P125` (Jacobson) and `P128` (rad-nil) are both `commutative_only`
(`SymmetricRingProperty.ofCommRingProperty`), so the whole rule lives in the commutative world,
where it is just: for a commutative Jacobson ring, `J(R) = Nil(R)`. Indeed
`Nil(R) = radical ⊥` is a radical ideal, so `IsJacobsonRing` gives
`(Nil R).jacobson = Nil R`, whence `J(R) = (⊥).jacobson ≤ (Nil R).jacobson = Nil R`; the reverse
inclusion `radical I ≤ jacobson I` is `Ideal.radical_le_jacobson`.

**Finding for the DART cross-check: the `P34` (2-primal) hypothesis is not needed.** It is
discarded (`rintro ⟨-, ...⟩`) — commutative Jacobson alone suffices. This is not a defect in DART
so much as redundancy: every commutative ring is 2-primal (all its prime ideals are completely
prime), and both other properties already force commutativity, so the hypothesis is vacuous as
stated. The genuinely noncommutative statement "2-primal + Jacobson ⟹ `Nil(R) = J(R)`" cannot be
tested here because `P125`/`P128` are commutative-only in DART itself. -/
@[dart_ring_theorem]
theorem T325 : P34 R ∧ P125 R → P128 R := by
  dsimp [P34, P125, P128]
  rintro ⟨-, hcomm, hjac⟩
  refine ⟨hcomm, ?_⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hrad : (nilradical R).IsRadical := Ideal.radical_isRadical ⊥
  have h1 : (nilradical R).jacobson = nilradical R := hjac.out hrad
  have hle : (⊥ : Ideal R).jacobson ≤ nilradical R := by
    rw [← h1]
    exact Ideal.jacobson_mono bot_le
  have hge : nilradical R ≤ (⊥ : Ideal R).jacobson := Ideal.radical_le_jacobson
  have : Ring.jacobson R = nilradical R := by
    rw [← Ideal.jacobson_bot]
    exact le_antisymm hle hge
  rw [this]
  ext x
  simp [mem_nilradical]

end DartLean
