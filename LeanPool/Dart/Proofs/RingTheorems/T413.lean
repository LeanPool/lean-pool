/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P22.Def
public import LeanPool.Dart.Proofs.RingProperties.P128.Def

/-! # Database of Ring Theory logic entry 000413 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000413`: commutative + rad-nil ⟹ nil radical.

`P128` ("rad-nil") states `J(R) = Nil(R)` as a set equality; `P22` ("nil radical") is the single
inclusion `J(R) ⊆ Nil(R)`.  So this is the forward projection of the set equality; the
commutativity hypothesis is not needed beyond the one already bundled inside `P128`. -/
@[dart_ring_theorem]
theorem T413 : P1 R ∧ P128 R → P22 R := by
  dsimp [P1, P128, P22]
  rintro ⟨-, h⟩
  obtain ⟨hcomm, hset⟩ := h
  intro x hx
  simpa using (Set.ext_iff.mp hset x).mp hx

/-- The converse of `T413`, which DaRT does **not** record: commutative + nil radical ⟹ rad-nil.

In a commutative ring `Nil(R) ⊆ J(R)` always holds (a nilpotent lies in every prime ideal, a
fortiori in every maximal ideal), so the single inclusion `P22` upgrades for free to the set
equality `P128`.  Since DaRT flags `PROP_000128` `commutative_only`, this means `PROP_000022` and
`PROP_000128` are *equivalent* on the entire domain where `PROP_000128` may be asked — see
`T413_iff`. -/
theorem T413_converse : P1 R ∧ P22 R → P128 R := by
  dsimp [P1, P22, P128]
  rintro ⟨hcomm, h⟩
  refine ⟨hcomm, ?_⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  ext x
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  refine ⟨h x, fun hx => ?_⟩
  have hmem : x ∈ Ring.jacobson R := by
    refine Ring.mem_jacobson_iff.mpr fun y => ?_
    obtain ⟨n, hn⟩ := hx
    have hn' : IsNilpotent (-(x * y)) := ⟨n, by rw [neg_pow, mul_pow, hn, zero_mul, mul_zero]⟩
    simpa [sub_neg_eq_add, add_comm] using hn'.isUnit_one_sub
  exact hmem

/-- `PROP_000022` and `PROP_000128` agree on commutative rings.  As `PROP_000128` is flagged
`commutative_only` in DaRT, the two properties are indistinguishable everywhere DaRT allows the
latter to be asked. -/
theorem T413_iff (hcomm : P1 R) : P22 R ↔ P128 R :=
  ⟨fun h => T413_converse ⟨hcomm, h⟩, fun h => T413 ⟨hcomm, h⟩⟩

end DartLean
