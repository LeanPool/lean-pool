/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P2.Def
public import LeanPool.Dart.Proofs.RingProperties.P12.Def
public import LeanPool.Dart.Proofs.RingProperties.P38.Def
public import LeanPool.Dart.Proofs.RingTheorems.T15

/-! # Database of Ring Theory logic entry 000193 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- Helper for `T193`, backward direction: a nontrivial, directly irreducible, strongly regular
ring is a division ring.

Let `a ≠ 0`. Von Neumann regularity gives `x` with `a = a * x * a`. Then `a * x` and `x * a` are
both idempotent, and reducedness makes every idempotent central
(`IsIdempotentElem.mul_comm_of_isReduced`), so direct irreducibility forces each of them to be `0`
or `1`. If `a * x = 0` then `a = (a * x) * a = 0`; if `x * a = 0` then `a = a * (x * a) = 0`. So
both equal `1` and `a` is a unit with inverse `x`. -/
theorem T193_isUnit_of_directlyIrreducible_of_stronglyRegular
    (hirr : ∀ e : R, IsIdempotentElem e → (∀ x : R, e * x = x * e) → e = 0 ∨ e = 1)
    (hreg : IsVonNeumannRegular R) (hred : IsReduced R) {a : R} (ha : a ≠ 0) :
    IsUnit a := by
  have := hred
  obtain ⟨x, hx⟩ := hreg a
  -- `a * x` is idempotent.
  have hax : IsIdempotentElem (a * x) := by
    change a * x * (a * x) = a * x
    calc a * x * (a * x) = (a * x * a) * x := by simp only [mul_assoc]
      _ = a * x := by rw [← hx]
  -- `x * a` is idempotent.
  have hxa : IsIdempotentElem (x * a) := by
    change x * a * (x * a) = x * a
    calc x * a * (x * a) = x * (a * x * a) := by simp only [mul_assoc]
      _ = x * a := by rw [← hx]
  have hax1 : a * x = 1 := by
    rcases hirr _ hax (IsIdempotentElem.mul_comm_of_isReduced hax) with h0 | h1
    · exact absurd (by rw [hx, h0, zero_mul]) ha
    · exact h1
  have hxa1 : x * a = 1 := by
    rcases hirr _ hxa (IsIdempotentElem.mul_comm_of_isReduced hxa) with h0 | h1
    · refine absurd ?_ ha
      calc a = a * x * a := hx
        _ = a * (x * a) := by rw [mul_assoc]
        _ = 0 := by rw [h0, mul_zero]
    · exact h1
  exact ⟨⟨a, x, hax1, hxa1⟩, rfl⟩

/-- DART `LOG_000193` (variety 1, equivalence):
"ring is division ring ↔ ring is directly irreducible AND ring is strongly regular".

`P2` is `IsDivisionRing` (nontrivial + every nonzero element a unit), `P38` is "every central
idempotent is `0` or `1`", and `P12` is von Neumann regularity together with `IsReduced`.

Forward (`⟹`): the `P12` half is exactly `T15` (`LOG_000015`). For `P38` we do not even need the
centrality hypothesis — `IsDivisionRing.toDivisionRing` makes `R` a `DivisionRing`, and in a
`GroupWithZero` *every* idempotent is `0` or `1` (`IsIdempotentElem.iff_eq_zero_or_one`).

Backward (`←`): reducedness makes idempotents central, so direct irreducibility applies to the
idempotents `a * x` and `x * a` produced by von Neumann regularity, and both must be `1`; hence
every nonzero `a` is a unit (`T193_isUnit_of_directlyIrreducible_of_stronglyRegular`).

**DaRT's nontriviality convention.** The zero ring satisfies `P38` and `P12` because its only
element is zero. The division-ring predicate `P2` includes `Nontrivial R`. The reverse implication
needs the explicit binder, and the forward implication gets nontriviality from `P2`.

Both `P2`, `P38` and `P12` are `SymmetricRingProperty`, so there is no sidedness caveat. No
commutativity is needed. -/
@[dart_ring_theorem]
theorem T193 [Nontrivial R] : P2 R ↔ P38 R ∧ P12 R := by
  constructor
  · intro h
    refine ⟨?_, T15 h⟩
    let _ := h.toDivisionRing
    exact fun e he _ ↦ IsIdempotentElem.iff_eq_zero_or_one.mp he
  · rintro ⟨hirr, hreg, hred⟩
    exact ⟨inferInstance, fun a ha ↦
      T193_isUnit_of_directlyIrreducible_of_stronglyRegular hirr hreg hred ha⟩

end DartLean
