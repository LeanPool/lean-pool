/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.RingProperties.P37.Def
public import LeanPool.Dart.Proofs.RingProperties.P53.Def
import Mathlib.Tactic.NoncommRing

/-! # Database of Ring Theory logic entry 000476 -/

@[expose] public section

namespace DartLean

namespace T476

variable {R : Type*} [Ring R]

/-- In a strongly connected ring (`P37`: the only idempotents are `0` and `1`) a left-invertible
element is a unit: if `w * a = 1` then `a * w` is idempotent, and it cannot be `0` (that would
force `a = a * (w * a) = (a * w) * a = 0`, hence `1 = w * a = 0`), so `a * w = 1`. -/
theorem isUnit_of_left_inverse [Nontrivial R]
    (hconn : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) {a w : R} (hw : w * a = 1) :
    IsUnit a := by
  have hidem : IsIdempotentElem (a * w) := by
    change a * w * (a * w) = a * w
    calc a * w * (a * w) = a * (w * a) * w := by noncomm_ring
      _ = a * w := by rw [hw]; noncomm_ring
  rcases hconn _ hidem with h | h
  · refine absurd ?_ (one_ne_zero (α := R))
    have ha : a = 0 := by
      calc a = a * (w * a) := by rw [hw, mul_one]
        _ = a * w * a := by rw [mul_assoc]
        _ = 0 := by rw [h, zero_mul]
    rw [← hw, ha, mul_zero]
  · exact ⟨⟨a, w, h, hw⟩, rfl⟩

/-- The key dichotomy. If `a` is weakly clean, `a - e - u = (1 - e) * r * a`, and the witnessing
idempotent `e` is `0` or `1` by strong connectedness, then:

* `e = 0` gives `a - u = r * a`, i.e. `(1 - r) * a = u`, so `a` is left invertible;
* `e = 1` gives `a - 1 - u = 0`, i.e. `a = 1 + u`, so `1 - a = -u` is a unit. -/
theorem isUnit_or_isUnit_one_sub [Nontrivial R]
    (hconn : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (hwc : ∀ a : R, ∃ e u r : R, IsIdempotentElem e ∧ IsUnit u ∧ a - e - u = (1 - e) * r * a)
    (a : R) : IsUnit a ∨ IsUnit (1 - a) := by
  obtain ⟨e, u, r, he, hu, heq⟩ := hwc a
  rcases hconn e he with rfl | rfl
  · refine Or.inl ?_
    obtain ⟨u₀, rfl⟩ := hu
    have heq' : a - (u₀ : R) = r * a := by simpa using heq
    have hkey : (1 - r) * a = (u₀ : R) := by
      rw [sub_mul, one_mul, ← heq']; abel
    refine isUnit_of_left_inverse hconn (w := (↑u₀⁻¹ : R) * (1 - r)) ?_
    rw [mul_assoc, hkey, u₀.inv_mul]
  · refine Or.inr ?_
    have ha : (1 : R) - a = -u := by
      have h0 : a - 1 - u = 0 := by simpa using heq
      apply eq_of_sub_eq_zero
      have hrw : (1 : R) - a - -u = -(a - 1 - u) := by abel
      rw [hrw, h0, neg_zero]
    rw [ha]
    exact hu.neg

end T476

variable {R : Type*} [Ring R]

/-- DART `LOG_000476`: *"ring is strongly connected AND ring is weakly clean `===>` ring is
local"*.

All three properties are `SymmetricRingProperty`s (`P37` = "the only idempotents are `0` and `1`",
`P53` = weakly clean in Šter's sense, `P23` = `IsLocalRing`), and every occurrence in the rule
carries DART side code `0`, so no sidedness question arises.

**Extra hypothesis `[Nontrivial R]` — DART's rule is false as stated for the zero ring.**
In `R = 0` the only idempotent is `0 = 1`, so `P37` holds vacuously, and every element is weakly
clean (`e = u = r = 0` works since `0 = 1`), so `P53` holds; but `IsLocalRing` extends
`Nontrivial`, so `P23` fails. This is the same zero-ring gap already recorded for `LOG_000380`,
`LOG_000239` and `LOG_000462`, and it is a defect in the upstream rule, not in the mathematics.

**Proof.** Weak cleanness of `a` gives `a - e - u = (1 - e) * r * a` with `e` idempotent and `u`
a unit; strong connectedness pins `e` to `0` or `1`. At `e = 1` the right-hand side vanishes, so
`a = 1 + u` and `1 - a = -u` is a unit. At `e = 0` we get `(1 - r) * a = u`, so `a` is left
invertible, and in a strongly connected ring a left-invertible element is a unit
(`T476.isUnit_of_left_inverse`: `a * w` is a nonzero idempotent, hence `1`). Applying this to `a`
with `b = 1 - a` is exactly `IsLocalRing.isUnit_or_isUnit_of_add_one`.

Note that unlike `LOG_000380` (exchange) this proof needs no Jacobson-radical detour: weak
cleanness hands over the required decomposition of `a` itself, not merely of the left ideal `Ra`.
-/
@[dart_ring_theorem]
theorem T476 [Nontrivial R] : P37 R ∧ P53 R → P23 R := by
  dsimp [P37, P53, P23]
  rintro ⟨hconn, hwc⟩
  refine { __ := ‹Nontrivial R›, isUnit_or_isUnit_of_add_one := fun {a b} hab => ?_ }
  have hb : b = 1 - a := by rw [← hab]; abel
  subst hb
  exact T476.isUnit_or_isUnit_one_sub hconn hwc a

/-- The converse of `T476`, which DART does not record: a local ring is strongly connected and
weakly clean. Strong connectedness is `T380`'s argument (`e + (1 - e) = 1`, so one of them is a
unit, and a unit idempotent is `1`). For weak cleanness note that a local ring is in fact *clean*
— take `r = 0`, so that the defining equation collapses to `a = e + u` — with `e = 0, u = a` if
`a` is a unit and `e = 1, u = -(1 - a)` otherwise. -/
theorem T476.converse (h : P23 R) : P37 R ∧ P53 R := by
  have hloc : IsLocalRing R := h
  have hunit_idem : ∀ e : R, IsIdempotentElem e → IsUnit e → e = 1 := fun e he hu =>
    hu.mul_left_cancel (by rw [mul_one]; exact he)
  refine ⟨fun e he => ?_, fun a => ?_⟩
  · rcases hloc.isUnit_or_isUnit_of_add_one (a := e) (b := 1 - e) (by abel) with hu | hu
    · exact Or.inr (hunit_idem e he hu)
    · exact Or.inl (sub_eq_self.mp (hunit_idem _ he.one_sub hu))
  · rcases hloc.isUnit_or_isUnit_of_add_one (a := a) (b := 1 - a) (by abel) with hu | hu
    · exact ⟨0, a, 0, IsIdempotentElem.zero, hu, by noncomm_ring⟩
    · exact ⟨1, -(1 - a), 0, IsIdempotentElem.one, hu.neg, by noncomm_ring⟩

/-- Strengthening of `LOG_000476` to an equivalence: over a nontrivial ring, strongly connected
and weakly clean together are *equivalent* to local. (DART records only the `===>` direction as
`LOG_000476`; it records the analogous statement with "exchange" in place of "weakly clean" as an
`<==>`, `LOG_000380`.) -/
theorem T476_iff [Nontrivial R] : P37 R ∧ P53 R ↔ P23 R :=
  ⟨T476, T476.converse⟩

end DartLean
