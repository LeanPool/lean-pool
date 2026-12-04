/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.RingProperties.P37.Def
public import LeanPool.Dart.Proofs.RingProperties.P47.Def
public import LeanPool.Dart.Proofs.RingTheorems.T378
public import LeanPool.Dart.Proofs.RingTheorems.T239

/-! # Database of Ring Theory logic entry 000380 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000380`: *"ring is exchange AND ring is strongly connected `<==>` ring is local"*.

All three properties are `SymmetricRingProperty`s (`P47` = exchange, `P37` = "the only idempotents
are `0` and `1`", `P23` = `IsLocalRing`), so no sidedness question arises.

**Extra hypothesis `[Nontrivial R]` — DART's rule is false as stated for the zero ring.**
In `R = 0` the exchange condition is vacuously satisfiable (`r = s = 0` works, as `0 = 1`) and the
only idempotent is `0 = 1`, so the left-hand side holds; but `IsLocalRing` extends `Nontrivial`,
so `P23` fails. This is exactly the same zero-ring gap already recorded for `LOG_000239` and
`LOG_000462`, and it is a defect in the upstream rule, not in the mathematics.

**Proof.** (⟹) An exchange ring is `I₀`/semipotent (`T378.i0_of_exchange`, Nicholson Prop. 1.9),
so `LOG_000239` (`T239`: `I₀` ∧ strongly connected ⟹ local) applies verbatim.
(←) In a local ring an idempotent `e` satisfies `e + (1 - e) = 1`, so `e` or `1 - e` is a unit;
a unit idempotent is `1`, giving `e = 1` or `e = 0`. And for `a + b = 1` one of `a, b` is a unit,
say `a` with inverse `u`; then `r := u`, `s := 0` gives `a * r = 1` and `b * s = 0`, both
idempotent with sum `1` (symmetrically if `b` is the unit). -/
@[dart_ring_theorem]
theorem T380 [Nontrivial R] : P47 R ∧ P37 R ↔ P23 R := by
  constructor
  · rintro ⟨hex, hconn⟩
    exact T239 ⟨T378.i0_of_exchange hex, hconn⟩
  · intro hloc
    have hloc' : IsLocalRing R := hloc
    -- a unit idempotent is `1`
    have hunit_idem : ∀ e : R, IsIdempotentElem e → IsUnit e → e = 1 := by
      intro e he hu
      exact hu.mul_left_cancel (by rw [mul_one]; exact he)
    constructor
    · -- exchange
      intro a b hab
      rcases hloc'.isUnit_or_isUnit_of_add_one hab with ha | hb
      · obtain ⟨u, hu⟩ := ha
        refine ⟨(↑u⁻¹ : R), 0, ?_, ?_, ?_⟩
        · rw [← hu]; simp [IsIdempotentElem]
        · simp [IsIdempotentElem]
        · rw [← hu]; simp
      · obtain ⟨u, hu⟩ := hb
        refine ⟨0, (↑u⁻¹ : R), ?_, ?_, ?_⟩
        · simp [IsIdempotentElem]
        · rw [← hu]; simp [IsIdempotentElem]
        · rw [← hu]; simp
    · -- strongly connected
      intro e he
      have hsum : e + (1 - e) = 1 := by abel
      rcases hloc'.isUnit_or_isUnit_of_add_one hsum with hu | hu
      · exact Or.inr (hunit_idem e he hu)
      · have h1 : (1 : R) - e = 1 := hunit_idem _ he.one_sub hu
        exact Or.inl (sub_eq_self.mp h1)

end DartLean
