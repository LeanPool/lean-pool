/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P2.Def
public import LeanPool.Dart.Proofs.RingProperties.P14.Def
public import LeanPool.Dart.RingProperties.P37.Def

/-! # Database of Ring Theory logic entry 000192 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000192`: *"ring is division ring ↔ ring is strongly connected AND ring is von
Neumann regular."*

All three properties are `symmetric` in DART (`P2`, `P37`, `P14` are all
`SymmetricRingProperty`), so there is no sidedness to disambiguate here.

**(⟹)** `IsDivisionRing.toDivisionRing` turns the hypothesis into a `DivisionRing R` structure
on the ambient ring; then `IsIdempotentElem.iff_eq_zero_or_one` (a `GroupWithZero` fact) gives
`P37`, and `mul_inv_cancel₀` gives `a = a * a⁻¹ * a` for `P14`.

**(←)** Let `a ≠ 0` and pick `y` with `a = a * y * a`. Then `a * y` and `y * a` are both
idempotent: `(a * y) * (a * y) = (a * y * a) * y = a * y`, and symmetrically
`(y * a) * (y * a) = y * (a * y * a) = y * a`. Strong connectedness forces each to be `0` or `1`;
`a * y = 0` would give `a = a * y * a = 0` and `y * a = 0` would give `a = a * (y * a) = 0`, both
contradicting `a ≠ 0`. So `a * y = y * a = 1` and `a` is a unit.

**Extra hypothesis: `[Nontrivial R]`.** DART's rule as stated does not mention nonzeroness, but
the `←` direction is literally false without it. In the zero ring the only idempotent is
`0 = 1`, so `P37` holds, and `P14` holds with `y = 0`; but this repo's `P2` bundles
`Nontrivial R` (matching the standard convention that a division ring has `1 ≠ 0`), so the zero
ring satisfies the right-hand side and not the left. DART's own phrasing of `PROP_000002` ("all
nonzero elements are units") is likewise vacuously true in the zero ring, so this is a
convention mismatch about whether the trivial ring counts as a division ring rather than a
genuine error in the rule. `P2/Def.lean` is a shared, reviewed definition, so it is left
untouched and the nontriviality is carried as an explicit hypothesis instead. The `⟹` direction
does not need it (it supplies `Nontrivial R` itself). -/
@[dart_ring_theorem]
theorem T192 [Nontrivial R] : P2 R ↔ P37 R ∧ P14 R := by
  dsimp [P2, P37, P14]
  constructor
  · intro h
    let _ := h.toDivisionRing
    refine ⟨fun e he ↦ IsIdempotentElem.iff_eq_zero_or_one.mp he, fun a ↦ ⟨a⁻¹, ?_⟩⟩
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rw [mul_inv_cancel₀ ha, one_mul]
  · rintro ⟨hidem, hvnr⟩
    refine ⟨inferInstance, fun a ha ↦ ?_⟩
    obtain ⟨y, hy⟩ := hvnr a
    have hay : a * y = 1 := by
      have : IsIdempotentElem (a * y) := by
        have hre : a * y * (a * y) = (a * y * a) * y := by simp [mul_assoc]
        change a * y * (a * y) = a * y
        rw [hre, ← hy]
      rcases hidem _ this with h0 | h1
      · exact absurd (by rw [hy, h0, zero_mul]) ha
      · exact h1
    have hya : y * a = 1 := by
      have : IsIdempotentElem (y * a) := by
        have hre : y * a * (y * a) = y * (a * y * a) := by simp [mul_assoc]
        change y * a * (y * a) = y * a
        rw [hre, ← hy]
      rcases hidem _ this with h0 | h1
      · exact absurd (by rw [hy, mul_assoc, h0, mul_zero]) ha
      · exact h1
    exact ⟨⟨a, y, hay, hya⟩, rfl⟩

end DartLean
