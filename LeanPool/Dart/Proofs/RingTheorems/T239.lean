/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P48.Def
public import LeanPool.Dart.RingProperties.P37.Def
public import LeanPool.Dart.RingProperties.P23.Def

import LeanPool.Dart.Proofs.Radicals.JacobsonIdempotent

/-! # Database of Ring Theory logic entry 000239 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- The mathematical content of DART `LOG_000239`, *given* that `R` is nontrivial.

`P48` ("`I₀`"/semipotent) says every left ideal not contained in `J(R)` contains a nonzero
idempotent; `P37` ("strongly connected") says the only idempotents are `0` and `1`. Together:
every left ideal `I ⊄ J(R)` contains a nonzero idempotent, which must be `1`, so `I = ⊤`.

Applied to `I = span {a}` for `a ∉ J(R)` this gives `x * a = 1` for some `x`. That `x` is itself
outside `J(R)` — otherwise `mem_jacobson_iff_isUnit` at `(y, z) = (-1, a)` would make
`1 + (-1) * x * a = 0` a unit, impossible in a nontrivial ring — so symmetrically `y * x = 1` for
some `y`, whence `a = (y * x) * a = y * (x * a) = y` and `a * x = 1` too. So every element
outside `J(R)` is a unit, and for `a + b = 1` either `a ∉ J(R)` (so `a` is a unit) or `a ∈ J(R)`
(so `b = 1 + (-a)` is a unit by quasi-regularity). That is exactly `IsLocalRing R`. -/
private theorem T239_core [Nontrivial R] (h48 : P48 R) (h37 : P37 R) :
    IsLocalRing R := by
  -- Any element outside `J(R)` is left-invertible.
  have hspan : ∀ a : R, a ∉ Ring.jacobson R → ∃ x : R, x * a = 1 := by
    intro a ha
    obtain ⟨e, he, hidem, hne⟩ := h48 (Ideal.span {a})
      (fun hle => ha (hle (Ideal.mem_span_singleton_self a)))
    rcases h37 e hidem with rfl | rfl
    · exact absurd rfl hne
    · obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.mp he
      rw [smul_eq_mul] at hx
      exact ⟨x, hx⟩
  -- Hence it is a unit.
  have key : ∀ a : R, a ∉ Ring.jacobson R → IsUnit a := by
    intro a ha
    obtain ⟨x, hx⟩ := hspan a ha
    have hxJ : x ∉ Ring.jacobson R := by
      intro hxj
      have hu := mem_jacobson_iff_isUnit.mp hxj (-1) a
      rw [show (1 : R) + (-1) * x * a = 1 - x * a by noncomm_ring, hx, sub_self] at hu
      exact not_isUnit_zero hu
    obtain ⟨y, hy⟩ := hspan x hxJ
    have hay : a = y := by
      calc a = 1 * a := (one_mul a).symm
        _ = y * x * a := by rw [hy]
        _ = y * (x * a) := mul_assoc y x a
        _ = y := by rw [hx, mul_one]
    exact ⟨⟨a, x, by rw [hay]; exact hy, hx⟩, rfl⟩
  exact
    { __ := ‹Nontrivial R›
      isUnit_or_isUnit_of_add_one := fun {a b} hab => by
        by_cases ha : a ∈ Ring.jacobson R
        · refine Or.inr ?_
          have hb : b = 1 + -a := by rw [← hab]; abel
          rw [hb]
          simpa using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp (neg_mem ha) 1
        · exact Or.inl (key a ha) }

/-- DART `LOG_000239` (`variety = 0`, `app = "ring"`, `active = true`):
*"ring is $I_0$ AND ring is strongly connected `===>` ring is local"*.

All three properties are symmetric (`side = 0`), so no `.left`/`.right` suffixes appear.

**Accuracy note.** As literally stated this rule is *false for the zero ring*, and that is the
only gap left below: `P48` and `P37` both hold vacuously in the trivial ring (`J(R) = ⊤`, so no
ideal escapes it; and `0 = 1` is its only idempotent), while `IsLocalRing` — DART's `PROP_000023`
— requires `Nontrivial`. The `[Nontrivial R]` hypothesis is therefore ours, not DART's;
everything else in the rule is proved unconditionally in `T239_core`. -/
@[dart_ring_theorem]
theorem T239 [Nontrivial R] : P48 R ∧ P37 R → P23 R := by
  rintro ⟨h48, h37⟩
  exact T239_core h48 h37

end DartLean
