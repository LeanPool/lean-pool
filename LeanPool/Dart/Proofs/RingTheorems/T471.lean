/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P157.Def
public import LeanPool.Dart.Proofs.RingProperties.P158.Def

/-! # Database of Ring Theory logic entry 000471 -/

@[expose] public section

universe u

namespace DartLean

open P158

variable {R : Type u} [Ring R]

/-- The converse of `ICMod.regUReg_end` at `M = R`: if every regular element of the ring `R` is
unit-regular, then `R` is an IC ring.

`Module.End R R ≃+* Rᵐᵒᵖ` and `RegUReg` is stable under passing to the opposite monoid (the
condition `a * x * a = a` is palindromic), so `RegUReg R` gives `RegUReg (Module.End R R)`, and
`RegUReg.icMod` finishes. -/
theorem P158.regUReg_ic (h : RegUReg R) : IC R :=
  RegUReg.icMod (RegUReg.of_mulEquiv (RingEquiv.moduleEndSelf R).toMulEquiv (RegUReg.op h))

/-- DART `LOG_000471`: *"ring is UGP ring on the left `===>` ring is IC ring."*

`PROP_000157` (side code `2`, "on the left") ⟹ `PROP_000158` (side code `0`).

**Sidedness.** `P157` is a plain `RingProperty` and, per this repo's left-handed convention, its
`toPred` is the *left* UGP condition (`Ra = Rb → a = u * b` with `u` a unit); DART's own
sentence is the right-handed one. Since DART's hypothesis here carries side code `2` and the
repo mirrors sides, the faithful statement is `P157.left R → P158 R`. `P158` is symmetric, so
the conclusion needs no side. (The right-handed version follows by instantiating at `Rᵐᵒᵖ`.)

**Proof.** By Khurana–Lam it suffices to show every regular element of `R` is unit-regular.
Let `a * x * a = a`. Then the principal left ideals `Ra` and `R(xa)` coincide: `r(xa) = (rx)a`,
and conversely `ra = (ra)(xa)`. UGP therefore produces a unit `u` with `a = u * (x * a)`, i.e.
`u⁻¹ * a = x * a`, whence `a * u⁻¹ * a = a * (x * a) = a`, so `u⁻¹` is the required unit.
-/
@[dart_ring_theorem]
theorem T471 : P157.left R → P158 R := by
  dsimp [P157, P158]
  intro hugp
  apply P158.regUReg_ic
  rintro a ⟨x, hx⟩
  have hset : {y : R | ∃ r : R, y = r * a} = {y : R | ∃ r : R, y = r * (x * a)} := by
    ext y
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨r * a, by rw [mul_assoc, ← mul_assoc a x a, hx]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r * x, by rw [mul_assoc]⟩
  obtain ⟨u, hu, hau⟩ := hugp a (x * a) hset
  obtain ⟨v, rfl⟩ := hu
  refine ⟨v⁻¹, ?_⟩
  have hva : ((v⁻¹ : Rˣ) : R) * a = x * a := by
    conv_lhs => rw [hau]
    rw [Units.inv_mul_cancel_left]
  rw [mul_assoc, hva, ← mul_assoc, hx]

end DartLean
