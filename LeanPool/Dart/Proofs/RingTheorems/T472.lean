/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P158.Def
public import LeanPool.Dart.RingProperties.P41.Def

/-! # Database of Ring Theory logic entry 000472 -/

@[expose] public section

universe u

namespace DartLean

open P158

/-- A monoid in which every (von Neumann) regular element is unit-regular is Dedekind finite.

If `a * b = 1` then `a` is regular (`a * b * a = a`), so `a * u * a = a` for some unit `u`;
multiplying on the right by `b` collapses this to `a * u = 1`, which makes `a` the inverse of
`u`, hence a unit, and `b = u`. -/
theorem RegUReg.isDedekindFiniteMonoid {S : Type*} [Monoid S] (h : RegUReg S) :
    IsDedekindFiniteMonoid S := by
  refine ⟨?_⟩
  intro a b hab
  obtain ⟨u, hu⟩ := h a ⟨b, by rw [hab, one_mul]⟩
  have hau : a * (u : S) = 1 := by
    have := congrArg (· * b) hu
    simpa [mul_assoc, hab] using this
  have ha : a = ((u⁻¹ : Sˣ) : S) := by
    calc a = a * ((u : S) * ((u⁻¹ : Sˣ) : S)) := by rw [u.mul_inv, mul_one]
      _ = ((u⁻¹ : Sˣ) : S) := by rw [← mul_assoc, hau, one_mul]
  have hua : (u : S) * a = 1 := by rw [ha, u.mul_inv]
  have hb : b = (u : S) := by
    calc b = ((u : S) * a) * b := by rw [hua, one_mul]
      _ = (u : S) := by rw [mul_assoc, hab, mul_one]
  rw [hb, hua]

variable {R : Type u} [Ring R]

/-- DART `LOG_000472`: *"ring is IC ring `===>` ring is Dedekind finite."*

`PROP_000158` ⟹ `PROP_000041`, both side code `0`; both are `SymmetricRingProperty`s, so no
sidedness is involved.

The proof goes through the Khurana–Lam characterization already established in
`DartLean/Slop/RingProperties/P158/Def.lean`: `IC R` (= `ICMod R R`) implies every regular
element of `Module.End R R` is unit-regular (`ICMod.regUReg_end`), and
`Module.End R R ≃+* Rᵐᵒᵖ`, so every regular element of `Rᵐᵒᵖ` is unit-regular; unit-regularity
of regular elements gives Dedekind finiteness, and Dedekind finiteness of `Rᵐᵒᵖ` is Dedekind
finiteness of `R`.

The zero ring is vacuously both. -/
@[dart_ring_theorem]
theorem T472 : P158 R → P41 R := by
  dsimp [P158, P41]
  intro h
  have h1 : RegUReg (Module.End R R) := ICMod.regUReg_end h
  have h2 : RegUReg Rᵐᵒᵖ := RegUReg.of_mulEquiv (RingEquiv.moduleEndSelf R).symm.toMulEquiv h1
  have h3 : IsDedekindFiniteMonoid Rᵐᵒᵖ := RegUReg.isDedekindFiniteMonoid h2
  refine ⟨?_⟩
  intro a b hab
  have hop : MulOpposite.op b * MulOpposite.op a = 1 := by
    rw [← MulOpposite.op_mul, hab, MulOpposite.op_one]
  have := h3.mul_eq_one_symm hop
  apply MulOpposite.op_injective
  rw [MulOpposite.op_mul, MulOpposite.op_one]
  exact this

end DartLean
