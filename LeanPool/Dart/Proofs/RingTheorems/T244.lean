/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.Proofs.RingProperties.P101.Def
public import LeanPool.Dart.RingProperties.P80.Def
public import LeanPool.Dart.Proofs.Injectivity.SelfInjective
public import LeanPool.Dart.Proofs.RingProperties.P98.Def
public import LeanPool.Dart.RingProperties.P23.Def

/-! # Database of Ring Theory logic entry 000244 -/

@[expose] public section

namespace DartLean

namespace T244

variable {R : Type*} [CommRing R]

/-- The mathematical content of DART `LOG_000244`.

Write `S` for the socle. `S` is simple, hence an atom of the ideal lattice, hence nonzero.

*Claim*: any `a` that does not annihilate `S` is a unit. Indeed if `a * y = 0` for some `y ≠ 0`,
then `span {y} ≠ ⊥`, so essentiality of `S` gives `S ⊓ span {y} ≠ ⊥`, and since `S` is an atom
this forces `S ⊓ span {y} = S`, i.e. `S ≤ span {y} = R * y`. But then every `x ∈ S` is `r * y`
and `a * x = r * (a * y) = 0`, contradicting that `a` does not annihilate `S`. So `a` is a
non-zero-divisor, hence a unit by `isUnit_of_forall_mul_eq_zero`
(`DartLean/Slop/Injectivity/SelfInjective.lean`).

*Conclusion*: every non-unit annihilates `S`, so if `a + b = 1` with both non-units then
`x = (a + b) * x = 0` for every `x ∈ S`, contradicting `S ≠ ⊥`. Hence `R` is local. -/
private theorem core (hess : P101.left R) (hinj : P80.left R) (hsoc : P98.left R) :
    IsLocalRing R := by
  have hatom : IsAtom (Ring.socle R) := isSimpleModule_iff_isAtom.mp hsoc
  have hne : Ring.socle R ≠ ⊥ := hatom.1
  -- Any element not annihilating the socle is a unit.
  have hkey : ∀ a : R, (∃ x ∈ Ring.socle R, a * x ≠ 0) → IsUnit a := by
    rintro a ⟨x, hx, hax⟩
    refine isUnit_of_forall_mul_eq_zero hinj ?_
    intro y hy
    by_contra hy0
    have hspan : (Ideal.span {y} : Ideal R) ≠ ⊥ := by
      simpa [Ideal.span_singleton_eq_bot] using hy0
    have hmeet : Ring.socle R ⊓ Ideal.span {y} ≠ ⊥ := hess (Ideal.span {y}) hspan
    have heq : Ring.socle R ⊓ Ideal.span {y} = Ring.socle R :=
      ((hatom.le_iff).mp inf_le_left).resolve_left hmeet
    have hxle : x ∈ Ideal.span {y} := by
      exact (heq.ge hx).2
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hxle
    refine hax ?_
    rw [smul_eq_mul]
    calc a * (r * y) = r * (a * y) := by ring
      _ = 0 := by rw [hy, mul_zero]
  obtain ⟨x, hx, hx0⟩ := Submodule.ne_bot_iff _ |>.mp hne
  have hNT : Nontrivial R := nontrivial_of_ne x 0 hx0
  refine { __ := hNT, isUnit_or_isUnit_of_add_one := fun {a b} hab => ?_ }
  by_contra hcon
  push Not at hcon
  obtain ⟨hna, hnb⟩ := hcon
  have hann : ∀ c : R, ¬ IsUnit c → c * x = 0 := by
    intro c hc
    by_contra h0
    exact hc (hkey c ⟨x, hx, h0⟩)
  refine hx0 ?_
  calc x = (a + b) * x := by rw [hab, one_mul]
    _ = a * x + b * x := by ring
    _ = 0 := by rw [hann a hna, hann b hnb, add_zero]

end T244

variable {R : Type*} [Ring R]

/-- DART `LOG_000244` (`variety = 0`, `app = "ring"`, `active = true`):
*"ring is commutative AND ring is essential socle on the right AND ring is self-injective on the
right AND ring is simple socle on the right `===>` ring is local"*.

`PROP_000101`, `PROP_000080` and `PROP_000098` all carry side code `3` and are recorded
`symmetric: false`, so they are plain `RingProperty`s and appear as `.left R` — per this repo's
left-handed convention we do *not* flip to `Rᵐᵒᵖ` to chase DART's "on the right" wording.
(Here it is harmless anyway: commutativity is among the hypotheses, so the two readings agree.)
`PROP_000001` and `PROP_000023` are symmetric.

Nontriviality of `R`, which `IsLocalRing`
requires, follows from `PROP_000098`: a simple socle is a nonzero submodule of `R`. See
`T244.core` for the argument. -/
@[dart_ring_theorem]
theorem T244 : P1 R ∧ P101.left R ∧ P80.left R ∧ P98.left R → P23 R := by
  rintro ⟨hc, hess, hinj, hsoc⟩
  have : IsMulCommutative R := hc
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact T244.core hess hinj hsoc

end DartLean
