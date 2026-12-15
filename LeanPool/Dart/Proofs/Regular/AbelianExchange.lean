/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Regular.StableRange


/-!
# Abelian exchange rings have stable range 1

This file proves, by a direct computation with the two central idempotents produced by the
exchange condition, that

> an exchange ring all of whose idempotents are central has stable range 1.

This is the substantive input of DART `LOG_000197` (`RingTheorems/T197`).  The usual route in the
literature goes through W. K. Nicholson, *Lifting idempotents and exchange rings*, Trans. Amer.
Math. Soc. **229** (1977), 269–278 (an exchange ring with central idempotents has `R ⧸ J(R)`
strongly regular), followed by "strongly regular ⟹ unit regular ⟹ stable range 1".  The proof
below bypasses strong regularity entirely — no Jacobson radical, no von Neumann regularity, no
Zorn — so the `J(R) = ⊥` that the reduction to `R ⧸ J(R)` supplies is not needed at all.

The argument: given `x * a + b = 1`, apply the exchange condition to the pair `(x * a, b)` to get
idempotents `e = x * a * r` and `f = b * s` with `e + f = 1`.  Both are central, so `R` is the
product of the corners `eR` and `fR`, and

* `b * f` is invertible in the corner `fR` (right inverse `s * f`; abelian rings are Dedekind
  finite, so the inverse is two-sided);
* `a * e` is invertible in the corner `eR` (from `(x * e) * ((a * e) * (r * e)) = e`, again made
  two-sided by Dedekind finiteness).

Correcting only in the `f`-corner, with `y := ((1 - a) * f) * (s * f)`, gives `y * b = (1 - a) * f`
and hence `a + y * b = a * e + (1 - e)`, which is a unit of `R`: it is `a * e` on the `e`-corner
and the identity on the `f`-corner.
-/

@[expose] public section

namespace DartLean.AbelianExchange

universe u

variable {R : Type u} [Ring R]

/-- Corner multiplication for a **central** idempotent: `(u * e) * (v * e) = (u * v) * e`. -/
theorem mul_corner {e : R} (hcen : ∀ z : R, e * z = z * e) (hee : e * e = e) (u v : R) :
    (u * e) * (v * e) = (u * v) * e := by
  calc (u * e) * (v * e) = u * (e * v) * e := by noncomm_ring
    _ = u * (v * e) * e := by rw [hcen v]
    _ = (u * v) * (e * e) := by noncomm_ring
    _ = (u * v) * e := by rw [hee]

/-- In an abelian ring a one-sided inverse *inside a corner* is two-sided: if `u * v = e` for an
idempotent `e` with `u`, `v` in the corner (`u * e = u`, `v * e = v`), then `v * u = e`.

The proof adds the complementary idempotent to both factors and uses Dedekind finiteness of the
whole ring (`isDedekindFiniteMonoid_of_isAbelianRing`), so no corner-ring structure is needed. -/
theorem mul_eq_of_mul_eq_of_isIdempotentElem (hab : IsAbelianRing R) {e u v : R}
    (he : IsIdempotentElem e) (huv : u * v = e) (hu : u * e = u) (hv : v * e = v) :
    v * u = e := by
  have hdf := isDedekindFiniteMonoid_of_isAbelianRing hab
  have hcen : ∀ z : R, e * z = z * e := hab e he
  have hu' : u * (1 - e) = 0 := by rw [mul_sub, mul_one, hu, sub_self]
  have hv' : v * (1 - e) = 0 := by rw [mul_sub, mul_one, hv, sub_self]
  have heu : (1 - e) * u = 0 := by rw [sub_mul, one_mul, hcen u, hu, sub_self]
  have hev : (1 - e) * v = 0 := by rw [sub_mul, one_mul, hcen v, hv, sub_self]
  have hone : (u + (1 - e)) * (v + (1 - e)) = 1 := by
    calc (u + (1 - e)) * (v + (1 - e))
        = u * v + u * (1 - e) + (1 - e) * v + (1 - e) * (1 - e) := by noncomm_ring
      _ = e + (1 - e) := by rw [huv, hu', hev, (he.one_sub).eq]; abel
      _ = 1 := by abel
  have hrev := hdf.mul_eq_one_symm hone
  have hexp : (v + (1 - e)) * (u + (1 - e))
      = v * u + v * (1 - e) + (1 - e) * u + (1 - e) * (1 - e) := by noncomm_ring
  rw [hexp, hv', heu, (he.one_sub).eq] at hrev
  have h9 : v * u + (1 - e) = 1 := by simpa using hrev
  simpa using eq_sub_of_add_eq h9

/-- If `u` is invertible in the corner cut out by an idempotent `e` in an abelian ring
(`u * e = u` and `u * v = e`), then `u + (1 - e)` is a unit of `R`: it is `u` on the `e`-corner
and the identity on the complementary corner. -/
theorem isUnit_add_one_sub_of_mul_eq (hab : IsAbelianRing R) {e u v : R}
    (he : IsIdempotentElem e) (huv : u * v = e) (hu : u * e = u) :
    IsUnit (u + (1 - e)) := by
  have hdf := isDedekindFiniteMonoid_of_isAbelianRing hab
  have hee : e * e = e := he.eq
  have hcen : ∀ z : R, e * z = z * e := hab e he
  refine isUnit_of_mul_eq_one_of_isDedekindFinite hdf (v := v * e + (1 - e)) ?_
  have h1 : u * (v * e) = e := by rw [← mul_assoc, huv, hee]
  have h2 : u * (1 - e) = 0 := by rw [mul_sub, mul_one, hu, sub_self]
  have h3 : (1 - e) * (v * e) = 0 := by
    calc (1 - e) * (v * e) = v * e - e * v * e := by noncomm_ring
      _ = v * e - v * e * e := by rw [hcen v]
      _ = v * e - v * (e * e) := by noncomm_ring
      _ = 0 := by rw [hee, sub_self]
  calc (u + (1 - e)) * (v * e + (1 - e))
      = u * (v * e) + u * (1 - e) + (1 - e) * (v * e) + (1 - e) * (1 - e) := by noncomm_ring
    _ = e + (1 - e) := by rw [h1, h2, h3, (he.one_sub).eq]; abel
    _ = 1 := by abel

/-- **An exchange ring whose idempotents are all central has stable range 1.**

Given `x * a + b = 1`, the exchange condition at `(x * a, b)` produces central idempotents
`e = x * a * r` and `f = b * s` with `e + f = 1`; then `y := ((1 - a) * f) * (s * f)` satisfies
`a + y * b = a * e + (1 - e)`, a unit.

This is the abelian case of H.-P. Yu's theorem that a left quasi-duo exchange ring has stable
range 1 (*On quasi-duo rings*, Glasgow Math. J. **37** (1995), 21–31); the proof here is
self-contained and does not pass through strong regularity of `R ⧸ J(R)`. -/
theorem isStableRange1_of_isExchange_of_isAbelianRing (hex : IsExchange R)
    (hab : IsAbelianRing R) : IsStableRange1 R := by
  intro a b x hxab
  obtain ⟨r, s, he, hs, hsum⟩ := hex (x * a) b hxab
  set e : R := x * a * r with hedef
  set f : R := b * s with hfdef
  have hee : e * e = e := he.eq
  have hff : f * f = f := hs.eq
  have hce : ∀ z : R, e * z = z * e := hab e he
  have hcf : ∀ z : R, f * z = z * f := hab f hs
  have hfe : f = 1 - e := eq_sub_of_add_eq' hsum
  -- `b * f` is invertible in the corner `f R`, with two-sided inverse `s * f`.
  have hbf1 : (b * f) * (s * f) = f := by
    calc (b * f) * (s * f) = (b * s) * f := mul_corner hcf hff b s
      _ = f * f := by rw [← hfdef]
      _ = f := hff
  have hbf2 : (s * f) * (b * f) = f :=
    mul_eq_of_mul_eq_of_isIdempotentElem hab hs hbf1
      (by calc (b * f) * f = b * (f * f) := by noncomm_ring
            _ = b * f := by rw [hff])
      (by calc (s * f) * f = s * (f * f) := by noncomm_ring
            _ = s * f := by rw [hff])
  refine ⟨((1 - a) * f) * (s * f), ?_⟩
  have hyf : (((1 - a) * f) * (s * f)) * f = ((1 - a) * f) * (s * f) := by
    calc (((1 - a) * f) * (s * f)) * f = ((1 - a) * f) * (s * (f * f)) := by noncomm_ring
      _ = ((1 - a) * f) * (s * f) := by rw [hff]
  have hyb : (((1 - a) * f) * (s * f)) * b = (1 - a) * f := by
    calc (((1 - a) * f) * (s * f)) * b
        = ((((1 - a) * f) * (s * f)) * f) * b := by rw [hyf]
      _ = (((1 - a) * f) * (s * f)) * (f * b) := by noncomm_ring
      _ = (((1 - a) * f) * (s * f)) * (b * f) := by rw [hcf b]
      _ = ((1 - a) * f) * ((s * f) * (b * f)) := by noncomm_ring
      _ = ((1 - a) * f) * f := by rw [hbf2]
      _ = (1 - a) * (f * f) := by noncomm_ring
      _ = (1 - a) * f := by rw [hff]
  have hgoal : a + (((1 - a) * f) * (s * f)) * b = a * e + (1 - e) := by
    rw [hyb, hfe]; noncomm_ring
  rw [hgoal]
  -- `a * e` is invertible in the corner `e R`.
  have hPQ : (x * e) * ((a * e) * (r * e)) = e := by
    calc (x * e) * ((a * e) * (r * e)) = (x * e) * ((a * r) * e) := by
          rw [mul_corner hce hee a r]
      _ = (x * (a * r)) * e := mul_corner hce hee x (a * r)
      _ = (x * a * r) * e := by noncomm_ring
      _ = e * e := by rw [← hedef]
      _ = e := hee
  have hQP : ((a * e) * (r * e)) * (x * e) = e :=
    mul_eq_of_mul_eq_of_isIdempotentElem hab he hPQ
      (by calc (x * e) * e = x * (e * e) := by noncomm_ring
            _ = x * e := by rw [hee])
      (by calc ((a * e) * (r * e)) * e = (a * e) * (r * (e * e)) := by noncomm_ring
            _ = (a * e) * (r * e) := by rw [hee])
  exact isUnit_add_one_sub_of_mul_eq hab he (v := (r * e) * (x * e))
    (by rw [← mul_assoc]; exact hQP)
    (by calc (a * e) * e = a * (e * e) := by noncomm_ring
          _ = a * e := by rw [hee])

end DartLean.AbelianExchange
