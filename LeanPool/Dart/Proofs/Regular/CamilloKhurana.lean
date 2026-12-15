/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Regular.StableRange

/-!
# Camillo–Khurana: a unit-regular ring is clean

This file closes DART's `LOG_000048` (`RingTheorems/T48`), *unit regular ⟹ clean*, the clean-ring
corollary of V. P. Camillo and D. Khurana, *A characterization of unit regular rings*, Comm.
Algebra **29** (2001), 2293–2295, Theorem 1. Their characterization requires `aR ∩ eR = 0`
as well as the decomposition `a = e + u`.

Everything lives in the namespace `DartLean.CamilloKhurana` so that it cannot collide
with the shared helper modules.

## The statement one must **not** try to prove

`T48` does not follow from the hypothesis-free element-wise claim

> for every idempotent `e` and every unit `w` of an arbitrary ring, `w * e` is clean

(the elements of the form `w * e` are exactly the unit-regular elements, by
`IsUnitRegular.exists_unit_mul_isIdempotentElem`). **That claim is false.** D. Khurana and
T. Y. Lam, *Clean matrices and unit-regular matrices*, J. Algebra **280** (2004), 683–698, give
a criterion for `![![a, b], ![0, 0]]` to be clean in `M₂(K)` (`K` commutative) and deduce that
e.g. `![![12, 5], ![0, 0]] ∈ M₂(ℤ)` is unit-regular but **not** clean. So cleanness of a
unit-regular element genuinely uses a hypothesis on the ambient ring.

## What is proved here

The ambient hypothesis used is **stable range 1**, which a unit-regular ring has
(`isStableRange1_of_isUnitRegular`):

* `CamilloKhurana.exists_isUnit_corner_of_isStableRange1` — stable range 1 passes to every
  corner `eRe`, stated `R`-internally: from `x * a + b = e` with `a, b, x ∈ eRe` one gets
  `y ∈ eRe` with `a + y * b + (1 - e)` a unit of `R` (equivalently `a + y * b` a unit of `eRe`).
* `CamilloKhurana.isClean_mul_isIdempotentElem_of_isStableRange1` — in a ring of stable range 1,
  `v * e` is clean for every idempotent `e` and every left-invertible `v`.
* `CamilloKhurana.isClean_of_isUnitRegular` — unit regular ⟹ clean.

## The stable-range proof used here

Camillo and Khurana obtain the original decomposition from direct summands and right-module
isomorphisms. The proof here uses stable range one in the corner and a Peirce factorization.

Write `f = 1 - e`, and use the Peirce components of `v` at `e`:
`p = e * v * e`, `r = f * v * e`, so that `v * e = p + r`.

The clean decomposition is `v * e = g + (v * e - g)` with `g = f + x` for a suitable `x ∈ eRf`
(any such `g` is idempotent). The point is the factorisation, proved in
`CamilloKhurana.factor_aux` from nothing but the Peirce side conditions:

`(1 + x) * ((s - f) * (1 - r)) = (s + x * r) + r - f - x`, where `s = p - x * r`.

Since `x` and `r` square to zero, `1 + x` and `1 - r` are units, so `v * e - g` is a unit as soon
as `s - f` is one, i.e. (multiplying by the involution `e - f`) as soon as `s + f` is one, i.e.
as soon as `s` is invertible in the corner ring `eRe`.

Finally, `v' * v = 1` gives the "unimodular row" identity
`(e * v' * e) * p + (e * v' * f * v * e) = e` in `eRe`, so stable range 1 of `eRe` supplies
`y ∈ eRe` with `p + y * (e * v' * f * v * e)` invertible in `eRe`; taking
`x := -(y * (e * v' * f))` makes `s = p - x * r` exactly that element.

The corner statement itself is elementary: apply stable range 1 of `R` to
`(x + f) * (a + f) + b = 1` to get `y₀` with `a + f + y₀ * b` a unit, then
`(a + (e * y₀ * e) * b + f) * (1 + f * y₀ * b) = a + f + y₀ * b` with `(f * y₀ * b)² = 0`.
-/

@[expose] public section

namespace DartLean

namespace CamilloKhurana

variable {R : Type*} [Ring R]

/-! ## Peirce algebra -/

/-- Peirce factorization for the stable-range proof of the clean-ring corollary.

`x` lies in the corner `eRf`, `r` in `fRe` and `s` in `eRe` (`f = 1 - e`); nothing else is
assumed. Both `1 + x` and `1 - r` are units (both square to zero), so this exhibits
`(s + x * r) + r - f - x` as a unit whenever `s - f` is one. -/
theorem factor_aux {e x r s : R}
    (hxe : x * e = 0)
    (her : e * r = 0)
    (hes : e * s = s) (hse : s * e = s) :
    (1 + x) * ((s - (1 - e)) * (1 - r)) = s + x * r + r - (1 - e) - x := by
  have hsr : s * r = 0 := by
    calc s * r = (s * e) * r := by rw [hse]
      _ = s * (e * r) := by rw [mul_assoc]
      _ = 0 := by rw [her, mul_zero]
  have hxs : x * s = 0 := by
    calc x * s = x * (e * s) := by rw [hes]
      _ = (x * e) * s := by rw [mul_assoc]
      _ = 0 := by rw [hxe, zero_mul]
  have hfr : (1 - e) * r = r := by rw [sub_mul, one_mul, her, sub_zero]
  have hxf : x * (1 - e) = x := by rw [mul_sub, mul_one, hxe, sub_zero]
  calc (1 + x) * ((s - (1 - e)) * (1 - r))
      = (1 + x) * (s - s * r - (1 - e) + (1 - e) * r) := by noncomm_ring
    _ = (1 + x) * (s - (1 - e) + r) := by rw [hsr, hfr]; noncomm_ring
    _ = s - (1 - e) + r + x * s - x * (1 - e) + x * r := by noncomm_ring
    _ = s + x * r + r - (1 - e) - x := by rw [hxs, hxf]; noncomm_ring

/-- The clean decomposition produced by `factor_aux`: if `s` is a unit of the corner `eRe`
(spelled `IsUnit (s + (1 - e))`) and `c = s + x * r + r` with `x ∈ eRf`, `r ∈ fRe`, `s ∈ eRe`,
then `c` is clean, with idempotent part `(1 - e) + x`. -/
theorem isClean_of_peirce {e x r s c : R} (hee : e * e = e)
    (hex : e * x = x) (hxe : x * e = 0)
    (her : e * r = 0) (hre : r * e = r)
    (hes : e * s = s) (hse : s * e = s)
    (hs : IsUnit (s + (1 - e)))
    (hsum : s + x * r + r = c) :
    ∃ p u : R, IsIdempotentElem p ∧ IsUnit u ∧ c = p + u := by
  have hff : (1 - e) * (1 - e) = 1 - e := by
    calc (1 - e) * (1 - e) = 1 - e - e + e * e := by noncomm_ring
      _ = 1 - e := by rw [hee]; noncomm_ring
  have hfe : (1 - e) * e = 0 := by
    calc (1 - e) * e = e - e * e := by noncomm_ring
      _ = 0 := by rw [hee]; noncomm_ring
  have hfx : (1 - e) * x = 0 := by rw [sub_mul, one_mul, hex, sub_self]
  have hxf : x * (1 - e) = x := by rw [mul_sub, mul_one, hxe, sub_zero]
  have hsf : s * (1 - e) = 0 := by rw [mul_sub, mul_one, hse, sub_self]
  have hxx : x * x = 0 := by
    calc x * x = x * (e * x) := by rw [hex]
      _ = (x * e) * x := by rw [mul_assoc]
      _ = 0 := by rw [hxe, zero_mul]
  have hrr : r * r = 0 := by
    calc r * r = (r * e) * r := by rw [hre]
      _ = r * (e * r) := by rw [mul_assoc]
      _ = 0 := by rw [her, mul_zero]
  have hef : e * (1 - e) = 0 := by
    calc e * (1 - e) = e - e * e := by noncomm_ring
      _ = 0 := by rw [hee]; noncomm_ring
  refine ⟨(1 - e) + x, c - ((1 - e) + x), ?_, ?_, by noncomm_ring⟩
  · have hidem : ((1 - e) + x) * ((1 - e) + x) = (1 - e) + x :=
      calc ((1 - e) + x) * ((1 - e) + x)
          = (1 - e) * (1 - e) + (1 - e) * x + x * (1 - e) + x * x := by noncomm_ring
        _ = (1 - e) + x := by rw [hff, hfx, hxf, hxx]; noncomm_ring
    exact hidem
  · have hux : IsUnit (1 + x) := by
      have hnil : IsNilpotent (-x) := ⟨2, by rw [pow_two]; simpa using hxx⟩
      simpa using hnil.isUnit_one_sub
    have hur : IsUnit (1 - r) := IsNilpotent.isUnit_one_sub ⟨2, by rw [pow_two, hrr]⟩
    have hsq : (e - (1 - e)) * (e - (1 - e)) = 1 :=
      calc (e - (1 - e)) * (e - (1 - e))
          = e * e - e * (1 - e) - (1 - e) * e + (1 - e) * (1 - e) := by noncomm_ring
        _ = 1 := by rw [hee, hef, hfe, hff]; noncomm_ring
    have hsym : IsUnit (e - (1 - e)) := ⟨⟨e - (1 - e), e - (1 - e), hsq, hsq⟩, rfl⟩
    have hsu : IsUnit (s - (1 - e)) := by
      have hmul : (s + (1 - e)) * (e - (1 - e)) = s - (1 - e) := by
        calc (s + (1 - e)) * (e - (1 - e))
            = s * e - s * (1 - e) + (1 - e) * e - (1 - e) * (1 - e) := by noncomm_ring
          _ = s - (1 - e) := by rw [hse, hsf, hfe, hff]; noncomm_ring
      rw [← hmul]
      exact hs.mul hsym
    have hfac : (1 + x) * ((s - (1 - e)) * (1 - r)) = c - ((1 - e) + x) :=
      calc (1 + x) * ((s - (1 - e)) * (1 - r))
          = s + x * r + r - (1 - e) - x := factor_aux hxe her hes hse
        _ = (s + x * r + r) - ((1 - e) + x) := by noncomm_ring
        _ = c - ((1 - e) + x) := by rw [hsum]
    rw [← hfac]
    exact hux.mul (hsu.mul hur)

/-! ## Stable range 1 passes to corners -/

/-- **Stable range 1 passes to the corner ring `eRe`**, stated inside `R`.

If `a`, `b`, `x` lie in `eRe` and `x * a + b = e` (the unimodular-row hypothesis of stable
range 1, read in `eRe`), then there is a `y ∈ eRe` with `a + y * b` invertible in `eRe`; the
conclusion is spelled `IsUnit (a + y * b + (1 - e))`, which for an element of `eRe` is
equivalent to invertibility in the corner. -/
theorem exists_isUnit_corner_of_isStableRange1 (h : IsStableRange1 R) {e : R} (hee : e * e = e)
    {a b x : R} (hea : e * a = a) (hae : a * e = a) (heb : e * b = b) (hbe : b * e = b)
    (hxe : x * e = x) :
    x * a + b = e → ∃ y : R, e * y * e = y ∧ IsUnit (a + y * b + (1 - e)) := by
  intro hxab
  have hff : (1 - e) * (1 - e) = 1 - e := by
    calc (1 - e) * (1 - e) = 1 - e - e + e * e := by noncomm_ring
      _ = 1 - e := by rw [hee]; noncomm_ring
  have hxf : x * (1 - e) = 0 := by rw [mul_sub, mul_one, hxe, sub_self]
  have hfa : (1 - e) * a = 0 := by rw [sub_mul, one_mul, hea, sub_self]
  have haf : a * (1 - e) = 0 := by rw [mul_sub, mul_one, hae, sub_self]
  have hbf : b * (1 - e) = 0 := by rw [mul_sub, mul_one, hbe, sub_self]
  have hkey : (x + (1 - e)) * (a + (1 - e)) + b = 1 := by
    calc (x + (1 - e)) * (a + (1 - e)) + b
        = x * a + x * (1 - e) + (1 - e) * a + (1 - e) * (1 - e) + b := by noncomm_ring
      _ = (x * a + b) + (1 - e) := by rw [hxf, hfa, hff]; noncomm_ring
      _ = 1 := by rw [hxab]; noncomm_ring
  obtain ⟨y₀, hy₀⟩ := h (a + (1 - e)) b (x + (1 - e)) hkey
  have hy : e * (e * y₀ * e) * e = e * y₀ * e := by
    calc e * (e * y₀ * e) * e = (e * e) * y₀ * (e * e) := by noncomm_ring
      _ = e * y₀ * e := by rw [hee]
  refine ⟨e * y₀ * e, hy, ?_⟩
  have hQQ : ((1 - e) * y₀ * b) * ((1 - e) * y₀ * b) = 0 := by
    calc ((1 - e) * y₀ * b) * ((1 - e) * y₀ * b)
        = (1 - e) * y₀ * (b * (1 - e)) * y₀ * b := by noncomm_ring
      _ = 0 := by rw [hbf]; noncomm_ring
  have hfactor : (a + (1 - e) + y₀ * b) * (1 - (1 - e) * y₀ * b)
      = a + (e * y₀ * e) * b + (1 - e) := by
    have e1 : a * ((1 - e) * y₀ * b) = 0 := by
      calc a * ((1 - e) * y₀ * b) = (a * (1 - e)) * y₀ * b := by noncomm_ring
        _ = 0 := by rw [haf]; noncomm_ring
    have e2 : (y₀ * b) * ((1 - e) * y₀ * b) = 0 := by
      calc (y₀ * b) * ((1 - e) * y₀ * b) = y₀ * (b * (1 - e)) * y₀ * b := by noncomm_ring
        _ = 0 := by rw [hbf]; noncomm_ring
    have e3 : (e * y₀ * e) * b = e * y₀ * b := by rw [mul_assoc, heb]
    calc (a + (1 - e) + y₀ * b) * (1 - (1 - e) * y₀ * b)
        = a + (1 - e) + y₀ * b - a * ((1 - e) * y₀ * b)
            - ((1 - e) * (1 - e)) * y₀ * b - (y₀ * b) * ((1 - e) * y₀ * b) := by noncomm_ring
      _ = a + (1 - e) + y₀ * b - (1 - e) * y₀ * b := by rw [e1, hff, e2]; noncomm_ring
      _ = a + e * y₀ * b + (1 - e) := by noncomm_ring
      _ = a + (e * y₀ * e) * b + (1 - e) := by rw [e3]
  rw [← hfactor]
  exact hy₀.mul (IsNilpotent.isUnit_one_sub ⟨2, by rw [pow_two, hQQ]⟩)

/-! ## Unit-regular elements of a ring of stable range 1 are clean -/

/-- **In a ring of stable range 1, `v * e` is clean** for every idempotent `e` and every
left-invertible `v` (in particular for every unit `v`, and hence for every unit-regular element
by `IsUnitRegular.exists_unit_mul_isIdempotentElem`). -/
theorem isClean_mul_isIdempotentElem_of_isStableRange1 (h : IsStableRange1 R) {e v v' : R}
    (hee : e * e = e) (hv : v' * v = 1) :
    ∃ p u : R, IsIdempotentElem p ∧ IsUnit u ∧ v * e = p + u := by
  have hff : (1 - e) * (1 - e) = 1 - e := by
    calc (1 - e) * (1 - e) = 1 - e - e + e * e := by noncomm_ring
      _ = 1 - e := by rw [hee]; noncomm_ring
  have hfe : (1 - e) * e = 0 := by
    calc (1 - e) * e = e - e * e := by noncomm_ring
      _ = 0 := by rw [hee]; noncomm_ring
  have hef : e * (1 - e) = 0 := by
    calc e * (1 - e) = e - e * e := by noncomm_ring
      _ = 0 := by rw [hee]; noncomm_ring
  -- the unimodular row `(e v' e) * (e v e) + (e v' f v e) = e` of the corner `eRe`
  have hxab : (e * v' * e) * (e * v * e) + e * v' * (1 - e) * v * e = e := by
    calc (e * v' * e) * (e * v * e) + e * v' * (1 - e) * v * e
        = e * v' * (e * e) * v * e + (e * (v' * v) * e - e * v' * e * v * e) := by noncomm_ring
      _ = e * v' * e * v * e + (e * (v' * v) * e - e * v' * e * v * e) := by rw [hee]
      _ = e * (v' * v) * e := by noncomm_ring
      _ = e * e := by rw [hv]; noncomm_ring
      _ = e := hee
  obtain ⟨y, hy, hunit⟩ := exists_isUnit_corner_of_isStableRange1 h hee
      (a := e * v * e) (b := e * v' * (1 - e) * v * e) (x := e * v' * e)
      (by calc e * (e * v * e) = (e * e) * v * e := by noncomm_ring
            _ = e * v * e := by rw [hee])
      (by calc (e * v * e) * e = e * v * (e * e) := by noncomm_ring
            _ = e * v * e := by rw [hee])
      (by calc e * (e * v' * (1 - e) * v * e) = (e * e) * v' * (1 - e) * v * e := by noncomm_ring
            _ = e * v' * (1 - e) * v * e := by rw [hee])
      (by calc (e * v' * (1 - e) * v * e) * e = e * v' * (1 - e) * v * (e * e) := by noncomm_ring
            _ = e * v' * (1 - e) * v * e := by rw [hee])
      (by calc (e * v' * e) * e = e * v' * (e * e) := by noncomm_ring
            _ = e * v' * e := by rw [hee])
      hxab
  have hey : e * y = y := by
    calc e * y = e * (e * y * e) := by rw [hy]
      _ = (e * e) * y * e := by noncomm_ring
      _ = e * y * e := by rw [hee]
      _ = y := hy
  have hye : y * e = y := by
    calc y * e = (e * y * e) * e := by rw [hy]
      _ = e * y * (e * e) := by noncomm_ring
      _ = e * y * e := by rw [hee]
      _ = y := hy
  refine isClean_of_peirce (e := e) (x := -(y * (e * v' * (1 - e)))) (r := (1 - e) * v * e)
      (s := e * v * e + y * (e * v' * (1 - e) * v * e)) hee ?_ ?_ ?_ ?_ ?_ ?_ hunit ?_
  · -- `e * x = x`
    calc e * -(y * (e * v' * (1 - e))) = -((e * y) * (e * v' * (1 - e))) := by noncomm_ring
      _ = -(y * (e * v' * (1 - e))) := by rw [hey]
  · -- `x * e = 0`
    calc -(y * (e * v' * (1 - e))) * e = -(y * (e * v' * ((1 - e) * e))) := by noncomm_ring
      _ = 0 := by rw [hfe]; noncomm_ring
  · -- `e * r = 0`
    calc e * ((1 - e) * v * e) = (e * (1 - e)) * v * e := by noncomm_ring
      _ = 0 := by rw [hef]; noncomm_ring
  · -- `r * e = r`
    calc ((1 - e) * v * e) * e = (1 - e) * v * (e * e) := by noncomm_ring
      _ = (1 - e) * v * e := by rw [hee]
  · -- `e * s = s`
    calc e * (e * v * e + y * (e * v' * (1 - e) * v * e))
        = (e * e) * v * e + (e * y) * (e * v' * (1 - e) * v * e) := by noncomm_ring
      _ = e * v * e + y * (e * v' * (1 - e) * v * e) := by rw [hee, hey]
  · -- `s * e = s`
    calc (e * v * e + y * (e * v' * (1 - e) * v * e)) * e
        = e * v * (e * e) + y * (e * v' * (1 - e) * v * (e * e)) := by noncomm_ring
      _ = e * v * e + y * (e * v' * (1 - e) * v * e) := by rw [hee]
  · -- `s + x * r + r = v * e`
    have hxr : (-(y * (e * v' * (1 - e)))) * ((1 - e) * v * e)
        = -(y * (e * v' * (1 - e) * v * e)) := by
      calc (-(y * (e * v' * (1 - e)))) * ((1 - e) * v * e)
          = -(y * (e * v' * ((1 - e) * (1 - e)) * v * e)) := by noncomm_ring
        _ = -(y * (e * v' * (1 - e) * v * e)) := by rw [hff]
    calc e * v * e + y * (e * v' * (1 - e) * v * e)
            + (-(y * (e * v' * (1 - e)))) * ((1 - e) * v * e) + (1 - e) * v * e
        = e * v * e + y * (e * v' * (1 - e) * v * e)
            + -(y * (e * v' * (1 - e) * v * e)) + (1 - e) * v * e := by rw [hxr]
      _ = v * e := by noncomm_ring

/-- **Clean-ring corollary of Camillo–Khurana, Theorem 1**: a unit-regular ring is clean.

V. P. Camillo, D. Khurana, *A characterization of unit regular rings*, Comm. Algebra **29**
(2001), 2293–2295. -/
theorem isClean_of_isUnitRegular (h : IsUnitRegular R) : IsClean R := by
  intro a
  obtain ⟨e, w, he, rfl⟩ := h.exists_unit_mul_isIdempotentElem a
  exact isClean_mul_isIdempotentElem_of_isStableRange1 (isStableRange1_of_isUnitRegular h)
    (v' := ((w⁻¹ : Rˣ) : R)) he.eq (by simp)

end CamilloKhurana

end DartLean
