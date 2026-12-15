/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingMetaProperty
public import LeanPool.Dart.Proofs.RingProperties.P26.Def
public import LeanPool.Dart.Proofs.Radicals.JacobsonIdempotent
public import LeanPool.Dart.Proofs.Products.PiIdealLattice
public import LeanPool.Dart.Proofs.PowerSeries.PowerSeriesJacobson

/-! ### Arbitrary idempotent corners (`MP7`)

DART-unrecorded (`METAPROP_000007` has no record for `PROP_000026`).  **True, and no fullness is
    needed.**

Consistency check against DART's own data: `PROP_000025` (semiperfect) is recorded `MP7 = true`
(citation 499) and `P25 = P24 ∧ P26` definitionally, with `MP7_P24` already proved in this
repo — so this result is exactly the missing second half of DART's own semiperfect record.

**The proof, in one line: conjugate the lift into the corner by a unit, then truncate.**
Let `α ∈ eRe` with `α² − α ∈ J(eRe) = e J(R) e ⊆ J(R)` (`mem_corner_jacobson_iff`), so that
`π α` is an idempotent of `R ⧸ J(R)`.  Lift it in `R` to an idempotent `f`.  The element

```
u := e * f + 1 - f
```

satisfies `π u = π(e α) + 1 - π α = π α + 1 - π α = 1` (using `e α = α`), so `u ∈ 1 + J(R)` is a
**unit**, and — crucially — `u * f = e * f` on the nose (because `f * f = f`).  Hence
`a := u f u⁻¹` is an idempotent with `e a = a`, and

```
b := a * e
```

is an idempotent (`b² = a (e a) e = a² e = b`) lying in `eRe` (`e b = e a e = a e = b`,
`b e = b`), with `π b = π a · π e = π α · π e = π α`.  Reading that last equation back through
`mem_corner_jacobson_iff` says exactly that `b` and `α` have the same class in
`eRe ⧸ J(eRe)`, which is the required lift.

The one-sided identity `u f = e f` is what makes this work with a *single* conjugation: the naive
truncation `e f e` is not idempotent, and the naive symmetric unit `e f + (1−e)(1−f)` is not a
unit.  The degenerate case `e = 0` is harmless (the corner is the zero ring).

Classical background: Lam, *A First Course in Noncommutative Rings*, 2nd ed. GTM **131**, §21
(idempotents and lifting); Nicholson, *Lifting idempotents and exchange rings*, Trans. Amer. Math.
Soc. **229** (1977) 269–278, §1. -/

@[expose] public section

namespace DartLean



section CornerLift

universe u

/-- **`MP7` for `P26` (lift/rad), for an *arbitrary* idempotent.**  See the section docstring for
the argument; the whole proof is the unit `u = e f + 1 − f` and the truncation `b = u f u⁻¹ e`. -/
@[dart_metaproperty]
theorem MP7_P26 : MP7 P26 := by
  dsimp [MP7, P26, RingProperty.left]
  intro R _ e idem hR ε hε
  classical
  -- Step 0: a representative `α ∈ eRe` of `ε`.
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective ε
  have hea : e * q.val = q.val := Corner.mul_val idem q
  have hae : q.val * e = q.val := Corner.val_mul idem q
  -- Step 1: `α² − α ∈ J(eRe) = e J(R) e ⊆ J(R)`.
  have h1 : q * q - q ∈ Ring.jacobson idem.Corner :=
    Ideal.Quotient.eq.mp (by rw [map_mul]; exact hε)
  have h2 : q.val * q.val - q.val ∈ Ring.jacobson R := (mem_corner_jacobson_iff idem).mp h1
  have hidem : IsIdempotentElem (Ideal.Quotient.mk (Ring.jacobson R) q.val) := by
    have hx : Ideal.Quotient.mk (Ring.jacobson R) (q.val * q.val)
        = Ideal.Quotient.mk (Ring.jacobson R) q.val := Ideal.Quotient.eq.mpr h2
    rw [map_mul] at hx
    exact hx
  -- Step 2: lift it in `R`.
  obtain ⟨f, hf, hfa⟩ := hR _ hidem
  have hff : f * f = f := hf.eq
  -- Step 3: `u := e f + 1 − f` is a unit, and `u f = e f` exactly.
  have hef : Ideal.Quotient.mk (Ring.jacobson R) (e * f)
      = Ideal.Quotient.mk (Ring.jacobson R) f := by
    rw [map_mul, hfa, ← map_mul, hea]
  have hu1 : Ideal.Quotient.mk (Ring.jacobson R) (e * f + 1 - f) = 1 := by
    rw [map_sub, map_add, hef, map_one]
    abel
  have hu : IsUnit (e * f + 1 - f) := by
    have hmem : (e * f + 1 - f) - 1 ∈ Ring.jacobson R :=
      Ideal.Quotient.eq.mp (by rw [hu1, map_one])
    have := (mem_jacobson_iff_isUnit.mp hmem) 1 1
    simpa using this
  have hufe : (e * f + 1 - f) * f = e * f := by
    rw [show (e * f + 1 - f) * f = e * (f * f) + f - f * f by noncomm_ring, hff]
    noncomm_ring
  obtain ⟨U, hU⟩ := hu
  have huv : (e * f + 1 - f) * ((U⁻¹ : Rˣ) : R) = 1 := by rw [← hU]; exact U.mul_inv
  have hvu : ((U⁻¹ : Rˣ) : R) * (e * f + 1 - f) = 1 := by rw [← hU]; exact U.inv_mul
  -- Step 4: `a := u f u⁻¹` is idempotent with `e a = a`; `b := a e` is the corner lift.
  set v : R := ((U⁻¹ : Rˣ) : R) with hvdef
  set a : R := (e * f + 1 - f) * f * v with hadef
  have haa : a * a = a := by
    rw [hadef, show (e * f + 1 - f) * f * v * ((e * f + 1 - f) * f * v)
      = (e * f + 1 - f) * f * (v * (e * f + 1 - f)) * f * v by noncomm_ring, hvu,
      show (e * f + 1 - f) * f * 1 * f * v = (e * f + 1 - f) * (f * f) * v by noncomm_ring, hff]
  have heuf : e * ((e * f + 1 - f) * f) = (e * f + 1 - f) * f := by
    rw [hufe, ← mul_assoc, idem.eq]
  have hea' : e * a = a := by rw [hadef, ← mul_assoc, heuf]
  set b : R := a * e with hbdef
  have hbmem : b ∈ Subsemigroup.corner e := by
    rw [Subsemigroup.mem_corner_iff idem]
    exact ⟨by rw [hbdef, ← mul_assoc, hea'], by rw [hbdef, mul_assoc, idem.eq]⟩
  have hbb : b * b = b := by
    rw [hbdef, show a * e * (a * e) = a * (e * a) * e by noncomm_ring, hea', haa]
  -- Step 5: `π b = π α`, i.e. `b` and `α` agree in `eRe ⧸ J(eRe)`.
  have hmkv : Ideal.Quotient.mk (Ring.jacobson R) v = 1 := by
    have hx := congrArg (Ideal.Quotient.mk (Ring.jacobson R)) huv
    rw [map_mul, map_one, hu1, one_mul] at hx
    exact hx
  have hmkb : Ideal.Quotient.mk (Ring.jacobson R) b = Ideal.Quotient.mk (Ring.jacobson R) q.val :=
    by
    rw [hbdef, hadef, map_mul, map_mul, map_mul, hu1, hmkv, hfa, one_mul, mul_one, ← map_mul, hae]
  refine ⟨⟨b, hbmem⟩, Subtype.ext hbb, Ideal.Quotient.eq.mpr ?_⟩
  refine (mem_corner_jacobson_iff idem).mpr ?_
  exact Ideal.Quotient.eq.mp hmkb

end CornerLift

/-! ### Products (`MP6`, hence `MP5`) — **TRUE, even for arbitrary products**

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000026`).

Unlike the rest of the semilocal/semiperfect family, lifting idempotents modulo the radical needs
**no finiteness at all**: it is a levelwise condition.  By `PiIdeal.piQuotJacobsonEquiv`
(`DartLean/Slop/Products/PiIdealLattice.lean`, which rests on `Ring.jacobson (∏ R i) = ∏
    Ring.jacobson (R i)`
for an arbitrary index type) an idempotent of `(∏ R i) ⧸ J` *is* a tuple of idempotents of the
`R i ⧸ J(R i)`; lift each coordinate independently (`choose`, i.e. `Classical.choice`), and the
resulting tuple is idempotent because idempotency in a product is checked coordinatewise. -/

/-- **Arbitrary products — TRUE.** -/
@[dart_metaproperty]
theorem MP6_P26 : MP6.{u} P26 := by
  dsimp [MP6, P26, RingProperty.left]
  intro ι _ R _ hR e' he'
  set φ := PiIdeal.piQuotJacobsonEquiv (R := R) with hφ
  have hy : IsIdempotentElem (φ e') := he'.map φ
  have hyi : ∀ i, IsIdempotentElem (φ e' i) := fun i => congrFun hy i
  choose f hf hfe using fun i => hR i (φ e' i) (hyi i)
  refine ⟨f, funext fun i => hf i, ?_⟩
  refine φ.injective (funext fun i => ?_)
  rw [hφ, PiIdeal.piQuotJacobsonEquiv_mk]
  exact hfe i

/-! ### Power series rings (`MP14`) — **TRUE**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000026`).

For any ring `R`, `J(R⟦X⟧) = constantCoeff⁻¹(J(R))` (`mem_jacobson_powerSeries_iff`,
`DartLean/Slop/PowerSeries/PowerSeriesJacobson.lean`): `⊆` because `constantCoeff` is surjective,
    `⊇` because
a power series with invertible constant coefficient is a unit
(`PowerSeries.isUnit_iff_constantCoeff`, stated by Mathlib at noncommutative `Ring` generality).
Consequently `constantCoeff` induces an isomorphism `R⟦X⟧ ⧸ J(R⟦X⟧) ≅ R ⧸ J(R)`, and the lifting
problem upstairs is literally the lifting problem downstairs: an idempotent of `R⟦X⟧ ⧸ J(R⟦X⟧)`
is represented by some `f`, its constant coefficient is idempotent mod `J(R)`, the hypothesis
lifts that to an idempotent `e ∈ R`, and the *constant* power series `C e` is an idempotent of
`R⟦X⟧` in the right class — the correction terms `e - constantCoeff f` and `C (constantCoeff f) - f`
both lie in `J(R⟦X⟧)`, the second because it has zero constant coefficient.

Note that no isomorphism of quotients needs to be built: the argument is elementwise, exactly as
in `P26/Def.lean`'s `symmetric` field.

Contrast `MP14 P6`/`MP14 P21`/`MP14 P22`, which are all **false** — power series rings have
*large* radicals, which is bad for "`J(R)` is small" properties and harmless (indeed helpful) for
a property that only constrains `R ⧸ J(R)`. -/

/-- **Power series rings.**  Idempotents lift mod `J(R⟦X⟧)` whenever they lift mod `J(R)`. -/
@[dart_metaproperty]
theorem MP14_P26 : MP14 P26 := by
  dsimp [MP14, P26, RingProperty.left]
  intro R _ h e' he'
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective e'
  rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq] at he'
  have ha : IsIdempotentElem
      (Ideal.Quotient.mk (Ring.jacobson R) (PowerSeries.constantCoeff f)) := by
    rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]
    have hc := mem_jacobson_powerSeries_iff.mp he'
    simpa using hc
  obtain ⟨e, he, hee⟩ := h _ ha
  refine ⟨PowerSeries.C e, ?_, ?_⟩
  · rw [IsIdempotentElem, ← map_mul, he]
  · rw [Ideal.Quotient.eq, mem_jacobson_powerSeries_iff]
    rw [Ideal.Quotient.eq] at hee
    simpa using hee

/-! ### Polynomial rings (`MP12`) — **OPEN**

DART-unrecorded (`METAPROP_000012` has no record for `PROP_000026`).  One might claim `MP12
P26` is unconditionally true because "Amitsur's theorem says `J(R[X])` is nil".
**That reading of Amitsur is wrong** — see `not_MP12_P22`.  Amitsur's
theorem (now formalized, `DartLean/Slop/Radicals/Amitsur.lean`) gives `J(R[X]) = N[X]` with
`N = J(R[X]) ∩ R` a **nil ideal of `R`**; the ideal `N[X]` of `R[X]` need *not* be nil
(Puczyłowski–Smoktunowicz, Israel J. Math. **124** (2001) 317–325).

What survives, and what is left:

* **True whenever `J(R[X])` is nil**, since idempotents always lift modulo a nil ideal (Lam,
  *A First Course in Noncommutative Rings*, 2nd ed., (21.28)).  That covers, for instance, every
  commutative `R` (`P128/Meta.lean`'s `jacobson_polynomial_eq_setOf_isNilpotent`), every `R` with
  `J(R)` nilpotent (`MP12_P21` gives `J(R[X])` nilpotent), and every `R` with `J(R)` left
  T-nilpotent (`MP12_P97`).
* **Open in general.**  The only remaining case is exactly the Smoktunowicz pathology: `N` nil
  with `N[X]` Jacobson radical but not nil.  There the usual lifting machinery has nothing to work
  with — `h = f² - f ∈ N[X]` has nilpotent coefficients (Amitsur) but need not be a nilpotent
  *element*, so the `1 - (1 - x^n)^n` / Newton iteration `f ↦ 3f² - 2f³` never terminates (the
  error only moves into `h^{2^k} R[X]`, and `R[X]` is not `h`-adically complete).  Conjugating to
  the degree-0 part also fails: `u = e·e₀ + (1-e)(1-e₀) = 1 + X·v` is a unit of `R⟦X⟧` but not of
  `R[X]`.  Note that the Puczyłowski–Smoktunowicz ring `R = k · 1 ⊕ A` used to refute `MP12 P22`
  does **not** refute this cell: there `R[X] ⧸ J(R[X]) ≅ k[X]` is a domain, so its only
  idempotents are `0, 1`, which lift.

No Lean statement is recorded in either direction; in particular **no Lean statement
of `MP12 P26` is made**, since the claim is not known. -/

end DartLean
