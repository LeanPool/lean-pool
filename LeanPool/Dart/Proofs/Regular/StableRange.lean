/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P13.Def
public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.Proofs.RingProperties.P27.Def
public import LeanPool.Dart.RingProperties.P40.Def
public import LeanPool.Dart.Proofs.RingProperties.P47.Def
public import LeanPool.Dart.RingProperties.P52.Def
public import LeanPool.Dart.Proofs.RingProperties.P96.Def
public import LeanPool.Dart.Proofs.Regular.VonNeumannRegular

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.LocalRing.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Stable range 1, unit-regular, clean and exchange rings

None of these four ring classes exists in Mathlib (no `stableRange`,
`UnitRegular`, `IsClean` or exchange predicate anywhere in `Mathlib/`, and none in TauCeti
either), so this file builds them together with the web of transfer lemmas between them, in the
spirit of `VonNeumannRegular.lean`.

All four are *already* DART properties, and this file's definitions are chosen to be
**definitionally equal** to the corresponding `RingProperty` predicates, so a theorem file can
move between the two spellings by `Iff.rfl`:

| here | DART |
|---|---|
| `IsUnitRegular` | `P13` (`PROP_000013`, unit regular) |
| `IsStableRange1` | `P27` (`PROP_000027`, stable range 1) |
| `IsExchange` | `P47` (`PROP_000047`, exchange) |
| `IsAbelianRing` | `P40` (`PROP_000040`, abelian: idempotents are central) |
| `IsClean` | `P52` (`PROP_000052`, clean) |

## Main results

* `isStableRange1_of_isUnitRegular` — unit regular ⟹ stable range 1 (Fuchs/Kaplansky), via the
  `a = w * e` normal form and a square-zero unit.
* `isDedekindFiniteMonoid_of_isStableRange1` — stable range 1 ⟹ Dedekind finite.
* `isExchange_of_isClean` — clean ⟹ exchange (Nicholson), by explicit witnesses.
* `isClean_of_isExchange_of_isAbelianRing` — an *abelian* exchange ring is clean (Nicholson).
* `IsExchange.exists_isIdempotentElem_map_eq` — idempotents lift along any surjection out of an
  exchange ring.
* `isStableRange1_of_quotient_jacobson`, `isClean_of_quotient_jacobson` — both properties
  descend from `R ⧸ J(R)` to `R` (units always lift modulo the radical; cleanness additionally
  needs idempotents to lift, which the previous item supplies for exchange rings).
* `sq_eq_zero_of_quasiDuo` — a left quasi-duo ring has *reduced* `R ⧸ J(R)`: every maximal left
  ideal is two-sided, so each `R ⧸ M` is a division ring.
* `isUnitRegular_of_isSemisimpleRing` / `isStableRange1_of_isSemisimpleRing` — Bass' half of
  "semilocal ⟹ stable range 1": via Artin–Wedderburn, unit regularity of `Mₙ(D)`, and
  unit regularity of the endomorphism ring of a finite-dimensional vector space.

The main consumer is `RingTheorems/T196` (exchange ∧ quasi-duo ⟹ clean); `T99`, `T101`, `T123`,
`T135`, `T197` and `T232` all state their remaining gaps in terms of the notions defined here.
-/

@[expose] public section

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-! ## The four definitions -/

/-- **Stable range 1**: whenever `x * a + b = 1` there is a `y` with `a + y * b` a unit.

Definitionally equal to `P27 R` (`PROP_000027`). -/
def IsStableRange1 (R : Type u) [Ring R] : Prop :=
  ∀ a b x : R, x * a + b = 1 → ∃ y : R, IsUnit (a + y * b)

/-- **Unit regularity**: every `x` satisfies `x = x * u * x` for some *unit* `u`.

Definitionally equal to `P13 R` (`PROP_000013`). -/
def IsUnitRegular (R : Type u) [Ring R] : Prop := ∀ x : R, ∃ u : Rˣ, x = x * u * x

/-- **Cleanness**: every element is the sum of an idempotent and a unit.

Definitionally equal to `P52 R` (`PROP_000052`). -/
def IsClean (R : Type u) [Ring R] : Prop :=
  ∀ a : R, ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ a = e + u

/-- **The exchange condition**, in DART's (right-handed) spelling: if `a + b = 1` then there are
`r`, `s` with `a * r` and `b * s` idempotent and `a * r + b * s = 1`.

Definitionally equal to `P47 R` (`PROP_000047`). By Nicholson's theorem — proved in
`RingProperties/P47/Def.lean` as `P47.symmetric` — the condition is left-right symmetric. -/
def IsExchange (R : Type u) [Ring R] : Prop :=
  ∀ a b : R, a + b = 1 →
    ∃ r s : R, IsIdempotentElem (a * r) ∧ IsIdempotentElem (b * s) ∧ a * r + b * s = 1

/-- **Abelian ring**: every idempotent is central. This is DART's `PROP_000040`, spelled out here
as a plain predicate; it is the hypothesis under which the exchange condition upgrades to
cleanness. -/
def IsAbelianRing (R : Type u) [Ring R] : Prop :=
  ∀ e : R, IsIdempotentElem e → ∀ x : R, e * x = x * e

theorem p₁₃_iff_isUnitRegular : P13 R ↔ IsUnitRegular R := Iff.rfl

theorem p₂₇_iff_isStableRange1 : P27 R ↔ IsStableRange1 R := Iff.rfl

theorem p₄₇_iff_isExchange : P47 R ↔ IsExchange R := Iff.rfl

theorem p₅₂_iff_isClean : P52 R ↔ IsClean R := Iff.rfl

theorem p₄₀_iff_isAbelianRing : P40 R ↔ IsAbelianRing R := Iff.rfl

theorem p₂₃_iff_isLocalRing : P23 R ↔ IsLocalRing R := Iff.rfl

/-- A one-sided inverse in a Dedekind-finite ring is a unit. -/
theorem isUnit_of_mul_eq_one_of_isDedekindFinite (hdf : IsDedekindFiniteMonoid R) {u v : R}
    (h : u * v = 1) : IsUnit u :=
  ⟨⟨u, v, h, hdf.mul_eq_one_symm h⟩, rfl⟩

/-! ## Unit regularity: the `w * e` normal form -/

/-- Every element of a unit-regular ring is a unit times an idempotent.

If `a = a * u * a` with `u` a unit then `e := u * a` is idempotent and `a = u⁻¹ * e`. -/
theorem IsUnitRegular.exists_unit_mul_isIdempotentElem (h : IsUnitRegular R) (a : R) :
    ∃ (e : R) (w : Rˣ), IsIdempotentElem e ∧ a = w * e := by
  obtain ⟨u, hu⟩ := h a
  refine ⟨(u : R) * a, u⁻¹, ?_, ?_⟩
  · have hidem : (u : R) * a * ((u : R) * a) = (u : R) * a := by
      calc (u : R) * a * ((u : R) * a) = (u : R) * (a * (u : R) * a) := by noncomm_ring
        _ = (u : R) * a := by rw [← hu]
    exact hidem
  · rw [← mul_assoc]
    simp

/-- The converse normal form: if every element factors as a unit times an idempotent, the ring is
unit regular. -/
theorem isUnitRegular_of_exists_unit_mul_isIdempotentElem
    (h : ∀ a : R, ∃ (e : R) (w : Rˣ), IsIdempotentElem e ∧ a = w * e) : IsUnitRegular R := by
  intro a
  obtain ⟨e, w, he, rfl⟩ := h a
  refine ⟨w⁻¹, ?_⟩
  have hee : e * e = e := he.eq
  calc (w : R) * e = (w : R) * (e * e) := by rw [hee]
    _ = (w : R) * e * ((w⁻¹ : Rˣ) : R) * ((w : R) * e) := by
        rw [mul_assoc ((w : R) * e), ← mul_assoc ((w⁻¹ : Rˣ) : R), w.inv_mul, one_mul,
          mul_assoc]

/-- A unit-regular ring is von Neumann regular. -/
theorem isVonNeumannRegular_of_isUnitRegular (h : IsUnitRegular R) : IsVonNeumannRegular R :=
  fun x ↦ let ⟨u, hu⟩ := h x; ⟨(u : R), hu⟩

/-! ## Unit regular ⟹ stable range 1 -/

/-- **A unit-regular ring has stable range 1.**

Write `a = w * e` with `w` a unit and `e` idempotent
(`IsUnitRegular.exists_unit_mul_isIdempotentElem`). The hypothesis `x * a + b = 1` becomes
`b = 1 - (x * w) * e`, and the correcting coefficient `y := w * (1 - e)` gives
`a + y * b = w * (e + (1 - e) * b) = w * (1 - (1 - e) * (x * w) * e)`,
a unit because `(1 - e) * (x * w) * e` squares to zero.

(Cf. Fuchs; Lam, *A crash course on stable range, cancellation, substitution and exchange*,
J. Algebra Appl. 3 (2004), §4.) -/
theorem isStableRange1_of_isUnitRegular (h : IsUnitRegular R) : IsStableRange1 R := by
  intro a b x hx
  obtain ⟨e, w, he, rfl⟩ := h.exists_unit_mul_isIdempotentElem a
  have hee : e * e = e := he.eq
  refine ⟨(w : R) * (1 - e), ?_⟩
  have hb : b = 1 - x * (w : R) * e := by rw [← hx]; noncomm_ring
  have hn2 : ((1 - e) * (x * (w : R)) * e) * ((1 - e) * (x * (w : R)) * e) = 0 := by
    have h1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, hee, sub_self]
    calc ((1 - e) * (x * (w : R)) * e) * ((1 - e) * (x * (w : R)) * e)
        = (1 - e) * (x * (w : R)) * (e * (1 - e)) * (x * (w : R)) * e := by noncomm_ring
      _ = 0 := by rw [h1]; noncomm_ring
  have hkey : (w : R) * e + (w : R) * (1 - e) * b
      = (w : R) * (1 - (1 - e) * (x * (w : R)) * e) := by
    rw [hb]; noncomm_ring
  rw [hkey]
  exact w.isUnit.mul (IsNilpotent.isUnit_one_sub ⟨2, by rw [pow_two, hn2]⟩)

/-! ## Stable range 1 ⟹ Dedekind finite -/

/-- **Stable range 1 implies Dedekind finiteness.**

If `a * b = 1` then `b * a + (1 - b * a) = 1`, so stable range 1 produces `y` with
`u := a + y * (1 - b * a)` a unit; then `u * b = 1`, so `b = u⁻¹`, `a = u` and `b * a = 1`. -/
theorem isDedekindFiniteMonoid_of_isStableRange1 (h : IsStableRange1 R) :
    IsDedekindFiniteMonoid R where
  mul_eq_one_symm {a b} hab := by
    obtain ⟨y, hy⟩ := h a (1 - b * a) b (by simp)
    set u := a + y * (1 - b * a) with hu
    have key : (1 - b * a) * b = 0 := by
      rw [sub_mul, one_mul, mul_assoc, hab, mul_one, sub_self]
    have hub : u * b = 1 := by
      rw [hu, add_mul, mul_assoc, key, mul_zero, add_zero, hab]
    obtain ⟨v, hvu⟩ := hy.exists_left_inv
    have hbv : b = v := by
      calc b = v * u * b := by rw [hvu, one_mul]
        _ = v * (u * b) := by rw [mul_assoc]
        _ = v := by rw [hub, mul_one]
    have hbu : b * u = 1 := by rw [hbv, hvu]
    have hau : a = u := by
      calc a = a * (b * u) := by rw [hbu, mul_one]
        _ = a * b * u := by rw [mul_assoc]
        _ = u := by rw [hab, one_mul]
    rw [hau]; exact hbu

/-! ## Clean ⟹ exchange -/

/-- **Every clean ring is an exchange ring** (Nicholson, *Lifting idempotents and exchange
rings*, Trans. Amer. Math. Soc. 229 (1977), Prop. 1.8).

Given `a = e + u` with `e` idempotent and `u` a unit, the witnesses are explicit: with
`G := u * e * u⁻¹` (an idempotent), `r := (1 - e) * u⁻¹` satisfies `a * r = 1 - G` and
`s := -(e * u⁻¹)` satisfies `(1 - a) * s = G`. -/
theorem isExchange_of_isClean (h : IsClean R) : IsExchange R := by
  intro a b hab
  obtain ⟨e, u, he, hu, rfl⟩ := h a
  obtain ⟨U, rfl⟩ := hu
  obtain rfl : b = 1 - (e + (U : R)) := by rw [← hab]; abel
  have hee : e * e = e := he.eq
  have hUU : (U : R) * ((U⁻¹ : Rˣ) : R) = 1 := U.mul_inv
  have hUU' : ((U⁻¹ : Rˣ) : R) * (U : R) = 1 := U.inv_mul
  have hGG : IsIdempotentElem ((U : R) * e * ((U⁻¹ : Rˣ) : R)) := by
    have hidem : (U : R) * e * ((U⁻¹ : Rˣ) : R) * ((U : R) * e * ((U⁻¹ : Rˣ) : R))
        = (U : R) * e * ((U⁻¹ : Rˣ) : R) := by
      calc (U : R) * e * ((U⁻¹ : Rˣ) : R) * ((U : R) * e * ((U⁻¹ : Rˣ) : R))
          = (U : R) * e * (((U⁻¹ : Rˣ) : R) * (U : R)) * e * ((U⁻¹ : Rˣ) : R) := by noncomm_ring
        _ = (U : R) * (e * e) * ((U⁻¹ : Rˣ) : R) := by rw [hUU']; noncomm_ring
        _ = (U : R) * e * ((U⁻¹ : Rˣ) : R) := by rw [hee]
    exact hidem
  have h1 : (e + (U : R)) * ((1 - e) * ((U⁻¹ : Rˣ) : R))
      = 1 - (U : R) * e * ((U⁻¹ : Rˣ) : R) := by
    calc (e + (U : R)) * ((1 - e) * ((U⁻¹ : Rˣ) : R))
        = (e - e * e) * ((U⁻¹ : Rˣ) : R) + (U : R) * ((U⁻¹ : Rˣ) : R)
          - (U : R) * e * ((U⁻¹ : Rˣ) : R) := by noncomm_ring
      _ = 1 - (U : R) * e * ((U⁻¹ : Rˣ) : R) := by rw [hee, hUU]; noncomm_ring
  have h2 : (1 - (e + (U : R))) * -(e * ((U⁻¹ : Rˣ) : R)) = (U : R) * e * ((U⁻¹ : Rˣ) : R) := by
    calc (1 - (e + (U : R))) * -(e * ((U⁻¹ : Rˣ) : R))
        = (e * e - e) * ((U⁻¹ : Rˣ) : R) + (U : R) * e * ((U⁻¹ : Rˣ) : R) := by noncomm_ring
      _ = (U : R) * e * ((U⁻¹ : Rˣ) : R) := by rw [hee]; noncomm_ring
  exact ⟨(1 - e) * ((U⁻¹ : Rˣ) : R), -(e * ((U⁻¹ : Rˣ) : R)),
    by rw [h1]; exact hGG.one_sub, by rw [h2]; exact hGG, by rw [h1, h2]; abel⟩

/-! ## Abelian rings -/

/-- In a ring with no nonzero square-zero elements, every idempotent is central: for `e`
idempotent and any `x`, both `e * x * (1 - e)` and `(1 - e) * x * e` square to zero. -/
theorem isAbelianRing_of_sq_eq_zero (h : ∀ x : R, x * x = 0 → x = 0) : IsAbelianRing R := by
  intro e he x
  have hee : e * e = e := he.eq
  have hl : e * (1 - e) = 0 := by rw [mul_sub, mul_one, hee, sub_self]
  have hr : (1 - e) * e = 0 := by rw [sub_mul, one_mul, hee, sub_self]
  have h1 : e * x * (1 - e) = 0 := by
    refine h _ ?_
    calc e * x * (1 - e) * (e * x * (1 - e))
        = e * x * ((1 - e) * e) * x * (1 - e) := by noncomm_ring
      _ = 0 := by rw [hr]; noncomm_ring
  have h2 : (1 - e) * x * e = 0 := by
    refine h _ ?_
    calc (1 - e) * x * e * ((1 - e) * x * e)
        = (1 - e) * x * (e * (1 - e)) * x * e := by noncomm_ring
      _ = 0 := by rw [hl]; noncomm_ring
  have e1 : e * x - e * x * e = 0 := by rw [← h1]; noncomm_ring
  have e2 : x * e - e * x * e = 0 := by rw [← h2]; noncomm_ring
  rw [sub_eq_zero.mp e1, sub_eq_zero.mp e2]

/-- **An abelian ring is Dedekind finite.** If `x * y = 1` then `e := y * x` is a central
idempotent, and `e = e * (x * y) = x * (e * y) = x * y = 1`. -/
theorem isDedekindFiniteMonoid_of_isAbelianRing (h : IsAbelianRing R) :
    IsDedekindFiniteMonoid R where
  mul_eq_one_symm {x y} hxy := by
    have he : IsIdempotentElem (y * x) := by
      have hidem : y * x * (y * x) = y * x := by
        calc y * x * (y * x) = y * (x * y) * x := by noncomm_ring
          _ = y * x := by rw [hxy, mul_one]
      exact hidem
    have hc := h _ he x
    have hey : y * x * y = y := by
      calc y * x * y = y * (x * y) := by rw [mul_assoc]
        _ = y := by rw [hxy, mul_one]
    calc y * x = y * x * (x * y) := by rw [hxy, mul_one]
      _ = (y * x * x) * y := by noncomm_ring
      _ = (x * (y * x)) * y := by rw [hc]
      _ = x * (y * x * y) := by noncomm_ring
      _ = x * y := by rw [hey]
      _ = 1 := hxy

/-- **An abelian exchange ring is clean** (Nicholson 1977, Prop. 1.8(2)).

For `a : R`, the exchange condition at `(a, 1 - a)` gives `r, s` with `e := a * r` idempotent —
hence central — and `1 - e = (1 - a) * s`. Then `u := a - (1 - e)` has the explicit right
inverse `r * e - s * (1 - e)`, and abelian rings are Dedekind finite, so `u` is a unit;
`a = (1 - e) + u` is the clean decomposition. -/
theorem isClean_of_isExchange_of_isAbelianRing (hex : IsExchange R) (hab : IsAbelianRing R) :
    IsClean R := by
  have hdf := isDedekindFiniteMonoid_of_isAbelianRing hab
  intro a
  obtain ⟨r, s, he, -, hsum⟩ := hex a (1 - a) (by abel)
  set e := a * r with hedef
  have har : a * r = e := hedef.symm
  have hee : e * e = e := he.eq
  have hcen : ∀ x : R, e * x = x * e := hab e he
  have hf : (1 - a) * s = 1 - e := eq_sub_of_add_eq' hsum
  have hel : e * (1 - e) = 0 := by rw [mul_sub, mul_one, hee, sub_self]
  refine ⟨1 - e, a - (1 - e), he.one_sub, ?_, by abel⟩
  have t1 : (a - (1 - e)) * (r * e) = e := by
    calc (a - (1 - e)) * (r * e) = (a * r) * e - r * e + e * (r * e) := by noncomm_ring
      _ = e * e - r * e + (r * e) * e := by rw [har, hcen (r * e)]
      _ = e - r * e + r * e := by rw [hee, mul_assoc, hee]
      _ = e := by abel
  have hes : e * (s * (1 - e)) = 0 := by
    calc e * (s * (1 - e)) = (e * s) * (1 - e) := by noncomm_ring
      _ = s * (e * (1 - e)) := by rw [hcen s]; noncomm_ring
      _ = 0 := by rw [hel, mul_zero]
  have t2 : (a - (1 - e)) * (s * (1 - e)) = -(1 - e) := by
    calc (a - (1 - e)) * (s * (1 - e))
        = -(((1 - a) * s) * (1 - e)) + e * (s * (1 - e)) := by noncomm_ring
      _ = -((1 - e) * (1 - e)) := by rw [hes, hf]; abel
      _ = -(1 - e) := by rw [(he.one_sub).eq]
  refine isUnit_of_mul_eq_one_of_isDedekindFinite hdf (v := r * e - s * (1 - e)) ?_
  calc (a - (1 - e)) * (r * e - s * (1 - e))
      = (a - (1 - e)) * (r * e) - (a - (1 - e)) * (s * (1 - e)) := by noncomm_ring
    _ = e - -(1 - e) := by rw [t1, t2]
    _ = 1 := by abel

/-! ## Abelian unit-regular rings are clean -/

/-- In an abelian ring, unit regularity already gives cleanness: if `a = w * e` with `e` a
*central* idempotent and `w` a unit, then `a - (1 - e) = w * e - (1 - e)` is a unit with inverse
`w⁻¹ * e - (1 - e)`.

(The general "unit regular ⟹ clean" follows from Camillo–Khurana, Theorem 1, as in `DartLean.T48`.
This proof treats the abelian case.) -/
theorem isClean_of_isUnitRegular_of_isAbelianRing (hur : IsUnitRegular R) (hab : IsAbelianRing R) :
    IsClean R := by
  have hdf := isDedekindFiniteMonoid_of_isAbelianRing hab
  intro a
  obtain ⟨e, w, he, rfl⟩ := hur.exists_unit_mul_isIdempotentElem a
  have hee : e * e = e := he.eq
  have hcen : ∀ x : R, e * x = x * e := hab e he
  have hel : e * (1 - e) = 0 := by rw [mul_sub, mul_one, hee, sub_self]
  have her : (1 - e) * e = 0 := by rw [sub_mul, one_mul, hee, sub_self]
  refine ⟨1 - e, (w : R) * e - (1 - e), he.one_sub, ?_, by abel⟩
  refine isUnit_of_mul_eq_one_of_isDedekindFinite hdf
    (v := ((w⁻¹ : Rˣ) : R) * e - (1 - e)) ?_
  have c1 : (w : R) * e * (((w⁻¹ : Rˣ) : R) * e) = e := by
    calc (w : R) * e * (((w⁻¹ : Rˣ) : R) * e) = (w : R) * (e * ((w⁻¹ : Rˣ) : R)) * e := by
          noncomm_ring
      _ = (w : R) * (((w⁻¹ : Rˣ) : R) * e) * e := by rw [hcen ((w⁻¹ : Rˣ) : R)]
      _ = ((w : R) * ((w⁻¹ : Rˣ) : R)) * (e * e) := by noncomm_ring
      _ = e := by rw [w.mul_inv, hee, one_mul]
  have c2 : (w : R) * e * (1 - e) = 0 := by rw [mul_assoc, hel, mul_zero]
  have c3 : (1 - e) * (((w⁻¹ : Rˣ) : R) * e) = 0 := by
    calc (1 - e) * (((w⁻¹ : Rˣ) : R) * e) = (1 - e) * (e * ((w⁻¹ : Rˣ) : R)) := by
          rw [hcen ((w⁻¹ : Rˣ) : R)]
      _ = ((1 - e) * e) * ((w⁻¹ : Rˣ) : R) := by noncomm_ring
      _ = 0 := by rw [her, zero_mul]
  calc ((w : R) * e - (1 - e)) * (((w⁻¹ : Rˣ) : R) * e - (1 - e))
      = (w : R) * e * (((w⁻¹ : Rˣ) : R) * e) - (w : R) * e * (1 - e)
        - (1 - e) * (((w⁻¹ : Rˣ) : R) * e) + (1 - e) * (1 - e) := by noncomm_ring
    _ = e + (1 - e) := by rw [c1, c2, c3, (he.one_sub).eq]; abel
    _ = 1 := by abel

/-! ## Local rings

Bass' elementary observation: in a local ring `x + y = 1` forces one of `x`, `y` to be a unit.
That single fact gives cleanness outright, and — once one knows local rings are Dedekind finite,
which follows from the triviality of their idempotents — stable range 1 as well. -/

/-- **A local ring is abelian**: its only idempotents are `0` and `1`, and those are central. -/
theorem isAbelianRing_of_isLocalRing [IsLocalRing R] : IsAbelianRing R := by
  intro e he x
  rcases IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing he with rfl | rfl <;> simp

/-- In a local ring a left inverse is a two-sided inverse: `w * a = 1` makes `a` a unit. -/
theorem isUnit_of_mul_eq_one_left_of_isLocalRing [IsLocalRing R] {a w : R} (h : w * a = 1) :
    IsUnit a :=
  isUnit_of_mul_eq_one_of_isDedekindFinite inferInstance (IsDedekindFiniteMonoid.mul_eq_one_symm h)

/-- **Every local ring is clean** (`PROP_000023 ⟹ PROP_000052`).

For `a : R`, `a + (1 - a) = 1`, so either `a` is a unit — and `a = 0 + a` is clean — or `1 - a`
is, and `a = 1 + (a - 1)` is clean. -/
theorem isClean_of_isLocalRing [IsLocalRing R] : IsClean R := by
  intro a
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self a with hu | hu
  · exact ⟨0, a, IsIdempotentElem.zero, hu, by rw [zero_add]⟩
  · refine ⟨1, a - 1, IsIdempotentElem.one, ?_, by abel⟩
    simpa using hu.neg

/-- **Every local ring has stable range 1** (`PROP_000023 ⟹ PROP_000027`), Bass' observation.

Given `x * a + b = 1`, locality says `x * a` or `b` is a unit.

* If `b = u` is a unit, `y := (1 - a) * u⁻¹` gives `a + y * b = 1`.
* If `x * a` is a unit, say `v * (x * a) = 1`, then `a` has the left inverse `v * x`, hence is
  itself a unit because a local ring is Dedekind finite; take `y := 0`.

(Cf. Bass, *K-theory and stable algebra*, Publ. IHÉS 22 (1964); Lam, *A crash course on stable
range, cancellation, substitution and exchange*, J. Algebra Appl. 3 (2004), §2.) -/
theorem isStableRange1_of_isLocalRing [IsLocalRing R] : IsStableRange1 R := by
  intro a b x hx
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hx with hu | hu
  · obtain ⟨v, hv⟩ := hu.exists_left_inv
    refine ⟨0, ?_⟩
    rw [zero_mul, add_zero]
    exact isUnit_of_mul_eq_one_left_of_isLocalRing (w := v * x) (by rw [mul_assoc]; exact hv)
  · obtain ⟨U, rfl⟩ := hu
    refine ⟨(1 - a) * ((U⁻¹ : Rˣ) : R), ?_⟩
    have key : a + (1 - a) * ((U⁻¹ : Rˣ) : R) * (U : R) = 1 := by
      rw [mul_assoc, U.inv_mul, mul_one]; abel
    rw [key]
    exact isUnit_one

/-! ## Transport along surjections and the Jacobson radical -/

variable {S : Type u} [Ring S]

/-- Unit regularity passes to any quotient (indeed along any surjective ring hom): push the
witness unit `a = a * u * a` of a preimage forward. -/
theorem IsUnitRegular.surjective (h : IsUnitRegular R) (φ : R →+* S)
    (hφ : Function.Surjective φ) : IsUnitRegular S := by
  intro b
  obtain ⟨a, rfl⟩ := hφ b
  obtain ⟨u, hu⟩ := h a
  exact ⟨Units.map (φ : R →* S) u, by simpa using congrArg φ hu⟩

/-- Cleanness passes to any quotient (indeed along any surjective ring hom): push the
decomposition `a = e + u` of a preimage forward. -/
theorem IsClean.surjective (h : IsClean R) (φ : R →+* S) (hφ : Function.Surjective φ) :
    IsClean S := by
  intro b
  obtain ⟨a, rfl⟩ := hφ b
  obtain ⟨e, u, he, hu, rfl⟩ := h a
  exact ⟨φ e, φ u, he.map φ, hu.map φ, by rw [map_add]⟩

/-- The exchange condition passes to any quotient (indeed along any surjective ring hom). -/
theorem IsExchange.surjective (h : IsExchange R) (φ : R →+* S) (hφ : Function.Surjective φ) :
    IsExchange S := by
  intro α β hαβ
  obtain ⟨a, rfl⟩ := hφ α
  obtain rfl : β = φ (1 - a) := by rw [map_sub, map_one, ← hαβ]; abel
  obtain ⟨r, s, hr, hs, hsum⟩ := h a (1 - a) (by abel)
  refine ⟨φ r, φ s, ?_, ?_, ?_⟩
  · rw [← map_mul]; exact hr.map φ
  · rw [← map_mul]; exact hs.map φ
  · rw [← map_mul, ← map_mul, ← map_add, hsum, map_one]

/-- **Idempotents lift along any surjection out of an exchange ring.**

Given an idempotent `b` in the image, lift it to `a`, and let `e := a * r` be the exchange
idempotent for `(a, 1 - a)`. Writing `c := φ e` one gets `b * c = c` because `c ∈ b · S`, and
`b * c = b` from `(1 - b) * (1 - c) = 1 - c`; hence `φ e = b`. -/
theorem IsExchange.exists_isIdempotentElem_map_eq (h : IsExchange R) (φ : R →+* S)
    (hφ : Function.Surjective φ) {b : S} (hb : IsIdempotentElem b) :
    ∃ e : R, IsIdempotentElem e ∧ φ e = b := by
  obtain ⟨a, rfl⟩ := hφ b
  obtain ⟨r, s, hr, hs, hsum⟩ := h a (1 - a) (by abel)
  refine ⟨a * r, hr, ?_⟩
  have hbb : φ a * φ a = φ a := hb.eq
  have hc1 : φ a * φ (a * r) = φ (a * r) := by
    rw [map_mul, ← mul_assoc, hbb]
  have hmap : (1 : S) - φ a = φ (1 - a) := by rw [map_sub, map_one]
  have hc2 : (1 - φ a) * φ s = 1 - φ (a * r) := by
    have hsum' : φ (a * r) + (1 - φ a) * φ s = 1 := by
      rw [hmap, ← map_mul, ← map_add, hsum, map_one]
    exact eq_sub_of_add_eq' hsum'
  have hbs : (1 - φ a) * (1 - φ a) = 1 - φ a := (hb.one_sub).eq
  have h3 : (1 - φ a) * (1 - φ (a * r)) = 1 - φ (a * r) := by
    rw [← hc2, ← mul_assoc, hbs]
  have h5 : φ a * φ (a * r) - φ a = (1 - φ a) * (1 - φ (a * r)) - (1 - φ (a * r)) := by
    noncomm_ring
  rw [h3, sub_self] at h5
  rw [← hc1, sub_eq_zero.mp h5]

variable (R) in
/-- Units lift modulo the Jacobson radical (the noncommutative statement; Mathlib only has the
commutative `Ideal.isUnit_of_sub_one_mem_jacobson_bot`). -/
theorem isUnit_of_isUnit_quotient_jacobson {u : R}
    (h : IsUnit (Ideal.Quotient.mk (Ring.jacobson R) u)) : IsUnit u := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (I := Ring.jacobson R) (↑w⁻¹)
  have e1 : Ideal.Quotient.mk (Ring.jacobson R) (v * u) = 1 := by
    rw [map_mul, hv, ← hw]; exact w.inv_mul
  have e2 : Ideal.Quotient.mk (Ring.jacobson R) (u * v) = 1 := by
    rw [map_mul, hv, ← hw]; exact w.mul_inv
  have m1 : v * u - 1 ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, e1, map_one, sub_self]
  have m2 : u * v - 1 ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, e2, map_one, sub_self]
  have U1 : IsUnit (v * u) := by
    have h' := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp m1 1
    rw [one_mul] at h'
    rwa [show (1 : R) + (v * u - 1) = v * u by abel] at h'
  have U2 : IsUnit (u * v) := by
    have h' := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp m2 1
    rw [one_mul] at h'
    rwa [show (1 : R) + (u * v - 1) = u * v by abel] at h'
  obtain ⟨s, hs⟩ := U2.exists_right_inv
  obtain ⟨t, ht⟩ := U1.exists_left_inv
  have hR : u * (v * s) = 1 := by rw [← mul_assoc]; exact hs
  have hL : t * v * u = 1 := by rw [mul_assoc]; exact ht
  have hEq : t * v = v * s := by
    calc t * v = t * v * (u * (v * s)) := by rw [hR, mul_one]
      _ = t * v * u * (v * s) := by rw [← mul_assoc]
      _ = v * s := by rw [hL, one_mul]
  exact ⟨⟨u, v * s, hR, by rw [← hEq]; exact hL⟩, rfl⟩

/-- **Stable range 1 descends from `R ⧸ J(R)`.** Solve the unimodular relation in the quotient
and lift the resulting unit with `isUnit_of_isUnit_quotient_jacobson`. -/
theorem isStableRange1_of_quotient_jacobson (h : IsStableRange1 (R ⧸ Ring.jacobson R)) :
    IsStableRange1 R := by
  intro a b x hx
  obtain ⟨y', hy⟩ := h (Ideal.Quotient.mk (Ring.jacobson R) a)
      (Ideal.Quotient.mk (Ring.jacobson R) b) (Ideal.Quotient.mk (Ring.jacobson R) x)
      (by rw [← map_mul, ← map_add, hx, map_one])
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y'
  refine ⟨y, isUnit_of_isUnit_quotient_jacobson R ?_⟩
  rw [map_add, map_mul]
  exact hy

/-- **Cleanness descends from `R ⧸ J(R)`** as soon as idempotents lift modulo `J(R)`. -/
theorem isClean_of_quotient_jacobson
    (hlift : ∀ b : R ⧸ Ring.jacobson R, IsIdempotentElem b →
      ∃ e : R, IsIdempotentElem e ∧ Ideal.Quotient.mk (Ring.jacobson R) e = b)
    (h : IsClean (R ⧸ Ring.jacobson R)) : IsClean R := by
  intro a
  obtain ⟨e', u', he', hu', ha'⟩ := h (Ideal.Quotient.mk (Ring.jacobson R) a)
  obtain ⟨e, he, hee⟩ := hlift e' he'
  refine ⟨e, a - e, he, ?_, by abel⟩
  refine isUnit_of_isUnit_quotient_jacobson R ?_
  have hmk : Ideal.Quotient.mk (Ring.jacobson R) (a - e) = u' := by
    rw [map_sub, hee, ha']; abel
  rw [hmk]
  exact hu'

/-! ## Quasi-duo rings -/

/-- **A left quasi-duo ring has reduced `R ⧸ J(R)`** — here in the "no nonzero square-zero
element" form, which is what `isAbelianRing_of_sq_eq_zero` consumes.

Every maximal *left* ideal `M` is two-sided by hypothesis, so if `a * a ∈ M` and `a ∉ M` then
`M + R * a = ⊤` gives `m + c * a = 1`, whence `a = m * a + c * (a * a) ∈ M` — a contradiction.
As `J(R) = ⋂ M`, this gives the statement modulo the radical.

(H.-P. Yu, *On quasi-duo rings*, Glasgow Math. J. 37 (1995), 21–31, Lemma 2.3: `R ⧸ J(R)` of a
left quasi-duo ring embeds in a product of division rings.) -/
theorem sq_eq_zero_of_quasiDuo (hqd : P96.left R) :
    ∀ z : R ⧸ Ring.jacobson R, z * z = 0 → z = 0 := by
  intro z hz
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hz
  rw [Ideal.Quotient.eq_zero_iff_mem, Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  intro M hM
  have hMmax : Ideal.IsMaximal M := hM
  have hMts : Ideal.IsTwoSided M := ⟨fun {x} y hx ↦ hqd M hMmax x hx y⟩
  have haa : a * a ∈ M := Ring.jacobson_le_of_isMaximal (m := M) hz
  by_contra haM
  have htop : M ⊔ Ideal.span {a} = ⊤ := by
    by_contra hcon
    have hEq : M = M ⊔ Ideal.span {a} := hMmax.eq_of_le hcon le_sup_left
    exact haM (hEq ▸ (le_sup_right : Ideal.span {a} ≤ M ⊔ Ideal.span {a})
      (Ideal.mem_span_singleton_self a))
  have h1 : (1 : R) ∈ M ⊔ Ideal.span {a} := htop ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at h1
  obtain ⟨m, hm, y, hy, hsum⟩ := h1
  rw [Ideal.mem_span_singleton'] at hy
  obtain ⟨c, rfl⟩ := hy
  have hae : a = m * a + c * (a * a) := by
    calc a = (m + c * a) * a := by rw [hsum, one_mul]
      _ = m * a + c * (a * a) := by noncomm_ring
  exact haM (hae ▸ Ideal.add_mem M (Ideal.mul_mem_right a M hm) (Ideal.mul_mem_left M c haa))

/-! ## Semisimple rings are unit regular

The route is Artin–Wedderburn: unit regularity transports along ring isomorphisms and finite
products, and `Mₙ(D) ≅ End_{Dᵐᵒᵖ}((Dᵐᵒᵖ)ⁿ)` is the endomorphism ring of a finite-dimensional
vector space, where unit regularity is the rank-nullity statement that a complement of the kernel
maps isomorphically onto the image while the kernel and a complement of the image have equal
dimension. -/

/-- Unit regularity transports along a ring isomorphism. -/
theorem IsUnitRegular.of_ringEquiv {A : Type*} {B : Type*} [Ring A] [Ring B] (h : IsUnitRegular A)
    (φ : A ≃+* B) : IsUnitRegular B := by
  intro y
  obtain ⟨u, hu⟩ := h (φ.symm y)
  refine ⟨Units.map (φ : A →* B) u, ?_⟩
  have := congrArg φ hu
  simpa using this

/-- Unit regularity is inherited by (arbitrary) products. -/
theorem isUnitRegular_pi {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)]
    (h : ∀ i, IsUnitRegular (A i)) : IsUnitRegular (∀ i, A i) := by
  intro x
  choose u hu using fun i ↦ h i (x i)
  refine ⟨⟨fun i ↦ ((u i : (A i)ˣ) : A i), fun i ↦ (((u i)⁻¹ : (A i)ˣ) : A i), ?_, ?_⟩, ?_⟩
  · funext i; exact (u i).mul_inv
  · funext i; exact (u i).inv_mul
  · funext i
    exact hu i

/-- **The endomorphism ring of a finite-dimensional vector space is unit regular.**

Pick a complement `C` of `ker f` and a complement `U` of `range f`. Then `f` restricts to an
isomorphism `e₁ : C ≃ range f`, and rank-nullity forces `finrank (ker f) = finrank U`, giving an
isomorphism `e₂ : ker f ≃ U`. The automorphism `u := e₁⁻¹ ⊕ e₂⁻¹ : range f ⊕ U → C ⊕ ker f`
satisfies `f ∘ u ∘ f = f`, because `u` sends `f v` back into `C` along `e₁⁻¹`. -/
theorem isUnitRegular_moduleEnd (K : Type*) (V : Type*) [DivisionRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] : IsUnitRegular (Module.End K V) := by
  intro f
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl (LinearMap.range f)
  let e₁ : C ≃ₗ[K] (LinearMap.range f) :=
    (Submodule.quotientEquivOfIsCompl (LinearMap.ker f) C hC).symm ≪≫ₗ f.quotKerEquivRange
  have he₁ : ∀ c : C, ((e₁ c : LinearMap.range f) : V) = f (c : V) := by
    intro c; simp [e₁]
  have d1 : Module.finrank K (LinearMap.ker f) + Module.finrank K C = Module.finrank K V :=
    Submodule.finrank_add_eq_of_isCompl hC
  have d2 : Module.finrank K (LinearMap.range f) + Module.finrank K U = Module.finrank K V :=
    Submodule.finrank_add_eq_of_isCompl hU
  have d3 : Module.finrank K C = Module.finrank K (LinearMap.range f) := e₁.finrank_eq
  have d4 : Module.finrank K (LinearMap.ker f) = Module.finrank K U := by omega
  let e₂ : (LinearMap.ker f) ≃ₗ[K] U := LinearEquiv.ofFinrankEq _ _ d4
  let u : V ≃ₗ[K] V :=
    (Submodule.prodEquivOfIsCompl (LinearMap.range f) U hU).symm ≪≫ₗ
      (e₁.symm.prodCongr e₂.symm) ≪≫ₗ (Submodule.prodEquivOfIsCompl C (LinearMap.ker f) hC.symm)
  have hu : ∀ w : LinearMap.range f, u (w : V) = ((e₁.symm w : C) : V) := by
    intro w; simp [u]
  have key : ∀ v : V, f (u (f v)) = f v := by
    intro v
    have hw : f v ∈ LinearMap.range f := ⟨v, rfl⟩
    rw [hu ⟨f v, hw⟩, ← he₁ (e₁.symm ⟨f v, hw⟩)]
    simp
  have hunit : IsUnit (u.toLinearMap : Module.End K V) := by
    rw [Module.End.isUnit_iff]; exact u.bijective
  refine ⟨hunit.unit, ?_⟩
  rw [show (hunit.unit : Module.End K V) = u.toLinearMap from hunit.unit_spec]
  ext v
  simpa using (key v).symm

/-- `Mₙ(D) ≃+* End_{Dᵐᵒᵖ}((Dᵐᵒᵖ)ⁿ)`: a matrix ring over a division ring (indeed over any ring)
is the endomorphism ring of a finite-dimensional vector space over the opposite division ring. -/
noncomputable def matrixRingEquivModuleEnd (D : Type*) [Ring D] (d : ℕ) :
    Matrix (Fin d) (Fin d) D ≃+* Module.End Dᵐᵒᵖ (Fin d → Dᵐᵒᵖ) :=
  (RingEquiv.mapMatrix (RingEquiv.opOp D)).trans
    ((RingEquiv.mapMatrix (RingEquiv.moduleEndSelf Dᵐᵒᵖ)).trans
      (endVecRingEquivMatrixEnd (Fin d) Dᵐᵒᵖ Dᵐᵒᵖ).symm)

/-- **Matrix rings over a division ring are unit regular**, via `matrixRingEquivModuleEnd`. -/
theorem isUnitRegular_matrix_divisionRing (D : Type*) [DivisionRing D] (d : ℕ) :
    IsUnitRegular (Matrix (Fin d) (Fin d) D) :=
  (isUnitRegular_moduleEnd Dᵐᵒᵖ (Fin d → Dᵐᵒᵖ)).of_ringEquiv (matrixRingEquivModuleEnd D d).symm

/-- **A semisimple ring is unit regular** (Artin–Wedderburn plus
`isUnitRegular_matrix_divisionRing`). -/
theorem isUnitRegular_of_isSemisimpleRing (A : Type u) [Ring A] [IsSemisimpleRing A] :
    IsUnitRegular A := by
  obtain ⟨n, D, d, hD, -, ⟨φ⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing A
  let := hD
  exact (isUnitRegular_pi fun i ↦ isUnitRegular_matrix_divisionRing (D i) (d i)).of_ringEquiv
    φ.symm

/-- **Semisimple rings have stable range 1** — the substantive half of Bass' theorem
"semilocal ⟹ stable range 1" (`RingTheorems/T99`). -/
theorem isStableRange1_of_isSemisimpleRing (A : Type u) [Ring A] [IsSemisimpleRing A] :
    IsStableRange1 A :=
  isStableRange1_of_isUnitRegular (isUnitRegular_of_isSemisimpleRing A)

/-! ## Cleanness: transport, and the reduction of the semisimple case

Cleanness of semisimple rings — the remaining gap of `RingTheorems/T101`, and (via
`isUnitRegular_of_isSemisimpleRing`) a consequence of `RingTheorems/T48` — reduces by the same
Artin–Wedderburn transport to cleanness of `End K V` for a finite-dimensional vector space. That
reduction is `isClean_of_isSemisimpleRing_of_moduleEnd` below; the vector-space statement itself
is still open. -/

/-- Cleanness transports along a ring isomorphism. -/
theorem IsClean.of_ringEquiv {A : Type*} {B : Type*} [Ring A] [Ring B] (h : IsClean A)
    (φ : A ≃+* B) : IsClean B := by
  intro b
  obtain ⟨e, u, he, hu, hb⟩ := h (φ.symm b)
  refine ⟨φ e, φ u, ?_, hu.map (φ : A →+* B), ?_⟩
  · have := congrArg φ he.eq
    simpa [IsIdempotentElem] using this
  · have := congrArg φ hb
    simpa using this

/-- Cleanness is inherited by products. -/
theorem isClean_pi {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)] (h : ∀ i, IsClean (A i)) :
    IsClean (∀ i, A i) := by
  intro a
  choose e u he hu ha using fun i ↦ h i (a i)
  have hidem : IsIdempotentElem e := by funext i; exact (he i).eq
  have hex : ∀ i, ∃ v : A i, u i * v = 1 ∧ v * u i = 1 := by
    intro i
    obtain ⟨U, hU⟩ := hu i
    exact ⟨((U⁻¹ : (A i)ˣ) : A i), by rw [← hU]; exact U.mul_inv, by rw [← hU]; exact U.inv_mul⟩
  choose v hv1 hv2 using hex
  have hunit : IsUnit u :=
    ⟨⟨u, v, by funext i; exact hv1 i, by funext i; exact hv2 i⟩, rfl⟩
  exact ⟨e, u, hidem, hunit, by funext i; exact ha i⟩

/-- Stable range 1 transports along a ring isomorphism. -/
theorem IsStableRange1.of_ringEquiv {A : Type*} {B : Type*} [Ring A] [Ring B]
    (h : IsStableRange1 A) (φ : A ≃+* B) : IsStableRange1 B := by
  intro a b x hx
  have hx' : φ.symm x * φ.symm a + φ.symm b = 1 := by
    have := congrArg φ.symm hx
    simpa using this
  obtain ⟨y, hy⟩ := h (φ.symm a) (φ.symm b) (φ.symm x) hx'
  refine ⟨φ y, ?_⟩
  have := hy.map (φ : A →+* B)
  simpa using this

/-- **Cleanness of semisimple rings reduces to cleanness of `End K V`** for `V` a
finite-dimensional vector space over a division ring `K`, by Artin–Wedderburn plus
`matrixRingEquivModuleEnd`. -/
theorem isClean_of_isSemisimpleRing_of_moduleEnd
    (H : ∀ (K W : Type u) [DivisionRing K] [AddCommGroup W] [Module K W] [FiniteDimensional K W],
      IsClean (Module.End K W))
    (A : Type u) [Ring A] [IsSemisimpleRing A] : IsClean A := by
  obtain ⟨n, D, d, hD, -, ⟨φ⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing A
  let := hD
  refine (isClean_pi fun i ↦ ?_).of_ringEquiv φ.symm
  exact (H (D i)ᵐᵒᵖ (Fin (d i) → (D i)ᵐᵒᵖ)).of_ringEquiv (matrixRingEquivModuleEnd (D i) (d i)).symm

end DartLean
