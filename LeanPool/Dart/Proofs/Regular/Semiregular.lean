/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P50.Def

/-! # Semiregular rings and Nicholson's criterion

DART's `PROP_000050` ("semiregular", `P50`) is the conjunction

* `P50.LiftRad R` — idempotents of `R ⧸ J(R)` lift to idempotents of `R`, and
* `P14 (R ⧸ J(R))` — `R ⧸ J(R)` is von Neumann regular.

Verifying that pair directly is awkward, because the lifting half is not a consequence of the
regularity half.  Nicholson's elementwise criterion replaces it by a single condition, and that is
what every concrete proof of semiregularity in this repository actually produces:

> for every `x : R` there is an idempotent `e ∈ R x` with `x * (1 - e) ∈ J(R)`.

This is verbatim condition (2′) of W. K. Nicholson & M. F. Yousif, *Quasi-Frobenius Rings*, CUP
2003, **Lemma B.40**, whose other equivalents are "`R ⧸ R x` has a projective cover" and
"`x` differs from a von Neumann regular element by an element of `J(R)`".  N&Y *define* a
semiregular ring exactly as DART's `PROP_000050` does — "`R ⧸ J` is von Neumann regular and
idempotents lift modulo `J`" (§1.3) — and record there that this is equivalent, by Lemma B.40, to
every element satisfying the elementwise condition.  The notion is due to W. K. Nicholson,
*Semiregular modules and rings*, Canad. J. Math. **28** (1976), 1105–1120.

(Lemma B.40 also lists the right-handed form (2), `e ∈ xR` with `(1 - e) x ∈ J(R)`; per this
repository's left-handed convention (2′) is the one used here.  `P50` is symmetric, so
nothing is lost.)

`IsSemiregularRing` is that condition, and `p50_of_isSemiregularRing` is the bridge to `P50`.

The lifting argument `exists_isIdempotentElem_sub_mem_jacobson_of_lift` and the unit criterion
`isUnit_of_mul_sub_one_mem_jacobson` were originally proved for dual rings in
`DartLean/Slop/QuasiFrobenius/DualRing.lean` (Nicholson–Yousif, *Quasi-Frobenius Rings*, CUP 2003,
    §6.4); they
are pure ring theory and live here now, so that `DualRing.lean` and
`DartLean/Slop/CSContinuous/Continuous.lean` (Utumi's theorem for continuous rings) share one copy.
-/

@[expose] public section

namespace DartLean

universe u



section Semiregular

variable {R : Type u} [Ring R]

/-- An element that is a unit modulo `J(R)` — witnessed by a two-sided quasi-inverse — is a
unit. -/
theorem isUnit_of_mul_sub_one_mem_jacobson {u v : R} (h1 : u * v - 1 ∈ Ring.jacobson R)
    (h2 : v * u - 1 ∈ Ring.jacobson R) : IsUnit u := by
  have huv : IsUnit (u * v) := by
    have := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp h1 1
    simpa using this
  have hvu : IsUnit (v * u) := by
    have := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp h2 1
    simpa using this
  obtain ⟨a, ha⟩ := huv.exists_right_inv
  obtain ⟨b, hb⟩ := hvu.exists_left_inv
  have hr : u * (v * a) = 1 := by rw [← mul_assoc]; exact ha
  have hlft : (b * v) * u = 1 := by rw [mul_assoc]; exact hb
  have heq : b * v = v * a := by
    calc b * v = (b * v) * (u * (v * a)) := by rw [hr, mul_one]
      _ = ((b * v) * u) * (v * a) := by rw [← mul_assoc]
      _ = v * a := by rw [hlft, one_mul]
  exact isUnit_iff_exists.mpr ⟨v * a, hr, by rw [← heq]; exact hlft⟩

/-- **The lifting step of Nicholson's criterion** (the `(2′) ⟹ (3)` half of Nicholson–Yousif's
Lemma B.40, in the form needed to lift an idempotent).

If `x * x ≡ x` modulo `J(R)` and `x` admits an idempotent `e ∈ R x` with `x * (1 - e) ∈ J(R)`,
then `x` lifts to an honest idempotent.

Writing `J = J(R)`, the two hypotheses give `x * e ≡ x` and `e * x ≡ e` modulo `J`, so
`u = 1 - e + x` is a unit (its image in `R ⧸ J` has inverse `1 - x + e`) and `u * e * u⁻¹` is an
idempotent congruent to `x`.  Equivalently: `u = x - e` satisfies `e u ≡ 0`, `u e ≡ u` and
`u ² ≡ 0`, so `x ≡ e + u` is the conjugate `(1 + u) e (1 + u)⁻¹` of `e`. -/
theorem exists_isIdempotentElem_sub_mem_jacobson_of_lift {x e : R} (he : IsIdempotentElem e)
    (heA : e ∈ Ideal.span ({x} : Set R)) (hsmall : x * (1 - e) ∈ Ring.jacobson R)
    (hx : x * x - x ∈ Ring.jacobson R) :
    ∃ f : R, IsIdempotentElem f ∧ f - x ∈ Ring.jacobson R := by
  set J := Ring.jacobson R with hJ
  have he' : e * e = e := he
  -- `x - x * e ∈ J`
  have hxe : x - x * e ∈ J := by rwa [mul_sub, mul_one] at hsmall
  -- `e * x - e ∈ J`
  have hex : e * x - e ∈ J := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp heA
    rw [smul_eq_mul] at hc
    have : e * x - e = c * (x * x - x) := by rw [mul_sub, ← mul_assoc, hc]
    rw [this]
    exact Ideal.mul_mem_left _ _ hx
  -- the unit `u = 1 - e + x`
  set u : R := 1 - e + x with hu
  set v : R := 1 - x + e with hv
  have huv : u * v - 1 ∈ J := by
    have hexp : u * v - 1 = (e * x - e) + (x * e - x) - (x * x - x) := by
      have h : u * v - 1 = e * x - e * e - x * x + x * e := by
        simp only [hu, hv]; noncomm_ring
      rw [h, he']; noncomm_ring
    rw [hexp]
    exact J.sub_mem (J.add_mem hex (by simpa using neg_mem hxe)) hx
  have hvu : v * u - 1 ∈ J := by
    have hexp : v * u - 1 = (e * x - e) + (x * e - x) - (x * x - x) := by
      have h : v * u - 1 = e * x - e * e - x * x + x * e := by
        simp only [hu, hv]; noncomm_ring
      rw [h, he']; noncomm_ring
    rw [hexp]
    exact J.sub_mem (J.add_mem hex (by simpa using neg_mem hxe)) hx
  obtain ⟨w, hw⟩ := (isUnit_of_mul_sub_one_mem_jacobson huv hvu).exists_right_inv
  have hwl : w * u = 1 := by
    obtain ⟨w', hw'⟩ := (isUnit_of_mul_sub_one_mem_jacobson huv hvu).exists_left_inv
    have : w' = w := by
      calc w' = w' * (u * w) := by rw [hw, mul_one]
        _ = (w' * u) * w := by rw [mul_assoc]
        _ = w := by rw [hw', one_mul]
    rw [← this]; exact hw'
  refine ⟨u * e * w, ?_, ?_⟩
  · change (u * e * w) * (u * e * w) = u * e * w
    calc (u * e * w) * (u * e * w) = u * e * (w * u) * e * w := by noncomm_ring
      _ = u * (e * e) * w := by rw [hwl]; noncomm_ring
      _ = u * e * w := by rw [he]
  · -- `u * e * w ≡ x` modulo `J`, because `u * e * v ≡ x` and `v ≡ w` up to `J`
    have hmulr : ∀ {a b : R}, a - b ∈ J → ∀ c : R, a * c - b * c ∈ J := by
      intro a b hab c
      have : a * c - b * c = (a - b) * c := by rw [sub_mul]
      rw [this]; exact Ideal.mul_mem_right _ _ hab
    -- `u * e ≡ x` modulo `J`
    have h1 : u * e - x ∈ J := by
      have hcalc : u * e - x = x * e - x := by
        have h : u * e - x = e - e * e + x * e - x := by simp only [hu]; noncomm_ring
        rw [h, he']; noncomm_ring
      rw [hcalc]
      simpa using neg_mem hxe
    -- `u * e * w ≡ x * w` and `x * w ≡ x`
    have h2 : u * e * w - x * w ∈ J := hmulr h1 w
    have h3 : x * w - x ∈ J := by
      have hxu : x * u - x ∈ J := by
        have hcalc : x * u - x = -(x * e - x) + (x * x - x) := by simp only [hu]; noncomm_ring
        rw [hcalc]
        refine J.add_mem ?_ hx
        rw [neg_sub]
        exact hxe
      have : x * w - x = (x - x * u) * w := by
        rw [sub_mul, mul_assoc, hw, mul_one]
      rw [this]
      exact Ideal.mul_mem_right _ _ (by simpa using neg_mem hxu)
    have := J.add_mem h2 h3
    simpa using this

/-- **Nicholson's criterion for semiregularity**, left-handed: for every `x : R` there is an
idempotent `e` in the left ideal `R x` with `x * (1 - e) ∈ J(R)`.

This is condition (2′) of Nicholson–Yousif, *Quasi-Frobenius Rings*, CUP 2003, Lemma B.40, taken
at every element.

`p50_of_isSemiregularRing` shows this implies DART's `PROP_000050`. -/
def IsSemiregularRing (R : Type u) [Ring R] : Prop :=
  ∀ x : R, ∃ e : R, IsIdempotentElem e ∧ e ∈ Ideal.span ({x} : Set R) ∧
    x * (1 - e) ∈ Ring.jacobson R

/-- Nicholson's criterion gives the "lift/rad" half of `P50`. -/
theorem liftRad_of_isSemiregularRing (h : IsSemiregularRing R) : P50.LiftRad R := by
  rw [P50.liftRad_iff]
  intro x hx
  obtain ⟨e, he, hemem, hsmall⟩ := h x
  exact exists_isIdempotentElem_sub_mem_jacobson_of_lift he hemem hsmall hx

/-- Nicholson's criterion gives the "`R ⧸ J(R)` is von Neumann regular" half of `P50`: the
idempotent `e = c * x` supplied by the criterion satisfies `x - x * c * x = x * (1 - e) ∈ J(R)`. -/
theorem isVonNeumannRegular_quotient_of_isSemiregularRing (h : IsSemiregularRing R) :
    IsVonNeumannRegular (R ⧸ Ring.jacobson R) := by
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨e, -, hemem, hsmall⟩ := h x
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hemem
  rw [smul_eq_mul] at hc
  refine ⟨Ideal.Quotient.mk _ c, ?_⟩
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq]
  have hcalc : x - x * c * x = x * (1 - e) := by rw [← hc]; noncomm_ring
  rw [hcalc]
  exact hsmall

/-- **Nicholson's criterion implies DART's `PROP_000050`.** -/
theorem p50_of_isSemiregularRing (h : IsSemiregularRing R) : P50 R :=
  ⟨liftRad_of_isSemiregularRing h, isVonNeumannRegular_quotient_of_isSemiregularRing h⟩

/-- **Pushing an idempotent into a principal left ideal.**  If `g` is an idempotent and `t ≡ g`
modulo `J(R)`, then `w = g t g + (1 - g)` is a unit (it is `1` modulo `J(R)`), it commutes with
`g`, and `f = w⁻¹ g t` is an idempotent lying in the left ideal `R t` with `f ≡ g` modulo `J(R)`.

This is the delicate step of the `P50 ⟹ (2′)` half of Nicholson–Yousif's Lemma B.40
(*Quasi-Frobenius Rings*, CUP 2003): the lifting hypothesis `P50.LiftRad` produces *some*
idempotent congruent to `t`, but semiregularity needs one inside `R t`, and this conjugation
supplies it.  The two identities that make it work are `f * g = g` and `g * f = f`, whence
`f * f = (f * g) * f = g * f = f`.

Stated with the inverse `v` of `w` supplied by the caller so that no `Units` bookkeeping leaks
into the statement. -/
theorem exists_isIdempotentElem_mem_span_of_lift {t g : R} (hg : IsIdempotentElem g)
    (hgt : g - t ∈ Ring.jacobson R) :
    ∃ f : R, IsIdempotentElem f ∧ f ∈ Ideal.span ({t} : Set R) ∧ f - g ∈ Ring.jacobson R := by
  set J := Ring.jacobson R with hJ
  have hg3 : g * g * g = g := by rw [hg.eq, hg.eq]
  have htg : t - g ∈ J := by simpa using neg_mem hgt
  set w : R := g * t * g + (1 - g) with hw
  have hwJ : w - 1 ∈ J := by
    have h1 : w - 1 = g * (t - g) * g + (g * g * g - g) := by rw [hw]; noncomm_ring
    rw [h1, hg3, sub_self, add_zero]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ htg)
  have hwunit : IsUnit w := by
    have h := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hwJ 1
    have hrw : (1 : R) + 1 * (w - 1) = w := by noncomm_ring
    rwa [hrw] at h
  obtain ⟨u, hu⟩ := hwunit
  set v : R := ((u⁻¹ : Rˣ) : R) with hv
  have hvw : v * w = 1 := by rw [hv, ← hu]; exact u.inv_mul
  have hwv : w * v = 1 := by rw [hv, ← hu]; exact u.mul_inv
  have hvJ : v - 1 ∈ J := by
    have h : v - 1 = v * (1 - w) := by rw [mul_sub, mul_one, hvw]
    rw [h]
    exact Ideal.mul_mem_left _ _ (by simpa using neg_mem hwJ)
  -- `g` commutes with `w`, hence with `v = w⁻¹`
  have hgw : g * w = g * t * g := by
    have h : g * w = g * g * t * g + (g - g * g) := by rw [hw]; noncomm_ring
    rw [h, hg.eq, sub_self, add_zero]
  have hwg : w * g = g * t * g := by
    have h : w * g = g * t * (g * g) + (g - g * g) := by rw [hw]; noncomm_ring
    rw [h, hg.eq, sub_self, add_zero]
  have hgv : g * v = v * g := by
    calc g * v = (v * w) * (g * v) := by rw [hvw, one_mul]
      _ = v * (w * g) * v := by noncomm_ring
      _ = v * (g * w) * v := by rw [hwg, hgw]
      _ = (v * g) * (w * v) := by noncomm_ring
      _ = v * g := by rw [hwv, mul_one]
  refine ⟨v * g * t, ?_, ?_, ?_⟩
  · have hfg : (v * g * t) * g = g := by
      calc (v * g * t) * g = v * (w * g) := by rw [hwg]; noncomm_ring
        _ = (v * w) * g := by noncomm_ring
        _ = g := by rw [hvw, one_mul]
    have hgf : g * (v * g * t) = v * g * t := by
      calc g * (v * g * t) = (g * v) * (g * t) := by noncomm_ring
        _ = (v * g) * (g * t) := by rw [hgv]
        _ = v * (g * g) * t := by noncomm_ring
        _ = v * g * t := by rw [hg.eq]
    change (v * g * t) * (v * g * t) = v * g * t
    calc (v * g * t) * (v * g * t) = (v * g * t) * (g * (v * g * t)) := by rw [hgf]
      _ = ((v * g * t) * g) * (v * g * t) := by noncomm_ring
      _ = g * (v * g * t) := by rw [hfg]
      _ = v * g * t := hgf
  · exact Submodule.mem_span_singleton.mpr ⟨v * g, by rw [smul_eq_mul]⟩
  · -- `v * g * t ≡ 1 * g * g = g` modulo `J`
    have h1 : v * g * t - g * t ∈ J := by
      have hrw : v * g * t - g * t = (v - 1) * (g * t) := by noncomm_ring
      rw [hrw]
      exact Ideal.mul_mem_right _ _ hvJ
    have h2 : g * t - g ∈ J := by
      have hrw : g * t - g = -(g * (g - t)) + (g * g - g) := by noncomm_ring
      rw [hrw, hg.eq, sub_self, add_zero]
      exact neg_mem (Ideal.mul_mem_left _ _ hgt)
    have := J.add_mem h1 h2
    simpa using this

/-- **The converse of Nicholson's criterion**: DART's `PROP_000050` implies the elementwise
condition `IsSemiregularRing`.

This is the `P50 ⟹ (2′)` half of Nicholson–Yousif's Lemma B.40 (*Quasi-Frobenius Rings*, CUP
2003, §1.3); `p50_of_isSemiregularRing` above is the other half, so the two together say
`IsSemiregularRing R ↔ P50 R` (`isSemiregularRing_iff_p50`).

Given `x`, von Neumann regularity of `R ⧸ J(R)` supplies `c` with `x - x c x ∈ J(R)`; then
`t = c x` is idempotent modulo `J(R)`, so `P50.LiftRad` lifts it to an honest idempotent `g`, and
`exists_isIdempotentElem_mem_span_of_lift` conjugates `g` into the left ideal `R t ⊆ R x`.  The
resulting idempotent `f` satisfies `x (1 - f) ≡ x (1 - t) = x - x c x ≡ 0` modulo `J(R)`. -/
theorem isSemiregularRing_of_p50 (h : P50 R) : IsSemiregularRing R := by
  obtain ⟨hlift, hreg⟩ := h
  rw [P50.liftRad_iff] at hlift
  intro x
  set J := Ring.jacobson R with hJ
  -- regularity of `R ⧸ J(R)`: `x - x * c * x ∈ J`
  obtain ⟨z, hz⟩ := hreg (Ideal.Quotient.mk J x)
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hxcx : x - x * c * x ∈ J := by
    rw [← Ideal.Quotient.eq, map_mul, map_mul]
    exact hz
  -- `t = c * x` is idempotent modulo `J`
  have htt : c * x * (c * x) - c * x ∈ J := by
    have hrw : c * x * (c * x) - c * x = -(c * (x - x * c * x)) := by noncomm_ring
    rw [hrw]
    exact neg_mem (Ideal.mul_mem_left _ _ hxcx)
  obtain ⟨g, hg, hgt⟩ := hlift (c * x) htt
  obtain ⟨f, hf, hfmem, hfg⟩ :=
    exists_isIdempotentElem_mem_span_of_lift (t := c * x) (g := g) hg hgt
  refine ⟨f, hf, ?_, ?_⟩
  · -- `R (c x) ⊆ R x`
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hfmem
    rw [smul_eq_mul] at hd
    exact Submodule.mem_span_singleton.mpr ⟨d * c, by rw [smul_eq_mul, mul_assoc, hd]⟩
  · -- `x * (1 - f) ≡ x - x * c * x ≡ 0` modulo `J`
    have h1 : x * f - x * g ∈ J := by
      have hrw : x * f - x * g = -(x * (g - f)) := by noncomm_ring
      rw [hrw]
      exact neg_mem (Ideal.mul_mem_left _ _ (by simpa using neg_mem hfg))
    have h2 : x * g - x * (c * x) ∈ J := by
      have hrw : x * g - x * (c * x) = x * (g - c * x) := by noncomm_ring
      rw [hrw]
      exact Ideal.mul_mem_left _ _ hgt
    have h3 : x * (c * x) - x ∈ J := by
      have hrw : x * (c * x) - x = -(x - x * c * x) := by noncomm_ring
      rw [hrw]
      exact neg_mem hxcx
    have hsum := J.add_mem (J.add_mem h1 h2) h3
    have hrw : x * (1 - f) = -((x * f - x * g) + (x * g - x * (c * x)) + (x * (c * x) - x)) := by
      noncomm_ring
    rw [hrw]
    exact neg_mem hsum

/-- **Nicholson's criterion is equivalent to DART's `PROP_000050`** (Nicholson–Yousif,
*Quasi-Frobenius Rings*, CUP 2003, Lemma B.40, conditions `(2′)` and the definition of
semiregular). -/
theorem isSemiregularRing_iff_p50 : IsSemiregularRing R ↔ P50 R :=
  ⟨p50_of_isSemiregularRing, isSemiregularRing_of_p50⟩

/-- **A corner `eRe` of a semiregular ring is semiregular**, for an *arbitrary* idempotent `e` —
no fullness needed.

The elementwise criterion makes this a two-line computation.  Given `q ∈ eRe`, Nicholson's
criterion in `R` gives an idempotent `g = c q ∈ R q` with `q (1 - g) ∈ J(R)`.  Because `q e = q`,
already `g e = g`, so `f := e g` satisfies `e f = f = f e` (it lies in `eRe`) and
`f ² = e (g e) g = e g = f`.  It lies in `(eRe) q` as `(e c e) q`, and
`q (e - f) = q - q g = q (1 - g) ∈ J(R)`, which is `J(eRe)` by
`corner_mem_jacobson_of_mem_jacobson`. -/
theorem IsSemiregularRing.corner {e : R} (he : IsIdempotentElem e) (h : IsSemiregularRing R) :
    IsSemiregularRing he.Corner := by
  intro q
  obtain ⟨g, hg, hgmem, hsmall⟩ := h q.val
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hgmem
  rw [smul_eq_mul] at hc
  -- `g = c * q.1` already satisfies `g * e = g`
  have hge : g * e = g := by rw [← hc, mul_assoc, Corner.val_mul he q]
  have hfmem : e * g ∈ Subsemigroup.corner e := by
    rw [Subsemigroup.mem_corner_iff he]
    exact ⟨by rw [← mul_assoc, he.eq], by rw [mul_assoc, hge]⟩
  refine ⟨⟨e * g, hfmem⟩, ?_, ?_, ?_⟩
  · apply Subtype.ext
    change (e * g) * (e * g) = e * g
    calc (e * g) * (e * g) = e * ((g * e) * g) := by noncomm_ring
      _ = e * (g * g) := by rw [hge]
      _ = e * g := by rw [hg.eq]
  · refine Submodule.mem_span_singleton.mpr ⟨Corner.proj he c, ?_⟩
    rw [smul_eq_mul]
    apply Subtype.ext
    change (e * c * e) * q.val = e * g
    calc (e * c * e) * q.val = (e * c) * (e * q.val) := by noncomm_ring
      _ = (e * c) * q.val := by rw [Corner.mul_val he q]
      _ = e * (c * q.val) := by noncomm_ring
      _ = e * g := by rw [hc]
  · refine corner_mem_jacobson_of_mem_jacobson he ?_
    change q.val * (e - e * g) ∈ Ring.jacobson R
    have hrw : q.val * (e - e * g) = (q.val * e) - (q.val * e) * g := by noncomm_ring
    rw [hrw, Corner.val_mul he q]
    have : q.val - q.val * g = q.val * (1 - g) := by noncomm_ring
    rw [this]
    exact hsmall

end Semiregular

end DartLean
