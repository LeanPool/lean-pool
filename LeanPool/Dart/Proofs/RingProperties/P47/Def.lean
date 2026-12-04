/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Ring.Idempotent
import Mathlib.Tactic.NoncommRing

/-!
Left-right symmetry of the exchange condition (Nicholson's theorem) following

* D. Khurana, T. Y. Lam, P. P. Nielsen, *Exchange elements in rings, and the equation
  `XA − BX = I`*, Trans. Amer. Math. Soc. **369** (2017), 495–516 (henceforth "KLN").

KLN prove the *element-wise* statement: `a` is right suitable (there is an idempotent
`e ∈ aR` with `1 - e ∈ (1-a)R`) iff `a` is left suitable, by characterizing both via the
same "exchange polynomial" `Pₐ(x) = (1 - x*a) * (1 + (1-a)*x)`:

* left suitability of `a` ↔ `Pₐ(x) = 0` is solvable (KLN Theorem B / Theorem 3.4);
* right suitability of `a` ↔ `(1 + x*(1-a)) * (1 - a*x) = 0` is solvable (the same, read in
  the opposite ring);
* and these two quadratics are *equal as polynomials* — KLN identity (1.1) — so one root `x`
  witnesses both sides simultaneously.

The proofs below follow KLN Theorem 2.1(2), Proposition 3.3, Lemma 3.2(2) and (3.5),
dualized where needed. Everything is elementary and uses the exchange hypothesis at the
single element `a` only.
-/

@[expose] public section

namespace DartLean

open MulOpposite

namespace P47



universe u
variable {R : Type u} [Ring R]

/-- KLN Theorem 2.1(2), "if" direction (left form): a left exchange equation
`x*a - F*x = 1` with `F` idempotent yields left-exchange witnesses for `a`
(namely `(1-F)*x` and `-(F*x)`). `F` is kept abstract so the rewrites below cannot
capture occurrences of `x*a` inside a concrete `F`. -/
theorem left_suitable_of_exchange_eq {a x F : R} (hFF : F * F = F)
    (hxaF : x * a - F * x = 1) :
    ∃ r s : R, IsIdempotentElem (r * a) ∧ IsIdempotentElem (s * (1 - a)) ∧
      r * a + s * (1 - a) = 1 := by
  have hxa1 : x * a = 1 + F * x := sub_eq_iff_eq_add.mp hxaF
  have hFI : IsIdempotentElem F := hFF
  have hra : (1 - F) * x * a = 1 - F := by
    calc (1 - F) * x * a = x * a - F * (x * a) := by noncomm_ring
      _ = (1 + F * x) - F * (1 + F * x) := by rw [hxa1]
      _ = 1 - F + (F * x - F * F * x) := by noncomm_ring
      _ = 1 - F + (F * x - F * x) := by rw [hFF]
      _ = 1 - F := by noncomm_ring
  have hsb : -(F * x) * (1 - a) = F := by
    calc -(F * x) * (1 - a) = F * (x * a) - F * x := by noncomm_ring
      _ = F * (1 + F * x) - F * x := by rw [hxa1]
      _ = F + (F * F * x - F * x) := by noncomm_ring
      _ = F + (F * x - F * x) := by rw [hFF]
      _ = F := by noncomm_ring
  refine ⟨(1 - F) * x, -(F * x), ?_, ?_, ?_⟩
  · rw [hra]; exact hFI.one_sub
  · rw [hsb]; exact hFI
  · rw [hra, hsb]; abel

/-- KLN §3, dualized: a *right* exchange equation `a*x - x*f = 1` (`f` idempotent) forces
the exchange polynomial `(1 - x*a)*(1 + (1-a)*x)` to vanish at the same `x` — via the
right-side factorization `(1 + x*(1-a))*(1 - a*x)` and identity (1.1) — whence
`F := (1-x*a)*(1-a)` is idempotent (Lemma 3.2(2)) and `x*a - F*x = 1` ((3.5)), i.e. `a`
is left suitable. -/
theorem left_witnesses_of_right_exchange_eq {a x f : R} (hf : f * f = f)
    (hax : a * x - x * f = 1) :
    ∃ r s : R, IsIdempotentElem (r * a) ∧ IsIdempotentElem (s * (1 - a)) ∧
      r * a + s * (1 - a) = 1 := by
  have hax1 : a * x = 1 + x * f := sub_eq_iff_eq_add.mp hax
  -- `a*(x*f) = f + x*f`, the dual of KLN Proposition 3.3(C)
  have hA : a * (x * f) = f + x * f := by
    have h0 : (a * x - x * f) * f = f := by rw [hax, one_mul]
    rw [sub_mul, mul_assoc x f f, hf, mul_assoc a x f] at h0
    exact sub_eq_iff_eq_add.mp h0
  -- the right-side reading of the exchange polynomial vanishes at `x`
  have hQ : (1 + x * (1 - a)) * (1 - a * x) = 0 := by
    have h1 : 1 - a * x = -(x * f) := by rw [hax1]; abel
    rw [h1]
    calc (1 + x * (1 - a)) * -(x * f)
        = -(x * f) - x * (x * f - a * (x * f)) := by noncomm_ring
      _ = -(x * f) - x * (x * f - (f + x * f)) := by rw [hA]
      _ = 0 := by noncomm_ring
  -- KLN identity (1.1): the two factorizations are the same polynomial
  have hP : (1 - x * a) * (1 + (1 - a) * x) = 0 := by
    calc (1 - x * a) * (1 + (1 - a) * x)
        = (1 + x * (1 - a)) * (1 - a * x) := by noncomm_ring
      _ = 0 := hQ
  -- KLN Lemma 3.2(2): `F - F*F = Pₐ(x)*a*(1-a)`, so `F` is idempotent
  have hFF : (1 - x * a) * (1 - a) * ((1 - x * a) * (1 - a)) = (1 - x * a) * (1 - a) := by
    have hkey : (1 - x * a) * (1 - a) * ((1 - x * a) * (1 - a)) - (1 - x * a) * (1 - a)
        = -((1 - x * a) * (1 + (1 - a) * x) * (a * (1 - a))) := by noncomm_ring
    rw [hP, zero_mul, neg_zero] at hkey
    exact sub_eq_zero.mp hkey
  -- KLN (3.5): `Pₐ(x) = 1 - (x*a - F*x)`, so `Pₐ(x) = 0` is the left exchange equation
  have hxaF : x * a - (1 - x * a) * (1 - a) * x = 1 := by
    have h35 : (1 - x * a) * (1 + (1 - a) * x)
        = 1 - (x * a - (1 - x * a) * (1 - a) * x) := by noncomm_ring
    rw [hP] at h35
    exact (sub_eq_zero.mp h35.symm).symm
  exact left_suitable_of_exchange_eq hFF hxaF

/-- Normalize DART right-exchange witnesses (`a*r` idempotent, `a*r + (1-a)*s = 1`) into a
right exchange equation `a*x - x*(1 - a*r) = 1` with `x := r*(a*r) - s*(1 - a*r)` (the
dual of the normalization in the proof of KLN Theorem 2.1(2)), and conclude that `a` is
left suitable. -/
theorem left_exchange_of_right_witnesses {a r s : R}
    (he : IsIdempotentElem (a * r)) (hsum : a * r + (1 - a) * s = 1) :
    ∃ r' s' : R, IsIdempotentElem (r' * a) ∧ IsIdempotentElem (s' * (1 - a)) ∧
      r' * a + s' * (1 - a) = 1 := by
  have hf : (1 - a * r) * (1 - a * r) = 1 - a * r := he.one_sub.eq
  have has : a * s = s - (1 - a * r) := by
    have h := eq_sub_of_add_eq' hsum
    rw [sub_mul, one_mul] at h
    rw [← h]; abel
  have hE0 : a * r * (1 - a * r) = 0 := isIdempotentElem_iff_mul_one_sub_self.mp he
  have hax : a * (r * (a * r) - s * (1 - a * r))
      - (r * (a * r) - s * (1 - a * r)) * (1 - a * r) = 1 := by
    have h1 : a * (r * (a * r) - s * (1 - a * r))
        = a * r - (s * (1 - a * r) - (1 - a * r)) := by
      calc a * (r * (a * r) - s * (1 - a * r))
          = a * r * (a * r) - a * s * (1 - a * r) := by noncomm_ring
        _ = a * r - (s - (1 - a * r)) * (1 - a * r) := by rw [he.eq, has]
        _ = a * r - (s * (1 - a * r) - (1 - a * r)) := by rw [sub_mul, hf]
    have h2 : (r * (a * r) - s * (1 - a * r)) * (1 - a * r) = -(s * (1 - a * r)) := by
      calc (r * (a * r) - s * (1 - a * r)) * (1 - a * r)
          = r * (a * r * (1 - a * r)) - s * ((1 - a * r) * (1 - a * r)) := by noncomm_ring
        _ = -(s * (1 - a * r)) := by rw [hE0, hf, mul_zero, zero_sub]
    rw [h1, h2]
    abel
  exact left_witnesses_of_right_exchange_eq hf hax

/-- Nicholson's theorem, element-wise (KLN): if the pair `(a, b)`, `a + b = 1`, has
right-exchange witnesses, it has left-exchange witnesses. -/
theorem left_exchange_of_right {a b : R} (hab : a + b = 1)
    (h : ∃ r s : R, IsIdempotentElem (a * r) ∧ IsIdempotentElem (b * s) ∧ a * r + b * s = 1) :
    ∃ r s : R, IsIdempotentElem (r * a) ∧ IsIdempotentElem (s * b) ∧ r * a + s * b = 1 := by
  obtain ⟨r, s, he, -, hsum⟩ := h
  have hb : b = 1 - a := eq_sub_of_add_eq' hab
  subst hb
  exact left_exchange_of_right_witnesses he hsum

/-- Construct right exchange witnesses from an idempotent in `bR`.

Given an idempotent `f` lying in `b * R` (witnessed by `b * u = f`) such that
`1 - f` is "invertible against `a` on the right" (`(1 - f) * (a * s) = 1 - f`), the element
`g := a * s * (1 - f)` is an idempotent of `a * R` whose complement `1 - g` lies in
`f * R ⊆ b * R`. That is exactly DART's exchange condition for the pair `(a, b)`. -/
theorem right_exchange_of_complement {a b f s u : R}
    (hf : IsIdempotentElem f) (hu : b * u = f) (key : (1 - f) * (a * s) = 1 - f) :
    ∃ r w : R, IsIdempotentElem (a * r) ∧ IsIdempotentElem (b * w) ∧ a * r + b * w = 1 := by
  have hff : IsIdempotentElem (1 - f) := IsIdempotentElem.one_sub hf
  -- `g = a * (s * (1 - f))` is idempotent.
  have hg : IsIdempotentElem (a * (s * (1 - f))) := by
    change a * (s * (1 - f)) * (a * (s * (1 - f))) = a * (s * (1 - f))
    have hre : a * (s * (1 - f)) * (a * (s * (1 - f)))
        = a * s * ((1 - f) * (a * s)) * (1 - f) := by
      simp only [mul_assoc]
    rw [hre, key, mul_assoc (a * s), hff, mul_assoc]
  -- `(1 - f) * (1 - g) = 0`, i.e. `1 - g = f * (1 - g)`.
  have h1 : (1 - f) * (a * (s * (1 - f))) = 1 - f := by
    rw [show a * (s * (1 - f)) = a * s * (1 - f) by rw [mul_assoc], ← mul_assoc, key, hff]
  have hgf : f * (1 - a * (s * (1 - f))) = 1 - a * (s * (1 - f)) := by
    have hz : (1 - f) * (1 - a * (s * (1 - f))) = 0 := by
      rw [mul_sub, mul_one, h1, sub_self]
    rw [sub_mul, one_mul, sub_eq_zero] at hz
    exact hz.symm
  have hbw : b * (u * (1 - a * (s * (1 - f)))) = 1 - a * (s * (1 - f)) := by
    rw [← mul_assoc, hu, hgf]
  refine ⟨s * (1 - f), u * (1 - a * (s * (1 - f))), hg, ?_, ?_⟩
  · rw [hbw]
    exact IsIdempotentElem.one_sub hg
  · rw [hbw, add_sub_cancel]

end P47

/-- DART `PROP_000047` ("exchange"): if `a + b = 1` then there are `r` and `s` such that `a * r`
and `b * s` are idempotents with `a * r + b * s = 1`.

This is DART's definition transcribed verbatim. It is the usual *right* exchange condition:
taking `b = 1 - a`, it says there is an idempotent `e = a * r ∈ a * R` with
`1 - e = b * s ∈ (1 - a) * R`.

**DART marks this `symmetric = true`.** That is Nicholson's theorem (W. K. Nicholson,
*Lifting idempotents and exchange rings*, Trans. Amer. Math. Soc. **229** (1977), 269–278,
Proposition 1.1): the exchange condition is left-right symmetric. The `symmetric` field below
is a real proof, following the element-wise exchange-equation method of Khurana–Lam–Nielsen
(Trans. Amer. Math. Soc. **369** (2017), 495–516); see the `P47` namespace above. -/
@[dart_property]
def P47 : SymmetricRingProperty where
  toPred R := ∀ a b : R, a + b = 1 →
    ∃ r s : R, IsIdempotentElem (a * r) ∧ IsIdempotentElem (b * s) ∧ a * r + b * s = 1
  well_defined {R S} _ _ φ h := by
    intro a b hab
    have hab' : φ.symm a + φ.symm b = 1 := by
      rw [← map_add, hab, map_one]
    obtain ⟨r, s, hr, hs, hrs⟩ := h _ _ hab'
    refine ⟨φ r, φ s, ?_, ?_, ?_⟩
    · have : a * φ r = φ (φ.symm a * r) := by rw [map_mul, RingEquiv.apply_symm_apply]
      rw [this]
      change φ _ * φ _ = φ _
      rw [← map_mul, hr]
    · have : b * φ s = φ (φ.symm b * s) := by rw [map_mul, RingEquiv.apply_symm_apply]
      rw [this]
      change φ _ * φ _ = φ _
      rw [← map_mul, hs]
    · have : a * φ r + b * φ s = φ (φ.symm a * r + φ.symm b * s) := by
        rw [map_add, map_mul, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
      rw [this, hrs, map_one]
  symmetric {R} _ h := by
    -- Nicholson's theorem: the exchange condition is left-right symmetric.
    -- Element-wise, via the KLN exchange-equation method; see the `P47` namespace above.
    intro α β hαβ
    obtain ⟨a, rfl⟩ : ∃ a : R, α = op a := ⟨unop α, (op_unop α).symm⟩
    obtain ⟨b, rfl⟩ : ∃ b : R, β = op b := ⟨unop β, (op_unop β).symm⟩
    have hab : a + b = 1 := by
      rw [← op_add, ← op_one] at hαβ
      exact op_injective hαβ
    obtain ⟨r, s, hr, hs, hsum⟩ := P47.left_exchange_of_right hab (h a b hab)
    refine ⟨op r, op s, ?_, ?_, ?_⟩
    · rw [← op_mul]
      change op (r * a) * op (r * a) = op (r * a)
      rw [← op_mul, hr.eq]
    · rw [← op_mul]
      change op (s * b) * op (s * b) = op (s * b)
      rw [← op_mul, hs.eq]
    · rw [← op_mul, ← op_mul, ← op_add, hsum, op_one]

section

universe v w

/-- The exchange condition transported along a ring equiv `φ`: this is the argument of
`P47.well_defined`, restated so it can be applied heterogeneously (with `φ := ULift.ringEquiv`
or its `.symm`) rather than only within the same-universe `RingProperty.well_defined` field. -/
theorem P47.transfer {R : Type*} {S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ a b : R, a + b = 1 →
      ∃ r s : R, IsIdempotentElem (a * r) ∧ IsIdempotentElem (b * s) ∧ a * r + b * s = 1) :
    ∀ a b : S, a + b = 1 →
      ∃ r s : S, IsIdempotentElem (a * r) ∧ IsIdempotentElem (b * s) ∧ a * r + b * s = 1 := by
  intro a b hab
  have hab' : φ.symm a + φ.symm b = 1 := by
    rw [← map_add, hab, map_one]
  obtain ⟨r, s, hr, hs, hrs⟩ := h _ _ hab'
  refine ⟨φ r, φ s, ?_, ?_, ?_⟩
  · have : a * φ r = φ (φ.symm a * r) := by rw [map_mul, RingEquiv.apply_symm_apply]
    rw [this]
    change φ _ * φ _ = φ _
    rw [← map_mul, hr]
  · have : b * φ s = φ (φ.symm b * s) := by rw [map_mul, RingEquiv.apply_symm_apply]
    rw [this]
    change φ _ * φ _ = φ _
    rw [← map_mul, hs]
  · have : a * φ r + b * φ s = φ (φ.symm a * r + φ.symm b * s) := by
      rw [map_add, map_mul, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    rw [this, hrs, map_one]

/-- `P47` (exchange) is invariant under `ULift`. -/
theorem P47.ulift_iff : RingPropertyULifts.{v, w} P47 P47 := fun {R : Type v} [Ring R] =>
  ⟨P47.transfer ULift.ringEquiv, P47.transfer ULift.ringEquiv.symm⟩

end

end DartLean
