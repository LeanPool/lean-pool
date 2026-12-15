/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P40.Def
public import LeanPool.Dart.Proofs.RingProperties.P47.Def
public import LeanPool.Dart.RingProperties.P52.Def

import Mathlib.Tactic.NoncommRing

/-! # Database of Ring Theory logic entry 000215 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

namespace T215Aux

/-- In an abelian ring (all idempotents central) a right-invertible element is a unit.

If `u * v = 1` then `v * u` is idempotent, hence central, and `u * (1 - v * u) = 0`; centrality
turns this into `(1 - v * u) * u = 0`, and multiplying by `v` on the right gives `1 - v * u = 0`. -/
theorem isUnit_of_mul_eq_one_of_abelian
    (hab : ∀ e : R, IsIdempotentElem e → ∀ x : R, e * x = x * e)
    (u v : R) (huv : u * v = 1) : IsUnit u := by
  have hidem : IsIdempotentElem (v * u) := by
    change v * u * (v * u) = v * u
    calc v * u * (v * u) = v * (u * v) * u := by noncomm_ring
      _ = v * u := by rw [huv]; noncomm_ring
  have hc := hab _ hidem
  have h5 : u * (1 - v * u) = 0 := by
    calc u * (1 - v * u) = u - u * v * u := by noncomm_ring
      _ = 0 := by rw [huv]; noncomm_ring
  have h6 : (1 - v * u) * u = 0 := by
    calc (1 - v * u) * u = u - v * u * u := by noncomm_ring
      _ = u - u * (v * u) := by rw [hc u]
      _ = u * (1 - v * u) := by noncomm_ring
      _ = 0 := h5
  have h7 : (1 : R) - v * u = 0 := by
    calc (1 : R) - v * u = (1 - v * u) * (u * v) := by rw [huv]; noncomm_ring
      _ = (1 - v * u) * u * v := by noncomm_ring
      _ = 0 := by rw [h6, zero_mul]
  exact ⟨⟨u, v, huv, (sub_eq_zero.mp h7).symm⟩, rfl⟩

/-- The core computation behind `T215`. Given exchange data for `a` — idempotents `e = a * r`
and `f = (1 - a) * s` with `e + f = 1` — the element `a - f` has the explicit right inverse
`r * e - s * f`, and in an abelian ring that makes it a unit. -/
theorem isUnit_sub (hab : ∀ e : R, IsIdempotentElem e → ∀ x : R, e * x = x * e)
    (a r s e f : R) (hedef : a * r = e) (hfdef : (1 - a) * s = f)
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (hef : e + f = 1) :
    IsUnit (a - f) := by
  have hee : e * e = e := he
  have hff : f * f = f := hf
  have hfc := hab f hf
  have hef0 : e * f = 0 := by
    have hfe : f = 1 - e := by rw [← hef]; noncomm_ring
    rw [hfe, mul_sub, mul_one, hee, sub_self]
  have h1 : a * (r * e) = e := by rw [← mul_assoc, hedef, hee]
  have h2 : f * (r * e) = 0 := by rw [hfc, mul_assoc, hef0, mul_zero]
  have h3 : f * (s * f) = s * f := by rw [hfc, mul_assoc, hff]
  have h4 : s * f - a * (s * f) = f := by
    calc s * f - a * (s * f) = (1 - a) * s * f := by noncomm_ring
      _ = f * f := by rw [hfdef]
      _ = f := hff
  have key : (a - f) * (r * e - s * f) = 1 := by
    calc (a - f) * (r * e - s * f)
        = a * (r * e) - f * (r * e) - a * (s * f) + f * (s * f) := by noncomm_ring
      _ = e - 0 - a * (s * f) + s * f := by rw [h1, h2, h3]
      _ = e + (s * f - a * (s * f)) := by noncomm_ring
      _ = e + f := by rw [h4]
      _ = 1 := hef
  exact isUnit_of_mul_eq_one_of_abelian hab _ _ key

end T215Aux

/-- DART `LOG_000215`: *abelian* (`P40`, every idempotent is central) together with *exchange*
(`P47`) implies *clean* (`P52`, every element is an idempotent plus a unit).

This is Nicholson's Proposition 1.8 (*Lifting idempotents and exchange rings*, Trans. AMS 229
(1977), 269–278): every clean ring is an exchange ring, and the converse holds when idempotents
are central.

Both `P40`, `P47` and `P52` are `SymmetricRingProperty`s, so no `.left`/`.right` handedness is
involved. -/
@[dart_ring_theorem]
theorem T215 : P40 R ∧ P47 R → P52 R := by
  dsimp [P40, P47, P52]
  rintro ⟨hab, hex⟩ a
  obtain ⟨r, s, he, hf, hef⟩ := hex a (1 - a) (by noncomm_ring)
  exact ⟨(1 - a) * s, a - (1 - a) * s, hf,
    T215Aux.isUnit_sub hab a r s (a * r) ((1 - a) * s) rfl rfl he hf hef, by noncomm_ring⟩

end DartLean
