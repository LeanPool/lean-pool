/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P50.Def
public import LeanPool.Dart.Proofs.RingProperties.P47.Def

/-! # Database of Ring Theory logic entry 000131 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

namespace T131Aux

/-- The elementary core of "exchange" (same lemma as `T126Aux.exchange_core`, repeated here to
keep the two theorem files independent).

Given an idempotent `f` lying in `b * R` (witnessed by `b * u = f`) such that `1 - f` is
"invertible against `a` on the right" (`(1 - f) * (a * s) = 1 - f`), the element
`g := a * s * (1 - f)` is an idempotent of `a * R` whose complement `1 - g` lies in
`f * R ⊆ b * R`. That is exactly DART's exchange condition for the pair `(a, b)`. -/
theorem exchange_core {a b f s u : R}
    (hf : IsIdempotentElem f) (hu : b * u = f) (key : (1 - f) * (a * s) = 1 - f) :
    ∃ r w : R, IsIdempotentElem (a * r) ∧ IsIdempotentElem (b * w) ∧ a * r + b * w = 1 := by
  have hff : IsIdempotentElem (1 - f) := IsIdempotentElem.one_sub hf
  have hg : IsIdempotentElem (a * (s * (1 - f))) := by
    change a * (s * (1 - f)) * (a * (s * (1 - f))) = a * (s * (1 - f))
    have hre : a * (s * (1 - f)) * (a * (s * (1 - f)))
        = a * s * ((1 - f) * (a * s)) * (1 - f) := by
      simp only [mul_assoc]
    rw [hre, key, mul_assoc (a * s), hff, mul_assoc]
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

end T131Aux

/-- DART `LOG_000131`: "ring is semiregular `===>` ring is exchange".

`P50` ("semiregular") is `lift/rad` together with von Neumann regularity of `R ⧸ J(R)`. Given
`a + b = 1`:

* regularity of `bBar` gives `y` with `b - b y b ∈ J(R)`, so `x₀ := b y` is an idempotent
  *modulo* `J(R)`;
* lift/rad produces an honest idempotent `e` with `e - x₀ ∈ J(R)`. This `e` need not lie in
  `bR`, so it is conjugated into `bR` by the standard unit trick: `v := x₀ e + (1 - x₀)(1 - e)`
  satisfies `v ≡ 1 mod J(R)` (hence is a unit) and `v e = x₀ e`, so
  `f := v e v⁻¹ = b * (y e v⁻¹)` is an idempotent of `bR` with `f - x₀ ∈ J(R)`;
* consequently `j := (1 - f) b ∈ J(R)` and `(1 - f) a = (1 - f)(1 - j)`, so with
  `s := (1 - j)⁻¹` we get `(1 - f)(a s) = 1 - f`;
* `T131Aux.exchange_core` then yields the idempotent `g = a s (1 - f) ∈ aR` with
  `1 - g ∈ fR ⊆ bR`, i.e. DART's exchange condition. -/
@[dart_ring_theorem]
theorem T131 : P50 R → P47 R := by
  dsimp [P50, P47]
  rintro ⟨hlift, hvnr⟩ a b hab
  rw [P50.liftRad_iff] at hlift
  have ha : a = 1 - b := eq_sub_of_add_eq hab
  -- `b` is von Neumann regular modulo `J(R)`.
  obtain ⟨ybar, hyb⟩ := hvnr (Ideal.Quotient.mk _ b)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective ybar
  have hbyb : b - b * y * b ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq, map_mul, map_mul]
    exact hyb
  -- `b * y` is idempotent mod `J(R)`; lift it.
  obtain ⟨e, he, hem⟩ := hlift (b * y) (by
    rw [show b * y * (b * y) - b * y = -((b - b * y * b) * y) by noncomm_ring]
    exact neg_mem (Ideal.mul_mem_right y _ hbyb))
  -- The conjugating unit `v = (b y) e + (1 - b y)(1 - e)`.
  obtain ⟨v, hv_def⟩ : ∃ v : R, v = b * y * e + (1 - b * y) * (1 - e) := ⟨_, rfl⟩
  have hv1 : v - 1 = (e - b * y) * (1 - 2 * e) := by
    rw [hv_def, show b * y * e + (1 - b * y) * (1 - e) - 1
      = (e - b * y) * (1 - 2 * e) + 2 * (e * e - e) by noncomm_ring, he, sub_self, mul_zero,
      add_zero]
  have hvJ : v - 1 ∈ Ring.jacobson R := by
    rw [hv1]
    exact Ideal.mul_mem_right _ _ hem
  obtain ⟨V, hV⟩ : IsUnit v := by
    have h := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hvJ 1
    rw [one_mul] at h
    rwa [show (1 : R) + (v - 1) = v by noncomm_ring] at h
  have hVV : v * (↑V⁻¹ : R) = 1 := by rw [← hV]; exact V.mul_inv
  have hVV' : (↑V⁻¹ : R) * v = 1 := by rw [← hV]; exact V.inv_mul
  have hve : v * e = b * y * e := by
    rw [hv_def, show (b * y * e + (1 - b * y) * (1 - e)) * e
      = b * y * (e * e) + (1 - b * y) * (e - e * e) by noncomm_ring, he, sub_self, mul_zero,
      add_zero]
  -- `f = v e v⁻¹` is an idempotent lying in `b * R`.
  obtain ⟨f, hf_def⟩ : ∃ f : R, f = v * e * (↑V⁻¹ : R) := ⟨_, rfl⟩
  have hfidem : IsIdempotentElem f := by
    change f * f = f
    rw [hf_def]
    calc v * e * (↑V⁻¹ : R) * (v * e * (↑V⁻¹ : R))
        = v * e * ((↑V⁻¹ : R) * v) * e * (↑V⁻¹ : R) := by simp only [mul_assoc]
      _ = v * e * (↑V⁻¹ : R) := by rw [hVV', mul_one, mul_assoc v e e, he]
  have hfb : b * (y * e * (↑V⁻¹ : R)) = f := by
    rw [hf_def, hve]; simp only [mul_assoc]
  have hfe : f - e ∈ Ring.jacobson R := by
    have hrw : f - e = ((v - 1) * e - e * (v - 1)) * (↑V⁻¹ : R) := by
      rw [hf_def]
      calc v * e * (↑V⁻¹ : R) - e = v * e * (↑V⁻¹ : R) - e * (v * (↑V⁻¹ : R)) := by
            rw [hVV, mul_one]
        _ = ((v - 1) * e - e * (v - 1)) * (↑V⁻¹ : R) := by noncomm_ring
    rw [hrw]
    exact Ideal.mul_mem_right _ _
      (sub_mem (Ideal.mul_mem_right _ _ hvJ) (Ideal.mul_mem_left _ _ hvJ))
  have hfby : f - b * y ∈ Ring.jacobson R := by
    have h := add_mem hfe hem
    rwa [show f - e + (e - b * y) = f - b * y by noncomm_ring] at h
  -- `j = (1 - f) * b` lies in `J(R)`, and `(1 - f) * a = (1 - f) * (1 - j)`.
  have hjJ : (1 - f) * b ∈ Ring.jacobson R := by
    rw [show (1 - f) * b = b - b * y * b - (f - b * y) * b by noncomm_ring]
    exact sub_mem hbyb (Ideal.mul_mem_right _ _ hfby)
  obtain ⟨W, hW⟩ : IsUnit (1 - (1 - f) * b) := by
    have h := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp (neg_mem hjJ) 1
    rw [one_mul] at h
    rwa [← sub_eq_add_neg] at h
  have hffi : (1 - f) * (1 - f) = 1 - f := IsIdempotentElem.one_sub hfidem
  have h1 : (1 - f) * a = (1 - f) * (1 - (1 - f) * b) := by
    rw [show (1 - f) * (1 - (1 - f) * b) = 1 - f - (1 - f) * (1 - f) * b by noncomm_ring, hffi,
      ha]
    noncomm_ring
  have hkey : (1 - f) * (a * (↑W⁻¹ : R)) = 1 - f := by
    rw [← mul_assoc, h1, ← hW, mul_assoc, W.mul_inv, mul_one]
  exact T131Aux.exchange_core hfidem hfb hkey

end DartLean
