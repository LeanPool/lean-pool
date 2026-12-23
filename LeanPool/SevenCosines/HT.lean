/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.HH
public import LeanPool.SevenCosines.Mixed

/-! # The case of one H-type and one T-type axis -/

@[expose] public section

namespace Sept.Binary
noncomputable section
open Finset Polynomial
variable {E ι : Type} [Field E] [CharP E 2]

/-- The pair of polynomial equations for a mixed H-type and T-type configuration. -/
def Mixed (v t b C U a c : E) : Prop :=
  (t * v ^ 4 + v ^ 3 + b * v ^ 2 + v + C = 0) ∧ (U * v ^ 4 + a * v ^ 2 + (b + 1) * v + c = 0)

/-- The leading quartic coefficient of the second polynomial in the mixed-axis equations. -/
def U (k l p q : E) :=
  p + q + (k ^ 2 + k) * (k + l) + (k ^ 2 + k + l) * t k l
/-- The quadratic coefficient of the second mixed-axis polynomial. -/
def a (k l : E) := 1 + (k ^ 2 + k) + l ^ 2
/-- The constant coefficient of the second mixed-axis polynomial. -/
def c (r s k l p : E) :=
  let K := k ^ 2 + k
  p + (r + K) * (k + 1 + s) + k ^ 2 * r + l ^ 2 * s ^ 2 + (K + l) * (K + r + s + s ^ 2)

theorem ht_norm {u k l p q r s g : E} (h : Normalized u k l p q r s g s r 0)
    (hg : g ^ 2 = u ^ 2 * (g + r)) :
    Mixed (1 + u) (t k l) (r + s + l) (k ^ 2 + k + r + s ^ 2 +
      s) (U k l p q) (a k l) (c r s k l p) := by
  obtain ⟨h0, h1⟩ := h
  have he : g = k * u ^ 2 + l * (1 + u) ^ 2 + u + s := by grind only
  unfold D at h1
  rw [hg] at h1
  rw [he] at h1 hg
  unfold Mixed U c a t
  constructor
  · linear_combination (norm := (clear * -; grind only)) hg
  · linear_combination (norm := (clear * -; grind only)) h1 + (k ^ 2 + k + l) * hg

theorem ht_card (I : Finset ι) {x : ι → E} (hx : Function.Injective x) (t b C₀ U a c : E)
    (h : ∀ i ∈ I, Mixed (x i) t b C₀ U a c) :
    I.card ≤ 4 ∧ (3 < I.card → U = 0 ∧ a = 0 ∧ b = 1 ∧ c = 0) := by
  constructor
  · by_contra! h5
    have H := vanishes I hx (C t * X ^ 4 + X ^ 3 + C b * X ^ 2 + X + C C₀) (by compute_degree) h5
      (by intro i hi; simpa using (h i hi).1)
    apply one_ne_zero (α := E)
    simpa [coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_X, coeff_C] using
      congrArg (fun p : E[X] ↦ p.coeff 3) H
  · intro h4
    have he (i) (hi : i ∈ I) :
        U * x i ^ 3 + (U * b + t * a) * x i ^ 2 + (U + t * (b + 1)) * x i + (U * C₀ + t * c) =
          0 := by
      obtain ⟨h1, h2⟩ := h i hi
      linear_combination (norm := (clear * -; grind only)) U * h1 + t * h2
    have H := vanishes I hx (C U * X ^ 3 + C (U * b + t * a) * X ^ 2 + C (U + t * (b + 1)) *
      X + C (U * C₀ + t * c))
      (by compute_degree) h4 (by simpa using he)
    have hU : U = 0 := by
      have hh := congrArg (fun p : E[X] ↦ p.coeff 3) H
      simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_zero] at hh
      simpa using hh
    obtain ⟨ha, hb, hc⟩ := quad I hx a (b + 1) c (by omega)
      (by intro i hi; simpa [hU] using (h i hi).2)
    exact ⟨hU, ha, by grind only, hc⟩

theorem three (I : Finset ι) {x : ι → E} (hx : Function.Injective x)
    (r s l u : E) (hc : 2 < I.card)
    (h : ∀ i ∈ I, Mixed (x i) (r + l ^ 2 + l) (r + s + l) (s ^ 2 + s)
        u (r + 1 + l ^ 2) ((r + l ^ 2 + l) * s ^ 2 + (r + l) * s)) :
    mixedRelations r s l u := by
  unfold mixedRelations
  apply quad I hx _ _ _ hc
  intro i hi
  obtain ⟨h1, h2⟩ := h i hi
  linear_combination (norm := (clear * -; grind only))
    u * h2 + (u * x i + (u * (r + s + l) + (r + l ^ 2 + l) * (r + 1 + l ^ 2))) * (u *
      h1 + (r + l ^ 2 + l) * h2)

theorem fourTwo (I J : Finset ι) {x : ι → E} (hx : Function.Injective x)
    (r s l u : E) (hr : r ≠ 0) (hc : 3 < I.card)
    (h : ∀ i ∈ I, Mixed (x i) (r + l ^ 2 + l) (r + s + l) (s ^ 2 + s)
        u (r + 1 + l ^ 2) ((r + l ^ 2 + l) * s ^ 2 + (r + l) * s))
    (h' : ∀ i ∈ J, Mixed (x i) (r + (l + 1) ^ 2 + (l + 1)) (r + s + (l + 1)) (s ^ 2 + s)
        u (r + 1 + (l + 1) ^ 2) ((r + (l + 1) ^ 2 + (l + 1)) * s ^ 2 + (r + (l + 1)) * s)) :
    J.card ≤ 1 := by
  obtain ⟨hu, ha, hb, hc'⟩ := (ht_card I hx _ _ _ _ _ _ h).2 hc
  have hr' : r = 1 + l ^ 2 := by grind only
  have hs' : s = l ^ 2 + l := by grind only
  have hw (i) (hi : i ∈ J) : x i ^ 2 + x i + s = 0 := by
    have he := (h' i hi).2
    rw [hu, hr', hs'] at he
    have hc2 := hc'
    rw [hr', hs'] at hc2
    rw [hs']
    linear_combination (norm := (clear * -; grind only)) he + hc2
  have hd (i) (hi : i ∈ J) : r * x i + (l + 1) * (s ^ 2 + s) + s + s ^ 2 + s = 0 := by
    have he := (h' i hi).1
    have H := hw i hi
    have H2 : x i ^ 4 = x i ^ 2 + s ^ 2 := by
      have h3 := congrArg (·^2) H
      linear_combination (norm := (clear * -; grind only)) h3
    rw [H2] at he
    rw [hr', hs'] at he ⊢
    rw [hs'] at H
    linear_combination (norm := (clear * -; grind only)) he + (x i + l) * H
  apply card_le_one.mpr
  intro i hi j hj
  apply hx
  apply mul_left_cancel₀ hr
  linear_combination hd i hi - hd j hj

end
end Sept.Binary
