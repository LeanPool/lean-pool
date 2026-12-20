/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.Basic

/-!
# Scalar comparison for the two shifted core bounds

The shift is `s ∈ {1, 2}`. The core has sides of sizes `t + α` and `t + β`,
where `α + β = r + s`, the exterior has size `c`, and `t = r - s + c`.
Thus the total size is `N = 3 * r - s + 3 * c` and the degree reference is `r + c`.

The error count is `e`, and `k` is the smaller internal edge count. Write
`Δ = (r + c) * N - M` for the deficit in the total arc count, and `D` for the
sum of the integral degree penalties. The corrected shadow term is scaled
by three, so `H3` denotes `shiftedH3 + 3 * s * (s - 1)`.

This module treats the scalar inputs as inequalities over the integers.
-/

@[expose] public section

namespace FonDerFlaassV2

-- Four times the upper bound obtained by maximizing αβ at fixed α+β.
private def cap4 (r s : ℤ) : ℤ := (r - s) * (r + s) ^ 2 + 4 * s * (s - 1)

-- Twelve times the gap between the dispersion baseline and the shadow bound.
private def gap12 (r s : ℤ) : ℤ := 4 * r * (r - 1) * (2 * r - 1) - 3 * cap4 r s

private def arcLower (r s c : ℤ) : ℤ :=
  3 * r ^ 2 + 2 * r * s - s ^ 2 + 4 * c * s - 2 * c ^ 2 + 2 * c

/-- Eliminate `e` and `k` from a weighted lower bound using the same two
inequalities for both ranges of the exterior size. -/
private theorem weighted_lower (a b x y e k w : ℤ)
    (he : 2 * k ≤ e) (hgap : w ≤ 12 * a * k + 12 * b * e)
    (hxy : 0 ≤ x + y) (hcoeff : 0 ≤ x * a - 2 * y * b) :
    (x + y) * w ≤ 6 * (a + 2 * b) * (x * e + 2 * y * k) := by
  have h1 := mul_nonneg hxy (sub_nonneg.mpr hgap)
  have h2 := mul_nonneg hcoeff (sub_nonneg.mpr he)
  nlinarith only [h1, h2]

private theorem exterior_coeff (r s : ℤ) (hr : 41 ≤ r) (hs : s = 1 ∨ s = 2) :
    0 ≤ (r - s) * (3 * r - s - 2) - 2 * r * (r + s - 2) := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ r = u + 41 := ⟨r - 41, by omega, by omega⟩
  rcases hs with rfl | rfl <;> ring_nf <;> positivity

private theorem exterior_base (r s : ℤ) (hr : 41 ≤ r) (hs : s = 1 ∨ s = 2) :
    0 ≤ 4 * (2 * r - s) * gap12 r s - 6 * (5 * r + s - 6) * cap4 r s := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ r = u + 41 := ⟨r - 41, by omega, by omega⟩
  unfold gap12 cap4
  rcases hs with rfl | rfl <;> ring_nf <;> positivity

private theorem exterior_lt (r s c e k : ℤ) (hr : 41 ≤ r) (hs : s = 1 ∨ s = 2)
    (hk : 0 ≤ k) (he : 2 * k ≤ e)
    (hgap : gap12 r s ≤ 12 * (3 * r - s - 2) * k + 12 * (r + s - 2) * e)
    (hbudget : 4 * (r - s) * e + 8 * c * k < cap4 r s) : c < r := by
  by_contra! hcr
  have hp := weighted_lower (3 * r - s - 2) (r + s - 2) (r - s) r e k (gap12 r s) he hgap
    (by omega) (exterior_coeff r s hr hs)
  have hb := exterior_base r s hr hs
  have h1 := mul_nonneg (sub_nonneg.mpr hcr) hk
  have h2 : 4 * ((r - s) * e + 2 * r * k) < cap4 r s := by nlinarith only [hbudget, h1]
  have h3 := mul_pos (show 0 < 5 * r + s - 6 by omega) (sub_pos.mpr h2)
  nlinarith only [hp, hb, h3]

-- The tangent has parameter (6r - 5c)/30. Its denominator is cleared here.
private def tangentBase (r s c : ℤ) : ℤ :=
  15 * (6 * r - 5 * c - 15) * arcLower r s c - (3 * r - s + 3 * c) * (6 * r - 5 * c) ^ 2 - 225
    * cap4 r s

private def tangentSlope (r s c : ℤ) : ℤ := 9 * r + 5 * c - 15 * s + 15

private theorem tangent_coeff (r s c : ℤ) (hr : 41 ≤ r) (hs : s = 1 ∨ s = 2)
    (hcr : c < r) :
    0 ≤ tangentSlope r s c * (3 * r - s - 2) - 2 * (15 * c) * (r + s - 2) := by
  obtain ⟨v, hv, hcv⟩ : ∃ v : ℤ, 0 ≤ v ∧ c = r - v := ⟨r - c, by omega, by omega⟩
  rw [hcv]
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ r = u + 41 := ⟨r - 41, by omega, by omega⟩
  unfold tangentSlope
  rcases hs with rfl | rfl <;> ring_nf <;> positivity

private theorem tangent_base_one (r c : ℤ) (hr : 41 ≤ r) (hc : 0 ≤ c) :
    0 ≤ (5 * r + 1 - 6) * tangentBase r 1 c +
      10 * (tangentSlope r 1 c + 15 * c) * gap12 r 1 := by
  have hconst : 0 ≤ 27 * r ^ 3 - 864 * r ^ 2 - 369 * r + 450 := by
    obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ r = u + 41 := ⟨r - 41, by omega, by omega⟩
    ring_nf
    positivity
  have hcoef : 0 ≤ 113 * r ^ 2 - 280 * r - 5580 + 100 * c := by
    obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ r = u + 41 := ⟨r - 41, by omega, by omega⟩
    ring_nf
    positivity
  have hh := mul_nonneg (show 0 ≤ 5 * (r - 1) by omega)
    (add_nonneg (mul_nonneg (show (0 : ℤ) ≤ 4 by norm_num) hconst)
      (mul_nonneg hc (add_nonneg
        (mul_nonneg (show (0 : ℤ) ≤ 75 by norm_num) (sq_nonneg (2 * c - r))) hcoef)))
  unfold tangentBase tangentSlope arcLower gap12 cap4
  nlinarith only [hh]

private theorem tangent_base_two (r c : ℤ) (hr : 41 ≤ r) (hc : 0 ≤ c) (hcr : c < r) :
    0 ≤ (5 * r + 2 - 6) * tangentBase r 2 c +
      10 * (tangentSlope r 2 c + 15 * c) * gap12 r 2 := by
  have hconst : 0 ≤ 135 * r ^ 4 - 5583 * r ^ 3 + 5112 * r ^ 2 + 3540 * r - 3600 := by
    obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ r = u + 41 := ⟨r - 41, by omega, by omega⟩
    ring_nf
    positivity
  have hcoef : 0 ≤ 565 * r ^ 3 - 2052 * r ^ 2 - 33880 * r + 31200 - (5000 * r - 4000) * c := by
    have h1 := mul_nonneg (show 0 ≤ 5000 * r - 4000 by omega) (show 0 ≤ r - c by omega)
    have h2 : 0 ≤ 565 * r ^ 3 - 7052 * r ^ 2 - 29880 * r + 31200 := by
      obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ r = u + 41 := ⟨r - 41, by omega, by omega⟩
      ring_nf
      positivity
    nlinarith only [h1, h2]
  have hh := add_nonneg (mul_nonneg (show (0 : ℤ) ≤ 4 by norm_num) hconst)
    (mul_nonneg hc (add_nonneg
      (mul_nonneg (show 0 ≤ 375 * r - 300 by omega) (sq_nonneg (2 * c - r))) hcoef))
  unfold tangentBase tangentSlope arcLower gap12 cap4
  nlinarith only [hh]

private theorem tangent_nonneg (r s c e k : ℤ)
    (hr : 41 ≤ r) (hs : s = 1 ∨ s = 2) (hc : 0 ≤ c) (hcr : c < r)
    (he : 2 * k ≤ e) (hgap : gap12 r s ≤ 12 * (3 * r - s - 2) * k + 12 * (r + s - 2) * e) :
    0 ≤ tangentBase r s c + 60 * (tangentSlope r s c * e + 30 * c * k) := by
  have hbase : 0 ≤ (5 * r + s - 6) * tangentBase r s c +
      10 * (tangentSlope r s c + 15 * c) * gap12 r s := by
    rcases hs with rfl | rfl
    · exact tangent_base_one r c hr hc
    · exact tangent_base_two r c hr hc hcr
  have hp := weighted_lower (3 * r - s - 2) (r + s - 2) (tangentSlope r s c) (15 * c) e k
    (gap12 r s) he hgap (by unfold tangentSlope; omega) (tangent_coeff r s c hr hs hcr)
  by_contra! hneg
  have h := mul_neg_of_pos_of_neg (show 0 < 5 * r + s - 6 by omega) hneg
  nlinarith only [hbase, hp, h]

private theorem tangent_dispersion (N L w Δ D : ℤ)
    (hN : 0 < N) (hw : 15 ≤ w) (hL : L ≤ 4 * Δ) (hJ : Δ ^ 2 ≤ N * (D + Δ)) :
    15 * (w - 15) * L - N * w ^ 2 ≤ 900 * D := by
  have h1 : 0 ≤ N * (900 * D - 60 * (w - 15) * Δ + N * w ^ 2) := by
    nlinarith only [sq_nonneg (30 * Δ - N * w), hJ]
  have h2 : 0 ≤ 900 * D - 60 * (w - 15) * Δ + N * w ^ 2 := by
    by_contra! hneg
    exact (not_lt_of_ge h1) (mul_neg_of_pos_of_neg hN hneg)
  have h3 := mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hL)
  nlinarith only [h2, h3]

/-- The two shifted scalar bounds close for every core threshold at least 41. -/
theorem shifted_large_scalar (r s c α β e k H3 D Δ : ℤ)
    (hr : 41 ≤ r) (hs : s = 1 ∨ s = 2) (hc : 0 ≤ c) (hab : α + β = r + s)
    (hk : 0 ≤ k) (he : 2 * k ≤ e) (hD : 0 ≤ D)
    (hH : H3 + 6 * c * k ≤ 3 * ((r - s) * (α * β - e) + s * (s - 1)))
    (hQ : r * (r - 1) * (2 * r - 1) - 6 * (r - 1) * e - 3 * (3 * r - s - 2 + 2 * c) * k ≤ 3 * D)
    (hΔ : 3 * r ^ 2 + 2 * r * s - s ^ 2 + 4 * c * s - 2 * c ^ 2 + 2 * c - 4 * e ≤ 4 * Δ)
    (hJ : Δ ^ 2 ≤ (3 * r - s + 3 * c) * (D + Δ)) : H3 ≤ 3 * D := by
  by_contra! hbad
  have hab' : 4 * (α * β) ≤ (r + s) ^ 2 := by
    rw [← hab]
    nlinarith only [sq_nonneg (α - β)]
  have hub : 4 * H3 + 24 * c * k ≤ 3 * cap4 r s - 12 * (r - s) * e := by
    have h := mul_nonneg (show 0 ≤ r - s by omega) (sub_nonneg.mpr hab')
    unfold cap4
    nlinarith only [hH, h]
  have hgap : gap12 r s ≤ 12 * (3 * r - s - 2) * k + 12 * (r + s - 2) * e := by
    unfold gap12
    nlinarith only [hub, hbad, hQ]
  have hbudget : 4 * (r - s) * e + 8 * c * k < cap4 r s := by
    nlinarith only [hub, hbad, hD]
  have hcr := exterior_lt r s c e k hr hs hk he hgap hbudget
  have hp := tangent_nonneg r s c e k hr hs hc hcr he hgap
  have hl := tangent_dispersion (3 * r - s + 3 * c) (arcLower r s c - 4 * e) (6 * r - 5 * c) Δ D
    (by omega) (by omega) hΔ hJ
  unfold tangentBase tangentSlope at hp
  nlinarith only [hp, hl, hub, hbad]

end FonDerFlaassV2
