/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.LowerRatio.OuterFace.LargeShape.TestOne.LowerSlope
public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.LowerRatio.OuterFace.LargeShape.TestOne.UpperSlope

/-!
# Smaller-short window, lower ratio, outer face, large shapes: the test `F₁`

On `3/2 ≤ x ≤ 2`, `6/5 ≤ α ≤ x`, `24/43 ≤ C ≤ 10/13`, `u_f ≤ u ≤ u_v`:

* norm concavity reduces `u` to the affine norms `u₋ = (8x + 1303)/1750 ≤ u_f`,
  `u₊ = (6x + 443)/600 ≥ u_v`;
* beta concavity (`lro_F1_bmin`, with `w₀ > (19 + 2x)/28` at `u ≤ u₊`) reduces `C` to
  `24/43`, `10/13`;
* at each of these four pairs, the reciprocal-shape curvature is at most
  `2b₂ + 6b₃/x + 7/216 < 0` (`b₄, b₃ ≤ 0`, residue `Q < 0`, `(e/Z)² ≤ 4/9`),
  so `α ∈ {6/5, x}`;
* the eight terminal curves `α = 6/5`, `α = x` are positive.

The residue sign follows from the uniform comparison in `OuterFace/Residue`.
The curvature and terminal signs are proved at the affine norms `u₊`, `u₋`.

## Main API

* `lro_A_F1`: `F₁ > 0` on branch A.
-/

@[expose] public section

namespace SmoothedOctagon

open Set Real

/-- **Reciprocal-shape concavity of `F₁` on the large shapes**. -/
theorem lro_A_recip {x a C u : ℝ} (hx : 3 / 2 ≤ x) (hx2 : x ≤ 2) (ha : 6 / 5 ≤ a) (hax : a ≤ x)
    (hC0 : 24 / 43 ≤ C) (hC1 : C ≤ 10 / 13) (hu0 : 3 / 4 ≤ u) (hu1 : u ≤ 19 / 25)
    (hM : 2 * lrb2 x C u + 6 * lrb3 x C u / x < -7 / 216) :
    min (lroF1 x x (x + C * (x - 1)) u) (lroF1 x (6 / 5) (x + C * (6 / 5 - 1)) u) ≤
      lroF1 x a (x + C * (a - 1)) u := by
  have hQ := lro_residue_neg (C := C) hx hx2 (by linarith) (by linarith) hu1
  have hx0 : 0 < x := by linarith
  have hb3 := lro_b3_nonpos hx hx2 hC1 (by linarith) hu1
  have hb4 := lrg4_nonpos (u := u) hx0
  have hZ : ∀ a' : ℝ, 6 / 5 ≤ a' → a' ≤ x → 0 < 1 + C + (x - C) * (1 / a') := by
    intro a' h1 h2
    have : 0 < (x - C) * (1 / a') := mul_pos (by linarith) (by positivity)
    linarith
  have hrep : ∀ a' : ℝ, 6 / 5 ≤ a' → a' ≤ x → lroF1 x a' (x + C * (a' - 1)) u =
      lrG (lrb0 x C u) (lrb1 x C u) (lrb2 x C u) (lrb3 x C u) (lrb4 x u) (lrQ1 x C u)
        (1 + C) (x - C) (1 / a') :=
    fun a' h1 h2 => lro_F1_rG hx0 (by linarith) rfl (by linarith) (hZ a' h1 h2)
  rw [hrep a ha hax, hrep x (by linarith) le_rfl, hrep (6 / 5) le_rfl (by linarith)]
  apply lrG_min (one_div_le_one_div_of_le (by linarith) hax)
    (one_div_le_one_div_of_le (by norm_num) ha)
  · intro s hs
    have hs0 : 0 ≤ s := (by positivity : 0 ≤ 1 / x).trans hs.1
    have hs1 : s ≤ 5 / 6 := by
      have := hs.2
      norm_num at this
      exact this
    have he : 0 < x - C := by linarith only [hx, hC1]
    refine ⟨add_pos_of_pos_of_nonneg (by linarith only [hC0]) (mul_nonneg he.le hs0), ?_⟩
    have hm := mul_le_mul_of_nonneg_left hs1 he.le
    linarith only [hm, hx2, hC1]
  · intro s hs
    have hs0 : 1 / 2 ≤ s := (one_div_le_one_div_of_le hx0 hx2).trans hs.1
    have he : 0 < x - C := by linarith only [hx, hC1]
    set Z := 1 + C + (x - C) * s with hZdef
    have hZ0 : 0 < Z := by positivity
    have hZe : 3 / 2 * (x - C) ≤ Z := by
      have hmul := mul_le_mul_of_nonneg_left hs0 he.le
      linarith only [hmul, hZdef, hx2, hC0]
    have t1 : 12 * lrb4 x u * s ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hb4) (sq_nonneg s)
    have t2 : 6 * lrb3 x C u * s ≤ 6 * lrb3 x C u / x := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonpos_left hs.1 (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hb3)
    have t3 : 2 * lrQ1 x C u * (x - C) ^ 2 / Z ^ 3 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hQ.le) (sq_nonneg _))
        (pow_nonneg hZ0.le _)
    have t4 : 7 / 96 * (x - C) ^ 2 / Z ^ 2 ≤ 7 / 216 := by
      rw [div_le_iff₀ (pow_pos hZ0 _)]
      have hscale : x - C ≤ 2 / 3 * Z := by linarith only [hZe]
      nlinarith only [pow_le_pow_left₀ he.le hscale 2]
    linarith only [hM, t1, t2, t3, t4]

/-- **Branch A, `F₁ > 0`.** -/
theorem lro_A_F1 {x a b C u : ℝ} (hx : 3 / 2 ≤ x) (hx2 : x ≤ 2) (ha : 6 / 5 ≤ a) (hax : a ≤ x)
    (hC0 : 24 / 43 ≤ C) (hC1 : C ≤ 10 / 13) (hb : b = x + C * (a - 1)) (hu : ssUf x ≤ u)
    (huv : u ≤ ssVbar x) : 0 < lroF1 x a b u := by
  have hx0 : 0 < x := by linarith
  have ha0 : 0 < a := by linarith
  have hum := lro_um_le hx hx2
  have hup := lro_up_ge hx hx2
  -- the shape signs at a fixed affine norm and slope
  have hshape : ∀ C' u', (C' = 24 / 43 ∨ C' = 10 / 13) →
      (u' = (8 * x + 1303) / 1750 ∨ u' = (6 * x + 443) / 600) →
      0 < lroF1 x a (x + C' * (a - 1)) u' := by
    intro C' u' hC' hu'
    have hu0 : 3 / 4 ≤ u' := by rcases hu' with rfl | rfl <;> linarith
    have hu1 : u' ≤ 19 / 25 := by rcases hu' with rfl | rfl <;> linarith
    have hC0' : 24 / 43 ≤ C' := by rcases hC' with rfl | rfl <;> norm_num
    have hC1' : C' ≤ 10 / 13 := by rcases hC' with rfl | rfl <;> norm_num
    have key : 2 * lrb2 x C' u' + 6 * lrb3 x C' u' / x < -7 / 216 ∧
        0 < lroF1 x x (x + C' * (x - 1)) u' ∧ 0 < lroF1 x (6 / 5) (x + C' * (6 / 5 - 1)) u' := by
      rcases hC' with rfl | rfl <;> rcases hu' with rfl | rfl
      · exact ⟨lro_A_M1_lm hx hx2, lro_A_Tx_lm hx hx2, lro_A_T65_lm hx hx2⟩
      · exact ⟨lro_A_M1_lp hx hx2, lro_A_Tx_lp hx hx2, lro_A_T65_lp hx hx2⟩
      · exact ⟨lro_A_M1_hm hx hx2, lro_A_Tx_hm hx hx2, lro_A_T65_hm hx hx2⟩
      · exact ⟨lro_A_M1_hp hx hx2, lro_A_Tx_hp hx hx2, lro_A_T65_hp hx hx2⟩
    obtain ⟨hM, t1, t2⟩ := key
    have := lro_A_recip hx hx2 ha hax hC0' hC1' hu0 hu1 hM
    exact lt_of_lt_of_le (lt_min t1 t2) this
  -- beta concavity at the two affine norms
  have hbeta : ∀ u', (u' = (8 * x + 1303) / 1750 ∨ u' = (6 * x + 443) / 600) →
      0 < lroF1 x a b u' := by
    intro u' hu'
    have hu1 : u' ≤ (6 * x + 443) / 600 := by rcases hu' with rfl | rfl <;> linarith
    have hw0 := lro_A_w0 (u := u') ha hax hx2 hu1
    have hA : 0 ≤ a - 1 := by linarith
    have hm := lro_F1_bmin (x := x) (a := a) (b1 := x + 24 / 43 * (a - 1)) (b := b)
      (b2 := x + 10 / 13 * (a - 1)) (u := u') hx0 ha0 (by nlinarith)
      (by rw [hb]; nlinarith) (by rw [hb]; nlinarith) (by nlinarith) (by nlinarith)
    exact lt_of_lt_of_le (lt_min (hshape _ _ (Or.inl rfl) hu') (hshape _ _ (Or.inr rfl) hu')) hm
  -- norm concavity
  have hm := lro_F1_umin (x := x) (a := a) (b := b) (hum.trans hu) (huv.trans hup) ha0.ne'
  exact lt_of_lt_of_le (lt_min (hbeta _ (Or.inl rfl)) (hbeta _ (Or.inr rfl))) hm

end SmoothedOctagon
