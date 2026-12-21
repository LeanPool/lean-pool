/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.FCurrent

/-! Entropy-only finite-grid implication, including the clipping direction,
one-sided square root and the log peak correction. -/

@[expose] public section
noncomputable section
namespace A62U12
/-- Logarithmic correction `r (3/2 + log (l/r))` at grid scales `r,l`. -/
def correction (r l : ℝ) := r*(3/2 + Real.log (l/r))
theorem correction_bound {r R l L : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hRl : R ≤ L) (hl : 0 < l) (hlL : l ≤ L) :
    correction r l ≤ correction R L := by
  have hR : 0 < R := hr.trans_le hrR
  have hL : 0 < L := hR.trans_le hRl
  have hm := Real.log_le_log (div_pos hl hr) (div_le_div_of_nonneg_right hlL hr.le)
  have hlog := Real.log_nonneg ((one_le_div hR).mpr hRl)
  have hg := Real.log_le_sub_one_of_pos (div_pos hR hr)
  have hde : Real.log (L/r) = Real.log (L/R) + Real.log (R/r) := by
    rw [← Real.log_mul (div_ne_zero hL.ne' hR.ne') (div_ne_zero hR.ne' hr.ne')]
    congr 1; field_simp
  have hrg : r*Real.log (R/r) ≤ R-r := by
    have h := mul_le_mul_of_nonneg_left hg hr.le
    convert h using 1; field_simp
  unfold correction; rw [hde] at hm
  nlinarith [mul_le_mul_of_nonneg_left hm hr.le, mul_le_mul_of_nonneg_right hrR hlog]

/-- Positive part of the increase from `√x` to `√y`. -/
def gap (y x : ℝ) := max (Real.sqrt y - Real.sqrt x) 0
theorem gap_mono {y Y X x : ℝ} (hy : Y ≤ y) (hx : x ≤ X) :
    gap Y X ≤ gap y x :=
  max_le_max (sub_le_sub (Real.sqrt_le_sqrt hy) (Real.sqrt_le_sqrt hx)) (le_refl _)

/-- S6 (G), after the excursion/Fisher and marked-bin estimates. 'early' and
'late' are full untruncated proxy success probabilities, not observed raw
crossing frequencies. Only entropy is concluded. -/
theorem grid_entropy_certificate {x y τ q early late ρ Λ u h a I σp σ : ℝ}
    (hρ : 0 < ρ) (hu : 0 < u) (hh : 0 < h) (hhu : h ≤ u)
    (hr : ρ ≤ 1 / u) (hΛ : 0 < Λ) (hl : Λ ≤ 1 / h)
    (he : early ≤ x + τ + q) (he1 : early ≤ 1) (hla : y - τ ≤ late) (hl0 : 0 ≤ late)
    (ha : 0 ≤ a) (hedge : a * (gap late early) ^ 2 ≤ I)
    (hbudget : I ≤ σp / 2 + correction ρ Λ) (hcontract : σp ≤ σ) (hσ : 0 ≤ σ) :
    max 0 (2*a*(gap (max (y-τ) 0) (min 1 (x+τ+q)))^2 -
      (2/u)*(3/2 + Real.log (u/h))) ≤ σ := by
  have hm := gap_mono (max_le hla hl0) (le_min he1 he)
  have hg0 : 0 ≤ gap (max (y-τ) 0) (min 1 (x+τ+q)) := le_max_right _ _
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg0 hm 2) ha
  have hc := correction_bound hρ hr (one_div_le_one_div_of_le hh hhu) hΛ hl
  unfold correction at hc
  rw [show 1/h/(1/u) = u/h by field_simp] at hc
  unfold correction at hbudget; apply max_le hσ
  ring_nf at hc hsq hedge hbudget ⊢; linarith
end A62U12
