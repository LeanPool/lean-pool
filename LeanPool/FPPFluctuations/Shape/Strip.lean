/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Strip.Defs
public import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Defs.Model
import LeanPool.FPPFluctuations.Shape.Free
import LeanPool.FPPFluctuations.Shape.StripGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The strip passage-time shape estimate on a finite planar window. -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Set Metric
open FPPFluctuations.Strip
open scoped ENNReal

namespace FPPFluctuations.Shape

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem abs_stripDist_sub_dist_le_shape_power (X : Setting.{u} 1)
    {m M C₁ r n : ℝ} (hm : 0 < m) (hM : 0 < M) (hC₁ : 0 < C₁)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (ω : X.Ω)
    (hr : 1 ≤ r) (ha₀ : 4 ≤ r ^ ((19 : ℝ) / 20))
    (ha₁ : 4 / m ≤ r ^ ((19 : ℝ) / 20)) (hb : 2 * C₁ ≤ r ^ ((1 : ℝ) / 20))
    (hn : r / C₁ ≤ n) (z : Pt 1)
    (hgood : ∀ u ∈ closedBall z ((C₁ + 1) * r), ∀ v ∈ closedBall z ((C₁ + 1) * r),
      |X.passTime ω u v - dist u v| ≤ r ^ ((9 : ℝ) / 10))
    {x y : Pt 1} (hx : x ∈ closedBall z (C₁ * r) ∩ strip n)
    (hy : y ∈ closedBall z (C₁ * r) ∩ strip n) :
    |stripDist M (X.ρ ω) n x y - dist x y| ≤
      (2 * (M + 1) + (8 * M * (C₁ + 1) / m + 1)) * r ^ ((24 : ℝ) / 25) := by
  let a := r ^ ((19 : ℝ) / 20)
  let b := r ^ ((1 : ℝ) / 20)
  let E := r ^ ((9 : ℝ) / 10)
  let R := (C₁ + 1) * r
  let B := 8 * M * (C₁ + 1) / m
  let N := ⌈B * b⌉₊
  have hr₀ := zero_lt_one.trans_le hr
  have hab : a * b = r := by
    dsimp [a, b]
    rw [← Real.rpow_add hr₀, show (19 : ℝ) / 20 + 1 / 20 = 1 by norm_num, Real.rpow_one]
  have hb₁ : 1 ≤ b := Real.one_le_rpow hr (by norm_num)
  have hB : 0 < B := by dsimp [B]; positivity
  have hBb : 0 < B * b := mul_pos hB (zero_lt_one.trans_le hb₁)
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => by
    have hc := Nat.le_ceil (B * b)
    change B * b ≤ (N : ℝ) at hc
    rw [h, Nat.cast_zero] at hc
    exact hBb.not_ge hc
  have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNupper : (N : ℝ) ≤ (B + 1) * b := by
    have hc := (Nat.ceil_lt_add_one hBb.le).le
    change (N : ℝ) ≤ B * b + 1 at hc
    linarith only [hc, hb₁]
  have ha : 0 ≤ a := Real.rpow_nonneg hr₀.le _
  have han : 2 * a ≤ n := by
    apply le_trans _ hn
    rw [le_div_iff₀ hC₁, ← hab]
    nlinarith only [mul_le_mul_of_nonneg_left hb ha]
  have hstep : M * (2 * R / N) + 1 ≤ m * (a / 2) := by
    have hc := mul_le_mul_of_nonneg_right (Nat.le_ceil (B * b)) ha
    change B * b * a ≤ (N : ℝ) * a at hc
    rw [mul_assoc, mul_comm b a, hab] at hc
    have hidentity : m * (B * r) = 4 * (M * (2 * R)) := by
      dsimp [B, R]
      field_simp
      ring
    have hbound := mul_le_mul_of_nonneg_left hc hm.le
    rw [hidentity] at hbound
    have hcost : M * (2 * R / N) ≤ m * a / 4 := by
      rw [← mul_div_assoc, div_le_iff₀ hN₀]
      linarith only [hbound]
    have hunit := (div_le_iff₀ hm).mp ha₁
    linarith only [hcost, hunit]
  have hR : C₁ * r ≤ R - a := by
    have h := le_mul_of_one_le_right ha hb₁
    rw [hab] at h
    change C₁ * r ≤ (C₁ + 1) * r - a
    linarith only [h]
  have hstrip := abs_stripDist_sub_dist_le_of_free_window X hm hX ω ha₀ han
    (Real.rpow_nonneg hr₀.le _) z hN hstep hgood
    ⟨closedBall_subset_closedBall hR hx.1, hx.2⟩
    ⟨closedBall_subset_closedBall hR hy.1, hy.2⟩
  have hbe : b * E = a := by
    dsimp [b, E, a]
    rw [← Real.rpow_add hr₀]
    norm_num
  have hE : 0 ≤ E := Real.rpow_nonneg hr₀.le _
  have hpow : a ≤ r ^ ((24 : ℝ) / 25) :=
    Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  calc
    _ ≤ 2 * (M + 1) * a + N * E := hstrip
    _ ≤ 2 * (M + 1) * a + ((B + 1) * b) * E :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hNupper hE)
    _ = (2 * (M + 1) + (B + 1)) * a := by rw [mul_assoc (B + 1), hbe]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- **Lemma `shape`, strip part** (l.187): error `C r^{0.96}` for `n ≥ r/C₁`. -/
theorem measure_shape_strip (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) : ∀ C₁ : ℝ, 0 < C₁ →
    ∃ C c₀ σ r₀ : ℝ, 0 < c₀ ∧ 0 < σ ∧ ∀ r : ℝ, r₀ ≤ r → ∀ n : ℝ, r / C₁ ≤ n → ∀ z : Pt 1,
      X.P {ω | ∃ x ∈ Metric.closedBall z (C₁ * r) ∩ strip n,
          ∃ y ∈ Metric.closedBall z (C₁ * r) ∩ strip n,
          C * r ^ ((24 : ℝ) / 25) < |stripDist M (X.ρ ω) n x y - dist x y|} ≤
        ENNReal.ofReal (C * Real.exp (-(c₀ * r ^ σ))) := by
  intro C₁ hC₁
  obtain ⟨D, c₀, σ, rFree, hc₀, hσ, hfree⟩ :=
    measure_shape_free m M X hnorm hm hX (C₁ + 1) (by positivity)
  obtain ⟨ω₀⟩ : Nonempty X.Ω := nonempty_of_isProbabilityMeasure X.P
  have hM : 0 < M := hm.trans_le ((hX ω₀ 0).1.trans (hX ω₀ 0).2)
  let K := 2 * (M + 1) + (8 * M * (C₁ + 1) / m + 1)
  let C := max D K
  have hmargin : ∀ᶠ r : ℝ in atTop, max 4 (4 / m) ≤ r ^ ((19 : ℝ) / 20) :=
    (tendsto_atTop.1 (tendsto_rpow_atTop (by norm_num : 0 < (19 : ℝ) / 20))) _
  have hwidth : ∀ᶠ r : ℝ in atTop, 2 * C₁ ≤ r ^ ((1 : ℝ) / 20) :=
    (tendsto_atTop.1 (tendsto_rpow_atTop (by norm_num : 0 < (1 : ℝ) / 20))) _
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop (max rFree 1)).and (hmargin.and hwidth))
  refine ⟨C, c₀, σ, r₀, hc₀, hσ, fun r hr n hn z => ?_⟩
  obtain ⟨hr₁, hma, hwi⟩ := hr₀ r hr
  refine le_trans (measure_mono (μ := X.P) ?_) (le_trans (hfree r ((le_max_left _ _).trans hr₁) z)
    ?_)
  · rintro ω ⟨x, hx, y, hy, hbad⟩
    by_contra hω
    have hgood (u : Pt 1) (hu : u ∈ closedBall z ((C₁ + 1) * r))
        (v : Pt 1) (hv : v ∈ closedBall z ((C₁ + 1) * r)) :
        |X.passTime ω u v - dist u v| ≤ r ^ ((9 : ℝ) / 10) :=
      le_of_not_gt fun h => hω ⟨u, hu, v, hv, h⟩
    have hstrip := abs_stripDist_sub_dist_le_shape_power X hm hM hC₁ hX ω
      ((le_max_right _ _).trans hr₁) ((le_max_left _ _).trans hma) ((le_max_right _ _).trans hma)
      hwi hn z hgood hx hy
    have hr₀ : 0 ≤ r := zero_le_one.trans ((le_max_right _ _).trans hr₁)
    exact hbad.not_ge (hstrip.trans (mul_le_mul_of_nonneg_right (le_max_right D K)
      (Real.rpow_nonneg hr₀ _)))
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left D K) (Real.exp_pos
    _).le)

end FPPFluctuations.Shape
