/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScPair.Defs
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPFluctuations.Lattice.ScWidth.Defs
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.ScSwap
import LeanPool.FPPFluctuations.Lattice.ScWidth.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic threshold comparisons for the pair estimate

The trial envelope is compared first at the trial amplitude, then at the frame amplitude.
The cost of changing the slope is controlled by the transverse width.
-/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

private theorem scPair_envelope_pos (μ : PtNorm 1) {ρ a s : ℝ} (hρ : 0 < ρ)
    (ha : 0 < a) (hs : 1 ≤ s) (t : ℝ) : 0 < envelopeB μ ρ a s t :=
  (scaleRA_spec μ ha (zero_lt_one.trans_le hs) t).1.trans_le
    (scaleRA_le_envelopeB μ hρ ha hs t)

/-- The factor in the trial parameter is linear below one and quadratic above one. -/
theorem scPair_envelope_amplitude (μ : PtNorm 1) {ρ a s b : ℝ} (hρ : 0 < ρ)
    (ha : 0 < a) (hs : 1 ≤ s) (hb : 0 < b) (t : ℝ) :
    envelopeB μ ρ (b * a) s t ≤ max b (b ^ 2) * envelopeB μ ρ a s t := by
  by_cases hb₁ : 1 ≤ b
  · exact (envelopeB_amplitude μ hρ ha hs hb₁ t).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (scPair_envelope_pos μ hρ ha hs t).le)
  · have hinv : 1 ≤ b⁻¹ := (one_le_inv₀ hb).2 (le_of_not_ge hb₁)
    have h := (envelopeB_amplitude μ hρ (mul_pos hb ha) hs hinv t).1
    rw [← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul] at h
    have h' := mul_le_mul_of_nonneg_left h hb.le
    rw [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul] at h'
    exact h'.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (scPair_envelope_pos μ hρ ha hs t).le)

private theorem scPair_record_factor_le {ρ L s n : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2)
    (hs : 0 ≤ s) (hL : 0 ≤ L) (hLs : L ≤ 3 * s) (hn : 0 < n) :
    max 1 ((L / n) ^ ((1 - ρ) / 4)) ≤ 3 * max 1 ((s / n) ^ ((1 - ρ) / 4)) := by
  let α := (1 - ρ) / 4
  have hα : 0 ≤ α := by dsimp [α]; linarith only [hρ']
  have hα₁ : α ≤ 1 := by dsimp [α]; linarith only [hρ]
  have h3 : (3 : ℝ) ^ α ≤ 3 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤
      3) hα₁
  apply max_le
  · calc
      1 ≤ (3 : ℝ) * 1 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  · calc
      (L / n) ^ α ≤ (3 * (s / n)) ^ α :=
        Real.rpow_le_rpow (div_nonneg hL hn.le)
          (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hLs hn.le) hα
      _ = 3 ^ α * (s / n) ^ α := Real.mul_rpow (by norm_num) (div_nonneg hs hn.le)
      _ ≤ 3 * max 1 ((s / n) ^ α) :=
        mul_le_mul h3 (le_max_right _ _) (Real.rpow_nonneg (div_nonneg hs hn.le) _) (by norm_num)

/-- A steep trial can be transferred back from the reciprocal slope and the longer length. -/
theorem scPair_envelope_steep (μ : PtNorm 1)
    (hswap : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 b a))
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b)))
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (n s a t' : ℝ), 0 < n → 1 ≤ s → 0 < a →
      1 ≤ |t'| → |t'| ≤ 3 →
      envelopeB μ ρ (a * max 1 (((s * |t'|) / n) ^ ((1 - ρ) / 4))) (s * |t'|) (1 / |t'|) ≤
        D * envelopeB μ ρ (a * max 1 ((s / n) ^ ((1 - ρ) / 4))) s t' := by
  obtain ⟨C, hC, hswapB⟩ := envelopeB_swap μ hswap hrefl hS hρ
  refine ⟨18 * C, ?_, ?_⟩
  · linarith only [hC]
  intro n s a t' hn hs ha ht₁ ht₃
  have hs₀ := zero_lt_one.trans_le hs
  let L := s * |t'|
  let m := max 1 ((s / n) ^ ((1 - ρ) / 4))
  let mL := max 1 ((L / n) ^ ((1 - ρ) / 4))
  have hL : 1 ≤ L := hs.trans (le_mul_of_one_le_right hs₀.le ht₁)
  have hLs : L ≤ 3 * s := by
    rw [mul_comm 3 s]
    exact mul_le_mul_of_nonneg_left ht₃ hs₀.le
  have ham : 0 < a * m := mul_pos ha (zero_lt_one.trans_le (le_max_left _ _))
  have hamL : 0 < a * mL := mul_pos ha (zero_lt_one.trans_le (le_max_left _ _))
  have hmono : a * mL ≤ 3 * (a * m) := by
    rw [mul_left_comm 3 a]
    exact mul_le_mul_of_nonneg_left
      (scPair_record_factor_le hρ hρ' hs₀.le (zero_le_one.trans hL) hLs hn) ha.le
  have htime := (envelopeB_time μ hρ hρ' ham hs ht₁ (1 / |t'|)).2
  rw [mul_comm |t'| s] at htime
  have hsqrt : Real.sqrt |t'| ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (ht₃.trans (by norm_num))
  have hrecip := (hswapB t' ht₁ (ht₃.trans (by norm_num)) (a * m) s ham hs).2
  change envelopeB μ ρ (a * mL) L (1 / |t'|) ≤ _
  calc
    envelopeB μ ρ (a * mL) L (1 / |t'|) ≤ envelopeB μ ρ (3 * (a * m)) L (1 / |t'|) :=
      envelopeB_mono_amplitude μ hρ hamL hmono hL _
    _ ≤ 3 ^ 2 * envelopeB μ ρ (a * m) L (1 / |t'|) :=
      (envelopeB_amplitude μ hρ ham hL (by norm_num : (1 : ℝ) ≤ 3) _).2
    _ ≤ 3 ^ 2 * (Real.sqrt |t'| * envelopeB μ ρ (a * m) s (1 / |t'|)) :=
      mul_le_mul_of_nonneg_left htime (by norm_num)
    _ ≤ 3 ^ 2 * (2 * envelopeB μ ρ (a * m) s (1 / |t'|)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hsqrt (scPair_envelope_pos μ hρ ham hs _).le) (by norm_num)
    _ ≤ 3 ^ 2 * (2 * (C * envelopeB μ ρ (a * m) s t')) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrecip (by norm_num)) (by norm_num)
    _ = _ := by ring

/-- Time and amplitude comparisons give the longitudinal exponent from equation `pair`. -/
private theorem scPair_longitudinal (μ : PtNorm 1) {ρ z n s : ℝ} (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1 / 2) (hz : 0 < z) (hn : 1 ≤ n) (hs : 1 ≤ s) (t : ℝ) :
    (max 1 ((s / n) ^ ((1 - ρ) / 4))) ^ 2 * envelopeB μ ρ z s t ≤
      scTimeFactor ρ (s / n) * envelopeB μ ρ z n t := by
  have hn₀ := zero_lt_one.trans_le hn
  have hs₀ := zero_lt_one.trans_le hs
  let r := s / n
  let α := (1 - ρ) / 4
  have hr₀ : 0 < r := div_pos hs₀ hn₀
  have hα : 0 ≤ α := by dsimp [α]; linarith only [hρ']
  change (max 1 (r ^ α)) ^ 2 * envelopeB μ ρ z s t ≤
    scTimeFactor ρ r * envelopeB μ ρ z n t
  by_cases hr : r ≤ 1
  · have hm : r ^ α ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow hr₀.le hr hα
    rw [max_eq_left hm, one_pow, one_mul, scTimeFactor, ite_eq_left hr]
    have hns : s ≤ n := by simpa only [one_mul] using (div_le_iff₀ hn₀).1 hr
    have hn_s : 1 ≤ n / s := (le_div_iff₀ hs₀).2 (by simpa only [one_mul] using hns)
    have h := (envelopeB_time μ hρ hρ' hz hs hn_s t).1
    rw [div_mul_cancel₀ _ hs₀.ne'] at h
    have hpow : r ^ ρ * (n / s) ^ ρ = 1 := by
      rw [← Real.mul_rpow hr₀.le (div_nonneg hn₀.le hs₀.le)]
      have hcancel : r * (n / s) = 1 := by dsimp [r]; field_simp
      rw [hcancel, Real.one_rpow]
    have h' := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hr₀.le ρ)
    rwa [← mul_assoc, hpow, one_mul] at h'
  · have hr₁ : 1 ≤ r := le_of_lt (lt_of_not_ge hr)
    have hm : 1 ≤ r ^ α := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hr₁ hα
    rw [max_eq_right hm, scTimeFactor, ite_eq_right hr]
    have h := (envelopeB_time μ hρ hρ' hz hn hr₁ t).2
    have hrs : r * n = s := div_mul_cancel₀ _ hn₀.ne'
    rw [hrs] at h
    have hexponent : (r ^ α) ^ 2 * Real.sqrt r = r ^ (1 - ρ / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hr₀.le,
        ← Real.rpow_add hr₀]
      congr 1
      dsimp [α]
      norm_num
      ring
    calc
      (r ^ α) ^ 2 * envelopeB μ ρ z s t ≤ (r ^ α) ^ 2 * (Real.sqrt r * envelopeB μ ρ z n t) :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by rw [← mul_assoc, hexponent]

private theorem scPair_width_sqrt {z Q w d : ℝ} (hz : 0 ≤ z) (hQ : 0 ≤ Q)
    (hw : 0 < w) (hd : 0 ≤ d) (hwidth : z ^ 2 * w ≤ Q ^ 2) :
    z * Real.sqrt d ≤ Q * Real.sqrt (d / w) := by
  have hroot := Real.sqrt_le_sqrt hwidth
  rw [Real.sqrt_mul (sq_nonneg z), Real.sqrt_sq hz, Real.sqrt_sq hQ] at hroot
  have hsqrtw : 0 < Real.sqrt w := Real.sqrt_pos.2 hw
  rw [Real.sqrt_div hd, ← mul_div_assoc, le_div_iff₀ hsqrtw]
  calc
    z * Real.sqrt d * Real.sqrt w = (z * Real.sqrt w) * Real.sqrt d := by ring
    _ ≤ Q * Real.sqrt d := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _)

/-- The trial envelope at the frame amplitude is bounded by the pair threshold in frame units. -/
theorem scPair_envelope_frame (μ : PtNorm 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2) :
    ∃ E : ℝ, 0 < E ∧ ∀ (n : ℕ) (s z t k : ℝ), 1 ≤ n → 1 ≤ s → 1 ≤ z → |t| ≤ 2 →
      envelopeB μ ρ (z * max 1 ((s / n) ^ ((1 - ρ) / 4))) s (k / s) ≤
        E * scPairWeight ρ (s / n) ((k - t * s) / scWidth μ n t (envelopeB μ ρ z n t)) *
          envelopeB μ ρ z n t := by
  obtain ⟨E, hE, hshift⟩ := envelopeB_shift μ hρ hρ'
  obtain ⟨c, hc, hbounds⟩ := scWidth_bounds μ hρ hρ'
  refine ⟨E, hE, ?_⟩
  intro n s z t k hn hs hz ht
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hs₀ := zero_lt_one.trans_le hs
  have hz₀ := zero_lt_one.trans_le hz
  let r := s / (n : ℝ)
  let m := max 1 (r ^ ((1 - ρ) / 4))
  let Q := envelopeB μ ρ z n t
  let w := scWidth μ n t Q
  have hm : 1 ≤ m := le_max_left _ _
  have hm₀ := zero_lt_one.trans_le hm
  have hQ : 0 < Q := scPair_envelope_pos μ hρ hz₀ hn₁ t
  obtain ⟨_, hw, hwidth, _⟩ := hbounds n z t hn hz (ht.trans (by norm_num))
  have hw₀ : 0 < w := (mul_pos hc hQ).trans_le hw
  have htime : m ^ 2 * envelopeB μ ρ z s t ≤ scTimeFactor ρ r * Q :=
    scPair_longitudinal μ hρ hρ' hz₀ hn₁ hs t
  have hshiftDist : s * |k / s - t| = |k - t * s| := by
    rw [← abs_of_pos hs₀, ← abs_mul, abs_of_pos hs₀]
    congr 1
    field_simp
  have htransverse : z * Real.sqrt |k - t * s| ≤ Q * Real.sqrt (|k - t * s| / w) :=
    scPair_width_sqrt hz₀.le hQ.le hw₀ (abs_nonneg _) hwidth
  have hbase : envelopeB μ ρ (z * m) s t ≤ scTimeFactor ρ r * Q := by
    rw [mul_comm z m]
    exact (envelopeB_amplitude μ hρ hz₀ hs hm t).2.trans htime
  change envelopeB μ ρ (z * m) s (k / s) ≤ E * scPairWeight ρ r ((k - t * s) / w) * Q
  calc
    envelopeB μ ρ (z * m) s (k / s) ≤
        E * (envelopeB μ ρ (z * m) s t + (z * m) * Real.sqrt (s * |k / s - t|)) :=
      hshift t (k / s) (z * m) s (mul_pos hz₀ hm₀) hs
    _ ≤ E * (scTimeFactor ρ r * Q + m * (Q * Real.sqrt (|k - t * s| / w))) := by
      rw [hshiftDist, show z * m * Real.sqrt |k - t * s| =
        m * (z * Real.sqrt |k - t * s|) by ring]
      exact mul_le_mul_of_nonneg_left
        (add_le_add hbase (mul_le_mul_of_nonneg_left htransverse hm₀.le)) hE.le
    _ = _ := by
      rw [scPairWeight, abs_div, abs_of_pos hw₀]
      ring

end FPPLattice
