/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitTail.HitCoordinates
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Completing the square in the two-regime tail and summing unit shells. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem packedHitTail_geometric_sum {a : ℝ} (ha : 0 < a) :
    (∑' N : ℕ, ENNReal.ofReal (Real.exp (-a * N))) < ∞ := by
  have h : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  simp_rw [mul_comm (-a), Real.exp_natCast_mul, ENNReal.ofReal_pow (Real.exp_nonneg (-a))]
  apply tsum_geometric_lt_top.mpr
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr h

private theorem packedHitTail_square {c δ L l t : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) (hL : 0 < L)
    (hcut : δ * l ≤ c) (ht : 0 ≤ t) :
    l * t - l ^ 2 * L / (4 * c) ≤ c * min (t ^ 2 / L) (t / δ) := by
  rw [mul_min_of_nonneg _ _ hc.le]
  apply le_min
  · have hs : 0 ≤ (2 * c * t - l * L) ^ 2 / (4 * c * L) := by positivity
    calc
      _ ≤ (l * t - l ^ 2 * L / (4 * c)) + (2 * c * t - l * L) ^ 2 / (4 * c * L) :=
        le_add_of_nonneg_right hs
      _ = _ := by field_simp [hc.ne', hL.ne']; ring
  · have he := (le_div_iff₀ hδ).2 (by linarith only [hcut] : l * δ ≤ c)
    calc
      _ ≤ l * t := sub_le_self _ (by positivity)
      _ ≤ (c / δ) * t := mul_le_mul_of_nonneg_right he ht
      _ = _ := by ring

theorem packedHitTail_exponential_shells {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {M : Ω → ℝ} (hM : Measurable M) (hM0 : ∀ w, 0 ≤ M w)
    {θ D : ℝ} (hθ : 0 < θ)
    (htail : ∀ t : ℝ, 0 ≤ t →
      μ {w | t ≤ M w} ≤ ENNReal.ofReal (2 * Real.exp (-(2 * θ) * t + D))) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (θ * M w)) ∂μ) ≤
      ENNReal.ofReal (2 * Real.exp θ) * ENNReal.ofReal (Real.exp D) *
        ∑' N : ℕ, ENNReal.ofReal (Real.exp (-θ * N)) := by
  let A (N : ℕ) : Set Ω := {w | (N : ℝ) ≤ M w}
  let f (N : ℕ) := (A N).indicator
    (fun _ => ENNReal.ofReal (Real.exp (θ * ((N : ℝ) + 1))))
  have hA (N : ℕ) : MeasurableSet (A N) := measurableSet_le measurable_const hM
  have hf (N : ℕ) : Measurable (f N) := measurable_const.indicator (hA N)
  have hpoint (w : Ω) : ENNReal.ofReal (Real.exp (θ * M w)) ≤ ∑' N, f N w := by
    let N := ⌊M w⌋₊
    have hw : w ∈ A N := Nat.floor_le (hM0 w)
    refine le_trans ?_ (le_tsum _ N)
    rw [show f N w = _ from indicator_of_mem hw _]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (M w)).le hθ.le))
  calc
    _ ≤ ∫⁻ w, ∑' N, f N w ∂μ := lintegral_mono hpoint
    _ = ∑' N, ∫⁻ w, f N w ∂μ := lintegral_tsum (fun N => (hf N).aemeasurable)
    _ ≤ ∑' N : ℕ, ENNReal.ofReal (2 * Real.exp θ) * ENNReal.ofReal (Real.exp D) *
        ENNReal.ofReal (Real.exp (-θ * N)) := by
      apply tsum_le_tsum
      intro N
      change (∫⁻ w, f N w ∂μ) ≤ ENNReal.ofReal (2 * Real.exp θ) * ENNReal.ofReal (Real.exp D) *
        ENNReal.ofReal (Real.exp (-θ * (N : ℝ)))
      rw [show (∫⁻ w, f N w ∂μ) =
          ENNReal.ofReal (Real.exp (θ * ((N : ℝ) + 1))) * μ (A N) from
        lintegral_indicator_const (hA N) _]
      refine (mul_le_mul_right (htail N (Nat.cast_nonneg N)) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.exp θ),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.exp θ * Real.exp D)]
      congr 1
      rw [show Real.exp (θ * ((N : ℝ) + 1)) * (2 * Real.exp (-(2 * θ) * N + D)) =
        2 * (Real.exp (θ * ((N : ℝ) + 1)) * Real.exp (-(2 * θ) * N + D)) by ring,
        ← Real.exp_add]
      simp only [mul_assoc, ← Real.exp_add]
      rw [show θ * ((N : ℝ) + 1) + (-(2 * θ) * N + D) = θ + D + -θ * N by ring]
    _ = _ := ENNReal.tsum_mul_left

theorem packedHitTail_scaled_window_tail {c : ℝ} (hc : 0 < c)
    (htail : ∀ {n m : ℕ} (e : Fin m ↪ Fin n) (u : ℝ), 0 ≤ u →
      geometricSteps n {w | u ≤ geometricWalkMaximum (fun k => w (e k))} ≤
        ENNReal.ofReal (2 * Real.exp (-c * min (u ^ 2 / (m + 1 : ℝ)) u)))
    (ε : TASEP.Positive) (hε : ε.val ≤ 1) {l : ℝ}
    (hcut : Real.sqrt ε.val * l ≤ c) (n N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    geometricSteps n {w | t ≤ packedHitTailWindow ε N w} ≤
      ENNReal.ofReal (2 * Real.exp (-l * t + l ^ 2 * ((N : ℝ) + 2) / (4 * c))) := by
  let δ := Real.sqrt ε.val
  let m := packedHitTailPrefix ε n N
  let e : Fin m ↪ Fin n := ⟨Fin.castLE (min_le_left ..), Fin.castLE_injective _⟩
  let L := ε.val * ((m : ℝ) + 1)
  have hδ : 0 < δ := Real.sqrt_pos.2 ε.property
  have hL : 0 < L := mul_pos ε.property (by positivity)
  have hs : {w | t ≤ packedHitTailWindow ε N w} =
      {w | t / δ ≤ geometricWalkMaximum (fun j => w (e j))} := by
    ext w
    change t ≤ δ * geometricWalkMaximum _ ↔ t / δ ≤ geometricWalkMaximum _
    rw [div_le_iff₀ hδ, mul_comm δ]
    rfl
  rw [hs]
  refine (htail e (t / δ) (div_nonneg ht hδ.le)).trans ?_
  have hscale : (t / δ) ^ 2 / ((m : ℝ) + 1) = t ^ 2 / L := by
    rw [div_pow, div_div, show δ ^ 2 = ε.val from Real.sq_sqrt ε.property.le]
  rw [hscale]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  have hb := packedHitTail_square hc hδ hL hcut ht
  have hlen : L ≤ (N : ℝ) + 2 := packedHitTail_prefix_length ε hε n N
  have hcost := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlen (sq_nonneg l)) (show 0 ≤ 4 * c by positivity)
  linarith only [hb, hcost]

end KPZDirectedLandscape.KPZFixedPoint
