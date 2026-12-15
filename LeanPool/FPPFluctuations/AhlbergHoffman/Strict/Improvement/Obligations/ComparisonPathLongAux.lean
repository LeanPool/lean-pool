/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ComparisonPathLongAuxBasic

/-! Uniform floor-mean estimates for passage times along long paths. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ComparisonPathLongAux

/-- The floor-mean limit is uniform over all lattice roundings at bounded distance. -/
lemma mean_approx {P : Measure Config} {e : Plane}
    {n : ℕ+} {w δ : ℝ} (hw : 0 ≤ w) (hδ : 0 < δ)
    (hlip : ∀ z z' : ℤ × ℤ,
      |(meanPassage P z).toReal - (meanPassage P z').toReal| ≤ w * latticeL1 (z - z'))
    (hlim : Tendsto (fun k : ℕ+ =>
      ((k : ℕ) : ℝ)⁻¹ * (meanPassage P (latticeFloor (((k : ℕ) : ℝ) • ((n : ℝ) • e)))).toReal)
      atTop (𝓝 (n : ℝ))) :
    ∃ N₀ : ℕ+, ∀ N : ℕ+, N₀ ≤ N →
      8 * w / δ ≤ (N : ℝ) → ∀ z : ℤ × ℤ,
      ‖toPlane z - ((n : ℝ) * (N : ℝ)) • e‖ ≤ 1 →
      |(meanPassage P z).toReal - (n : ℝ) * (N : ℝ)| ≤ δ * (N : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.1 hlim) (δ / 2) (half_pos hδ))
  refine ⟨N₀, fun N hN hlarge z hz => ?_⟩
  have hNp : (0 : ℝ) < N := by positivity
  have hfloor := hN₀ N hN
  rw [Real.dist_eq] at hfloor
  have hround := rounding_l1 hz
  have hx : (N : ℝ) • ((n : ℝ) • e) = ((n : ℝ) * (N : ℝ)) • e := by
    rw [smul_smul, mul_comm]
  rw [hx] at hfloor
  have hf : |(meanPassage P (latticeFloor (((n : ℝ) * (N : ℝ)) • e))).toReal -
      (n : ℝ) * (N : ℝ)| ≤ δ / 2 * (N : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hfloor.le hNp.le
    have habs : ∀ a : ℝ, |a| * (N : ℝ) = |a * (N : ℝ)| := fun a => by
      rw [abs_mul, abs_of_pos hNp]
    rw [habs] at hm
    have heq : ((N : ℝ)⁻¹ * (meanPassage P (latticeFloor (((n : ℝ) * (N : ℝ)) • e))).toReal -
        (n : ℝ)) * (N : ℝ) =
        (meanPassage P (latticeFloor (((n : ℝ) * (N : ℝ)) • e))).toReal - (n : ℝ) * (N : ℝ) := by
      field_simp
    rw [heq] at hm
    exact hm
  have hr := (hlip z (latticeFloor (((n : ℝ) * (N : ℝ)) • e))).trans
    (mul_le_mul_of_nonneg_left hround hw)
  have hscale : 8 * w ≤ (N : ℝ) * δ := (div_le_iff₀ hδ).1 hlarge
  have ht := abs_sub_le (meanPassage P z).toReal
    (meanPassage P (latticeFloor (((n : ℝ) * (N : ℝ)) • e))).toReal ((n : ℝ) * (N : ℝ))
  linarith only [ht, hr, hf, hscale]

/-- Rounding and the tilt leave three quarters of the excess budget for the mean. -/
lemma tilt_error {h : Plane →L[ℝ] ℝ} {e : Plane} (he : h e = 1)
    (n N : ℕ+) {z : ℤ × ℤ} {g : ℝ}
    (hz : ‖toPlane z - ((n : ℝ) * (N : ℝ)) • e‖ ≤ 1)
    (hg : |g - (n : ℝ) * (N : ℝ)| ≤ (N : ℝ) / (8 * (n : ℝ)))
    (hlarge : 8 * (n : ℝ) * ‖h‖ ≤ (N : ℝ)) :
    |g - tilt n * h (toPlane z)| ≤ 3 * (N : ℝ) / (4 * (n : ℝ)) := by
  have hn : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ (n : ℕ) from n.pos)
  have ht : 0 ≤ tilt n ∧ tilt n ≤ 1 := by
    unfold tilt
    have hs : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1]
    constructor
    · have hd : 1 / (2 * (n : ℝ) ^ 2) ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [hs])
      linarith only [hd]
    · linarith only [one_div_nonneg.mpr (show 0 ≤ 2 * (n : ℝ) ^ 2 by positivity)]
  have hh : |h (toPlane z) - (n : ℝ) * (N : ℝ)| ≤ ‖h‖ := by
    have hb := h.le_opNorm (toPlane z - ((n : ℝ) * (N : ℝ)) • e)
    rw [map_sub, map_smul, he, smul_eq_mul, mul_one, Real.norm_eq_abs] at hb
    exact hb.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hz (norm_nonneg h))
  have hround : |tilt n * ((n : ℝ) * (N : ℝ) - h (toPlane z))| ≤ (N : ℝ) / (8 * (n : ℝ)) := by
    rw [abs_mul, abs_of_nonneg ht.1, abs_sub_comm]
    calc tilt n * |h (toPlane z) - (n : ℝ) * (N : ℝ)|
        ≤ 1 * ‖h‖ := mul_le_mul ht.2 hh (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      _ ≤ (N : ℝ) / (8 * (n : ℝ)) := by
        rw [one_mul, le_div_iff₀ (by positivity)]
        linarith only [hlarge]
  have hbias : (n : ℝ) * (N : ℝ) - tilt n * ((n : ℝ) * (N : ℝ)) =
      (N : ℝ) / (2 * (n : ℝ)) := by
    unfold tilt
    field_simp
    ring
  have htri := abs_add_le (g - (n : ℝ) * (N : ℝ))
    (((n : ℝ) * (N : ℝ) - tilt n * ((n : ℝ) * (N : ℝ))) +
      tilt n * ((n : ℝ) * (N : ℝ) - h (toPlane z)))
  have htri2 := abs_add_le ((n : ℝ) * (N : ℝ) - tilt n * ((n : ℝ) * (N : ℝ)))
    (tilt n * ((n : ℝ) * (N : ℝ) - h (toPlane z)))
  have heq : g - (n : ℝ) * (N : ℝ) +
      (((n : ℝ) * (N : ℝ) - tilt n * ((n : ℝ) * (N : ℝ))) +
      tilt n * ((n : ℝ) * (N : ℝ) - h (toPlane z))) = g - tilt n * h (toPlane z) := by ring
  rw [heq] at htri
  rw [hbias] at htri
  rw [hbias, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) / (2 * (n : ℝ)))] at htri2
  have hsum : (N : ℝ) / (8 * (n : ℝ)) + (N : ℝ) / (2 * (n : ℝ)) +
      (N : ℝ) / (8 * (n : ℝ)) = 3 * (N : ℝ) / (4 * (n : ℝ)) := by ring
  linarith only [htri, htri2, hg, hround, hsum]

/-- Markov's inequality with the slack left after the deterministic tilt estimate. -/
lemma probability_abs_le {P : Measure Config} [IsProbabilityMeasure P]
    {X : Config → ℝ} {g a N n : ℝ} (hN : 0 < N) (hn : 0 < n)
    (hX : Integrable X P)
    (hL1 : ∫ ω, |X ω - g| ∂P ≤ N / (4 * n ^ 2))
    (hga : |g - a| ≤ 3 * N / (4 * n)) :
    P {ω | N / n < |X ω - a|} ≤ ENNReal.ofReal (1 / n) := by
  have hsub : {ω | N / n < |X ω - a|} ⊆ {ω | N / (4 * n) ≤ |X ω - g|} := by
    intro ω hω
    change N / n < |X ω - a| at hω
    change N / (4 * n) ≤ |X ω - g|
    have ht := abs_sub_le (X ω) g a
    have heq : N / n = N / (4 * n) + 3 * N / (4 * n) := by ring
    linarith only [hω, ht, hga, heq]
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun ω => abs_nonneg (X ω - g)) (hX.sub (integrable_const g)).abs (N / (4 * n))
  have hbound : P.real {ω | N / (4 * n) ≤ |X ω - g|} ≤ 1 / n := by
    have hden : 0 < N / (4 * n) := by positivity
    have heq : N / (4 * n ^ 2) = (N / (4 * n)) * (1 / n) := by field_simp
    rw [heq] at hL1
    nlinarith only [hm, hL1, hden]
  refine (measure_mono hsub).trans ?_
  calc P {ω | N / (4 * n) ≤ |X ω - g|}
      = ENNReal.ofReal (P.real {ω | N / (4 * n) ≤ |X ω - g|}) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (1 / n) := ENNReal.ofReal_le_ofReal hbound

end AhlbergHoffman.Strict.Improvement.ComparisonPathLongAux
