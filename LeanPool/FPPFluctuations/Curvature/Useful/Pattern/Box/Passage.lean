/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.Base.Basic
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.Box.Union
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform passage-time approximation on the inner box (J1:1402–1421). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice

private theorem pattern_eventually_mean_error_le (r : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∀ R : ℝ, 0 ≤ R → R ≤ 2 * (r : ℝ) * N →
      C * Real.sqrt R * Real.log (2 + R) ≤ N / 2 := by
  let L : ℝ := 2 * r + 2
  have hL : 0 < L := by dsimp [L]; positivity
  have hcoeff : 0 < 1 / (2 * C * L) := by positivity
  have hlim := (tendsto_const_mul_atTop_of_pos hL).mpr
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound hcoeff
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually he)
  refine ⟨max 1 M, fun N hN R hR hRN => ?_⟩
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (le_max_left 1 M).trans hN
  have hbig : 2 + R ≤ L * N := by dsimp [L]; linarith
  have hlog := hM N ((le_max_right 1 M).trans hN)
  change ‖Real.log (L * N)‖ ≤ _ at hlog
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _), ← Real.sqrt_eq_rpow] at hlog
  have hs : C * Real.sqrt (L * N) * (1 / (2 * C * L) * Real.sqrt (L * N)) = N / 2 := by
    calc
      _ = (C * (1 / (2 * C * L))) * (Real.sqrt (L * N))^2 := by ring
      _ = _ := by
        rw [Real.sq_sqrt (by positivity)]
        field_simp
  calc
    _ ≤ C * Real.sqrt (L * N) * Real.log (L * N) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hC.le)
        (Real.log_le_log (by linarith) hbig) (Real.log_nonneg (by linarith)) (by positivity)
    _ ≤ C * Real.sqrt (L * N) * (1 / (2 * C * L) * Real.sqrt (L * N)) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hlog) (by positivity)
    _ = _ := hs

theorem pattern_norm_sub_le_of_mem_patBox {N r : ℕ} {s u w : Vertex 1}
    (hu : u ∈ patBox N r s) (hw : w ∈ patBox N r s) :
    ‖point w - point u‖ ≤ 2 * (r : ℝ) * N := by
  obtain ⟨γ, _, hlen⟩ := exists_isPath_length_eq_l1Dist w u
  have hd := pattern_l1Dist_le_of_mem_patBox hw hu
  refine (norm_point_sub_le_length γ).trans ?_
  rw [hlen]
  exact_mod_cast (show l1Dist w u ≤ 2 * r * N by simpa only [mul_assoc] using hd)

/-- Uniform approximation to the time constant for all pairs at scale N in the inner box. -/
theorem pattern_eventually_measure_inaccurate_passage_le (G : Measure ℝ≥0)
    [IsProbabilityMeasure G] (hW : AssumptionW 1 G) (r : ℕ) (hr : 1 ≤ r)
    (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P G →
        ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ s : Vertex 1,
          P {ω | ∃ u ∈ patBox N r s, ∃ w ∈ patBox N r s,
            (N : ℝ) < |(passageTime ω u w : ℝ) - μ.val (point w - point u)|} ≤ ENNReal.ofReal
                η := by
  obtain ⟨C, hC, htail⟩ := measure_abs_passageTime_sub_integral_gt_le G hW
  obtain ⟨A, hA, hmean⟩ := integral_passageTime_sub_timeConstant_bounds G hW
  obtain ⟨M, hM⟩ := pattern_eventually_mean_error_le r hA
  let t := 1 / (4 * C)
  have ht : 0 < t := by dsimp [t]; positivity
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hr)
  let d := min t (t^2 / (2 * (r : ℝ)))
  have hd : 0 < d := lt_min ht (by positivity)
  have hrd : 2 * (r : ℝ) * d ≤ t^2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hCt : C * (t + t) = 1 / 2 := by
    dsimp [t]
    field_simp
    ring
  obtain ⟨L, _, hL⟩ := pattern_eventually_box_poly_mul_exp_le r zero_le_one hd hη
  refine ⟨max (max M L) ⌈d⁻¹⌉₊, fun N hN P _ hP μ hμ s => ?_⟩
  have hNM : M ≤ N := (le_max_left M L).trans ((le_max_left _ _).trans hN)
  have hNL : L ≤ N := (le_max_right M L).trans ((le_max_left _ _).trans hN)
  have hNd : d⁻¹ ≤ (N : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right (max M L) ⌈d⁻¹⌉₊).trans hN)
  have hv : 1 ≤ d * N := by
    rw [← mul_inv_cancel₀ hd.ne']
    exact mul_le_mul_of_nonneg_left hNd hd.le
  let E (u w : Vertex 1) := {ω : Config 1 |
    (N : ℝ) < |(passageTime ω u w : ℝ) - μ.val (point w - point u)|}
  have hE (u : Vertex 1) (hu : u ∈ patBox N r s) (w : Vertex 1) (hw : w ∈ patBox N r s) :
      P (E u w) ≤ ENNReal.ofReal (Real.exp (-(d * N))) := by
    by_cases huw : u = w
    · subst w
      have hzero : E u u = ∅ := by
        ext ω
        simp only [E, mem_ofPred_eq, passageTime_self, NNReal.coe_zero, sub_self, map_zero,
          abs_zero, mem_empty_iff_false, iff_false, not_lt]
        exact Nat.cast_nonneg _
      rw [hzero, measure_empty]
      exact zero_le
    have hR := pattern_norm_sub_le_of_mem_patBox hu hw
    have hroot : Real.sqrt (‖point w - point u‖ * (d * N)) ≤ t * N := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      calc
        _ ≤ (2 * (r : ℝ) * N) * (d * N) := by gcongr
        _ = (2 * (r : ℝ) * d) * (N : ℝ)^2 := by ring
        _ ≤ t^2 * (N : ℝ)^2 := by gcongr
        _ = _ := by ring
    have hthreshold : C * (Real.sqrt (‖point w - point u‖ * (d * N)) + d * N) ≤ N / 2 := by
      calc
        _ ≤ C * (t * N + t * N) := mul_le_mul_of_nonneg_left
          (add_le_add hroot (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))
            hC.le
        _ = _ := by rw [← add_mul, ← mul_assoc, hCt]; ring
    obtain ⟨hlo, hhi⟩ := hmean P hP μ hμ u w huw
    have hh := hM N hNM _ (norm_nonneg _) hR
    refine (measure_mono ?_).trans (htail P hP u w huw (d * N) hv)
    intro ω hω
    let m := ∫ ξ, (passageTime ξ u w : ℝ) ∂P
    have hmd : |m - μ.val (point w - point u)| ≤ N / 2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
      linarith only [hhi, hh]
    have htri := abs_sub_le ((passageTime ω u w : ℝ)) m (μ.val (point w - point u))
    change (N : ℝ) < |(passageTime ω u w : ℝ) - μ.val (point w - point u)| at hω
    change _ < |(passageTime ω u w : ℝ) - m|
    linarith only [htri, hmd, hthreshold, hω]
  refine (pattern_measure_box_pair_union_le P N r s E hE).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by simpa only [one_mul] using hL N hNL)

end FPPCurvature
