/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.Dirs.Geometry
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.Interval

/-! A uniform upper estimate for the vertical connections at the ends of the full strip. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

private theorem sc_upper_vertical_error_le {B C D q : ℝ} (hB : 0 < B) (hC : 0 < C)
    (hD : 0 < D) (hq : 1 ≤ q) :
    C * Real.sqrt (B * q) * Real.log (2 + B * q) +
      D * (Real.sqrt (B * q * q ^ (1 / 4 : ℝ)) + q ^ (1 / 4 : ℝ)) ≤
      (C * Real.sqrt B * (4 * (2 + B) ^ (1 / 4 : ℝ)) +
        D * (Real.sqrt B + 1)) * q ^ (3 / 4 : ℝ) := by
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  have hq₁ : 0 < q := zero_lt_one.trans_le hq
  have hl : Real.log (2 + B * q) ≤ (4 * (2 + B) ^ (1 / 4 : ℝ)) * q ^ (1 / 4 : ℝ) := calc
    _ ≤ (2 + B * q) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) :=
      Real.log_le_rpow_div (by positivity) (by norm_num)
    _ ≤ ((2 + B) * q) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) := by
      gcongr
      linarith only [hq]
    _ = _ := by rw [Real.mul_rpow (by positivity) hq₀]; ring
  have hh : q ^ (1 / 2 : ℝ) * q ^ (1 / 4 : ℝ) = q ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hq₁]
    norm_num
  have hs : Real.sqrt (B * q * q ^ (1 / 4 : ℝ)) ≤ Real.sqrt B * q ^ (3 / 4 : ℝ) := calc
    _ = Real.sqrt B * q ^ (5 / 8 : ℝ) := by
      rw [mul_assoc, show q * q ^ (1 / 4 : ℝ) = q ^ (1 + 1 / 4 : ℝ) from by
        rw [Real.rpow_add hq₁, Real.rpow_one]]
      rw [Real.sqrt_mul hB.le, Real.sqrt_eq_rpow (q ^ (1 + 1 / 4 : ℝ)), ← Real.rpow_mul hq₀]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq (by norm_num))
      (Real.sqrt_nonneg _)
  have he : q ^ (1 / 4 : ℝ) ≤ q ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
  calc
    _ ≤ (C * Real.sqrt (B * q)) * ((4 * (2 + B) ^ (1 / 4 : ℝ)) * q ^ (1 / 4 : ℝ)) +
        D * (Real.sqrt B * q ^ (3 / 4 : ℝ) + q ^ (3 / 4 : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hl (by positivity))
        (mul_le_mul_of_nonneg_left (add_le_add hs he) hD.le)
    _ = _ := by
      rw [Real.sqrt_mul hB.le q, Real.sqrt_eq_rpow q, ← hh]
      ring

private theorem sc_upper_vertical_geometry (μ : PtNorm 1) (a b k : ℤ) :
    ‖point (vtx a (b + k)) - point (vtx a b)‖ = |(k : ℝ)| ∧
    μ.val (point (vtx a (b + k)) - point (vtx a b)) = μ.val (pt2 0 1) * |(k : ℝ)| := by
  rw [dirs_point_sub_pt2]
  simp only [vtx, sub_self, Int.cast_add, add_sub_cancel_left]
  refine ⟨?_, ?_⟩
  · rw [apGeom_pt2_norm, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, Real.sqrt_sq_eq_abs]
  · have hh := apGeom_pt2_smul (k : ℝ) 0 1
    rw [mul_zero, mul_one] at hh
    rw [← hh, map_smul_eq_mul, Real.norm_eq_abs, mul_comm]

theorem sc_upper_vertical_tendsto
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hW : AssumptionW 1 F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (Q : ℕ → ℝ)
    (hQ : Tendsto Q atTop atTop) (a b : ℕ → ℤ) (B : ℝ) (hB : 0 < B)
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun j => P {ω | ∃ k : ℤ, |(k : ℝ)| ≤ B * Q j ∧
      μ.val (pt2 0 1) * |(k : ℝ)| + η * Q j <
        (passageTime ω (vtx (a j) (b j)) (vtx (a j) (b j + k)) : ℝ)}) atTop (𝓝 0) := by
  obtain ⟨C, hC, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F hW
  obtain ⟨D, hD, hconc⟩ := measure_abs_passageTime_sub_integral_gt_le F hW
  let L := C * Real.sqrt B * (4 * (2 + B) ^ (1 / 4 : ℝ)) + D * (Real.sqrt B + 1)
  have hL : 0 < L := by dsimp [L]; positivity
  have herr : ∀ᶠ j in atTop, L * (Q j) ^ (3 / 4 : ℝ) ≤ η * Q j := by
    have hlim := (tendsto_rpow_neg_atTop (show 0 < (1 / 4 : ℝ) by norm_num)).comp hQ
    filter_upwards [hlim.eventually_lt_const (div_pos hη hL), hQ.eventually_ge_atTop 1] with j hj
      hjq
    have hq : 0 < Q j := zero_lt_one.trans_le hjq
    have he : (Q j) ^ (3 / 4 : ℝ) = (Q j) ^ (-(1 / 4 : ℝ)) * Q j := by
      calc
        _ = (Q j) ^ (-(1 / 4 : ℝ) + 1) := by norm_num
        _ = _ := by rw [Real.rpow_add hq, Real.rpow_one]
    rw [he, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      simpa only [mul_comm L, Function.comp_apply] using ((lt_div_iff₀ hL).1 hj).le) hq.le
  let R (j : ℕ) : ℤ := ⌈B * Q j⌉
  have hbound : ∀ᶠ j in atTop, P {ω | ∃ k : ℤ, |(k : ℝ)| ≤ B * Q j ∧
      μ.val (pt2 0 1) * |(k : ℝ)| + η * Q j <
        (passageTime ω (vtx (a j) (b j)) (vtx (a j) (b j + k)) : ℝ)} ≤
      ENNReal.ofReal ((2 * B + 3) * Q j * Real.exp (-(Q j ^ (1 / 4 : ℝ)))) := by
    filter_upwards [herr, hQ.eventually_ge_atTop 1] with j hj hjq
    let q := Q j
    let v := q ^ (1 / 4 : ℝ)
    let u := vtx (a j) (b j)
    let z (k : ℤ) := vtx (a j) (b j + k)
    let E (k : ℤ) := {ω | |(k : ℝ)| ≤ B * q ∧
      μ.val (pt2 0 1) * |(k : ℝ)| + η * q < (passageTime ω u (z k) : ℝ)}
    have hq : 0 < q := zero_lt_one.trans_le hjq
    have hv : 1 ≤ v := Real.one_le_rpow hjq (by norm_num)
    have hE (k : ℤ) : P (E k) ≤ ENNReal.ofReal (Real.exp (-v)) := by
      by_cases hk : |(k : ℝ)| ≤ B * q
      swap
      · simp [E, hk]
      by_cases hk₀ : k = 0
      · subst k
        have hnone : E 0 = ∅ := by
          ext ω
          simp [E, z, u, CurvatureVariance.Infra.FPP.passageTime_self, not_lt.mpr (mul_nonneg hη.le
            hq.le)]
        simp [hnone]
      have huz : u ≠ z k := by
        intro he
        have he' := congrArg (fun w : Vertex 1 => w.2 0) he
        change b j = b j + k at he'
        exact hk₀ (by omega)
      obtain ⟨hr, hm⟩ := sc_upper_vertical_geometry μ (a j) (b j) k
      have hmb := (hmean P hP μ hμ u (z k) huz).2
      have hthr := hconc P hP u (z k) huz v hv
      refine (measure_mono ?_).trans hthr
      intro ω hω
      have hω' := hω.2
      have hr' : ‖point (z k) - point u‖ ≤ B * q := hr.trans_le hk
      have hmean' : (∫ ω', (passageTime ω' u (z k) : ℝ) ∂P) ≤
          μ.val (pt2 0 1) * |(k : ℝ)| + C * Real.sqrt (B * q) * Real.log (2 + B * q) := by
        refine hmb.trans ?_
        rw [hm]
        apply add_le_add_right
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr') hC.le
        · exact Real.log_le_log (by positivity) (add_le_add_right hr' 2)
        · exact Real.log_nonneg (by linarith only [norm_nonneg (point (z k) - point u)])
        · positivity
      have hd' : D * (Real.sqrt (‖point (z k) - point u‖ * v) + v) ≤
          D * (Real.sqrt (B * q * v) + v) := by gcongr
      have he := (sc_upper_vertical_error_le hB hC hD hjq).trans hj
      exact (show D * (Real.sqrt (‖point (z k) - point u‖ * v) + v) <
          (passageTime ω u (z k) : ℝ) - ∫ ω', (passageTime ω' u (z k) : ℝ) ∂P by
        linarith only [hmean', hd', he, hω']).trans_le (le_abs_self _)
    let S := Finset.Icc (-R j) (R j)
    have hsub : {ω | ∃ k, ω ∈ E k} ⊆ ⋃ k ∈ S, E k := by
      rintro ω ⟨k, hk, hcost⟩
      have habs : |(k : ℝ)| ≤ (R j : ℝ) := hk.trans (Int.le_ceil _)
      rw [abs_le] at habs
      refine mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hk, hcost⟩
      · exact_mod_cast habs.1
      · exact_mod_cast habs.2
    have hR : 0 ≤ R j := by
      exact_mod_cast (show (0 : ℝ) ≤ (R j : ℝ) from (mul_nonneg hB.le hq.le).trans (Int.le_ceil _))
    have hcard : (S.card : ℝ) ≤ (2 * B + 3) * q := by
      dsimp only [S]
      rw [← Int.cast_natCast, Int.card_Icc_of_le (a := -R j) (b := R j) (by omega)]
      push_cast
      have hb := Int.ceil_lt_add_one (B * q)
      change (R j : ℝ) < B * q + 1 at hb
      nlinarith only [hb, hjq]
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le S E).trans ?_)
    calc
      _ ≤ ∑ _k ∈ S, ENNReal.ofReal (Real.exp (-v)) := Finset.sum_le_sum fun k _ => hE k
      _ = (S.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-v)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le)
  have hl : Tendsto (fun j => Q j * Real.exp (-(Q j ^ (1 / 4 : ℝ)))) atTop (𝓝 0) := by
    have hv := (tendsto_rpow_atTop (show 0 < (1 / 4 : ℝ) by norm_num)).comp hQ
    have ht := ((tendsto_exp_div_rpow_atTop 4).inv_tendsto_atTop).comp hv
    refine ht.congr' ?_
    filter_upwards [hQ.eventually_ge_atTop 1] with j hj
    have hq : 0 < Q j := zero_lt_one.trans_le hj
    have he : (Q j ^ (1 / 4 : ℝ)) ^ (4 : ℝ) = Q j := by
      rw [← Real.rpow_mul hq.le]
      norm_num
    change (Real.exp (Q j ^ (1 / 4 : ℝ)) / (Q j ^ (1 / 4 : ℝ)) ^ (4 : ℝ))⁻¹ = _
    rw [he, inv_div, Real.exp_neg, div_eq_mul_inv]
  have hl' : Tendsto (fun j => ENNReal.ofReal ((2 * B + 3) * Q j *
      Real.exp (-(Q j ^ (1 / 4 : ℝ))))) atTop (𝓝 0) := by
    have hl₀ : Tendsto (fun j => (2 * B + 3) * Q j * Real.exp (-(Q j ^ (1 / 4 : ℝ))))
        atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_assoc, mul_zero] using
        ((tendsto_const_nhds (x := 2 * B + 3)).mul hl)
    exact ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.continuousAt.tendsto.comp hl₀
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl'
    (.of_forall fun _ => zero_le) hbound

end FPPLattice
