/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Pin
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.PowTest.FreeTail
import LeanPool.FPPFluctuations.Lattice.PowPinCore.LowerTail
import LeanPool.FPPFluctuations.Lattice.Curv
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.StripCompare
import LeanPool.FPPFluctuations.Lattice.ThmD
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Classical concentration controls all free costs to a prescribed pin
and produces upper strip-cost estimates for individual competitors. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

private theorem pow_endpoint_eventually_exp_le {c : ℝ} (hc : 0 < c) :
    ∀ᶠ r : ℝ in atTop, Real.exp (-(c * r ^ (3 / 5 : ℝ))) ≤ (r ^ (2 : ℕ))⁻¹ ^ (2 : ℕ) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (20 / 3) c hc).comp
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5))
  filter_upwards [ht.eventually (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_gt_atTop (0 : ℝ)] with r hr hr₀
  change (r ^ (3 / 5 : ℝ)) ^ (20 / 3 : ℝ) * Real.exp (-c * r ^ (3 / 5 : ℝ)) ≤ 1 at hr
  rw [← Real.rpow_mul hr₀.le, show (3 / 5 : ℝ) * (20 / 3) = 4 by norm_num] at hr
  have hr₄ : (0 : ℝ) < r ^ (4 : ℕ) := by positivity
  have hh : Real.exp (-(c * r ^ (3 / 5 : ℝ))) ≤ (r ^ (4 : ℕ))⁻¹ := by
    rw [← one_div, le_div_iff₀ hr₄]
    simpa only [Real.rpow_ofNat, neg_mul, mul_comm] using hr
  simpa only [inv_pow, ← pow_mul, Nat.reduceMul] using hh

private theorem pow_endpoint_summable_int :
    Summable (fun d : ℤ => (1 + |(d : ℝ)|)⁻¹ ^ (2 : ℕ)) := by
  have hs := (Real.summable_one_div_int_add_rpow (1 / 2) 2).mpr (by norm_num)
  apply hs.of_nonneg_of_le (fun _ => by positivity)
  intro d
  rw [inv_pow, ← one_div, Real.rpow_two]
  apply one_div_le_one_div_of_le
  · have hne : (d : ℝ) + 1 / 2 ≠ 0 := by
      intro hd
      have hh : ((2 * d : ℤ) : ℝ) = -1 := by push_cast; linarith only [hd]
      have hh' : 2 * d = -1 := by exact_mod_cast hh
      omega
    exact sq_pos_of_ne_zero (abs_ne_zero.mpr hne)
  · apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    exact (abs_add_le _ _).trans (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith)

/-- A single event controls the ordinary lower deviation for every possible start,
including those at distance larger than any prescribed bounded slope range. -/
theorem pow_endpoint_uniform_lower
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ ∀ a : ℤ,
      P {ω | ∃ k : ℤ, powEndpointTime n ω k a <
        n * slopeCost μ (((a : ℝ) - k) / n) - (n + |(a : ℝ) - k|) ^ (4 / 5 : ℝ)} ≤
        ENNReal.ofReal (B * (n : ℝ)⁻¹ ^ (2 : ℕ)) := by
  obtain ⟨c, R, hc, hR, htail⟩ :=
    pow_measure_free_pair_bad F ⟨hexp, hzero⟩
  obtain ⟨S, hS⟩ := eventually_atTop.mp (pow_endpoint_eventually_exp_le hc)
  let f (d : ℤ) := (1 + |(d : ℝ)|)⁻¹ ^ (2 : ℕ)
  let B := ∑' d, f d
  have hf₀ (d : ℤ) : 0 ≤ f d := by dsimp [f]; positivity
  refine ⟨B, tsum_nonneg hf₀, ?_⟩
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hn.eventually_ge_atTop (max R S)] with n hn₂ hRS
  refine ⟨hn₂, fun a => ?_⟩
  let A (d : ℤ) := {ω | powEndpointTime n ω (a - d) a <
    n * slopeCost μ ((d : ℝ) / n) - (n + |(d : ℝ)|) ^ (4 / 5 : ℝ)}
  have hsub : {ω | ∃ k : ℤ, powEndpointTime n ω k a <
      n * slopeCost μ (((a : ℝ) - k) / n) - (n + |(a : ℝ) - k|) ^ (4 / 5 : ℝ)} ⊆ ⋃ d, A d := by
    rintro ω ⟨k, hk⟩
    refine mem_iUnion.mpr ⟨a - k, ?_⟩
    simpa only [A, mem_ofPred_eq, Int.cast_sub, sub_sub_cancel] using hk
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
  have ht (d : ℤ) : P (A d) ≤ ENNReal.ofReal ((n : ℝ)⁻¹ ^ (2 : ℕ)) * ENNReal.ofReal (f d) := by
    let r : ℝ := n + |(d : ℝ)|
    let δ := r ^ (-1 / 10 : ℝ)
    have hnr' : (n : ℝ) ≤ r := le_add_of_nonneg_right (abs_nonneg _)
    have hr : 0 < r := by linarith only [hnr, hnr']
    have hv : point (vtx n a) - point (vtx 0 (a - d)) = pt2 (n : ℝ) (d : ℝ) := by
      simpa only [sub_add_cancel, Int.cast_natCast] using pow_point_vtx_sub (n : ℤ) d (a - d)
    have hshape : μ.val (point (vtx n a) - point (vtx 0 (a - d))) =
        n * slopeCost μ ((d : ℝ) / n) := by
      rw [hv, ← norm_point_vtx_eq_mul_slopeCost μ n (by omega) d]
      congr 1
    have hnorm : ‖point (vtx n a) - point (vtx 0 (a - d))‖ ≤ 8 * r := by
      rw [hv]
      exact (pow_norm_pt2_le _ _).trans (by
        rw [abs_of_nonneg (Nat.cast_nonneg n)]
        dsimp [r]
        linarith)
    have hδ₁ : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hnr, hnr']) (by
    norm_num)
    have hδ₂ : δ ^ (2 : ℕ) * r = r ^ (4 / 5 : ℝ) := by
      dsimp [δ]
      rw [← Real.rpow_mul_natCast hr.le, ← Real.rpow_add_one hr.ne']
      norm_num
    have hδ₄ : δ ^ (4 : ℕ) * r = r ^ (3 / 5 : ℝ) := by
      dsimp [δ]
      rw [← Real.rpow_mul_natCast hr.le, ← Real.rpow_add_one hr.ne']
      norm_num
    have h := htail P hP μ hμ r δ ((le_max_left R S).trans (hRS.trans hnr'))
      le_rfl hδ₁ (vtx 0 (a - d)) (vtx n a) hnorm
    rw [hshape, hδ₂, mul_assoc c, hδ₄] at h
    refine (measure_mono ?_).trans (h.trans ((ENNReal.ofReal_le_ofReal
      (hS r ((le_max_right R S).trans (hRS.trans hnr')))).trans ?_))
    · intro ω hw
      have hp := ENNReal.toReal_mono
        (stripTime_lt_top (by exact_mod_cast hn₂) ω
          (show InStrip 0 n (vtx 0 (a - d)) from ⟨le_rfl, Int.natCast_nonneg n⟩)
          (show InStrip 0 n (vtx n a) from ⟨Int.natCast_nonneg n, le_rfl⟩)).ne
        (passageTime_le_stripTime 0 n ω (vtx 0 (a - d)) (vtx n a))
      rw [ENNReal.coe_toReal] at hp
      change (passageTime ω (vtx 0 (a - d)) (vtx n a) : ℝ) ≤ powEndpointTime n ω (a - d) a at hp
      change powEndpointTime n ω (a - d) a < _ at hw
      change r ^ (4 / 5 : ℝ) < |(passageTime ω (vtx 0 (a - d)) (vtx n a) : ℝ) - _|
      change _ < _ - r ^ (4 / 5 : ℝ) at hw
      exact lt_of_lt_of_le (by linarith only [hp, hw]) (neg_le_abs _)
    · rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [show (r ^ (2 : ℕ))⁻¹ ^ (2 : ℕ) = r⁻¹ ^ (2 : ℕ) * r⁻¹ ^ (2 : ℕ) by
        rw [← inv_pow, pow_succ _ 1, pow_one]]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity)
        (inv_anti₀ (by linarith only [hnr]) hnr') _)
        (pow_le_pow_left₀ (by positivity)
          (inv_anti₀ (by positivity) (show 1 + |(d : ℝ)| ≤ r by dsimp [r]; linarith only [hnr])) _)
        (by positivity) (by positivity)
  refine (measure_mono hsub).trans ((measure_iUnion_le A).trans ((tsum_le_tsum ht).trans_eq
  ?_))
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg hf₀ pow_endpoint_summable_int,
    ← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- The strip cost of an individual competitor has a sublinear upper error
uniformly in the prescribed heights at bounded slope. -/
theorem pow_endpoint_strip_upper
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (hC1 : IsC1HolderOnCircle μ (1 / 4)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ ∀ k a : ℤ,
      |(a : ℝ) - k| ≤ 2 * n →
      P {ω | n * slopeCost μ (((a : ℝ) - k) / n) + B * (n : ℝ) ^ (4 / 5 : ℝ) <
        powEndpointTime n ω k a} ≤ ENNReal.ofReal (B * (n : ℝ)⁻¹ ^ (2 : ℕ)) := by
  have hW := assumptionW_of_atom_lt_half F hexp hatom
  obtain ⟨c, R, hc, hR, htail⟩ := pow_measure_free_pair_bad F hW
  obtain ⟨A, hA, ht⟩ := measure_stripTime_gt_passageTime_add_le_of_isC1HolderOnCircle F hW P hP μ hμ
    (strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ)
      (by norm_num) (by norm_num) hC1 2 (by norm_num)
  obtain ⟨Q, hQ, hcomp⟩ := ht 2
  obtain ⟨S, hS⟩ := eventually_atTop.mp (pow_endpoint_eventually_exp_le hc)
  let B := 2 + A + Q
  have hB : 0 < B := by dsimp [B]; positivity
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := ((isLittleO_log_rpow_rpow_atTop A (by norm_num : (0 : ℝ) < 4 / 5)).comp_tendsto
    hn).bound zero_lt_one
  refine ⟨B, hB, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), hn.eventually_ge_atTop (max R S), hlog]
    with n hn₂ hRS hnlog
  refine ⟨hn₂, fun k a hka => ?_⟩
  have hn₂' : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
  have hn₁ : (1 : ℝ) ≤ n := by linarith only [hn₂']
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  let d := a - k
  have hd : (d : ℝ) = (a : ℝ) - k := Int.cast_sub ..
  have hv : point (vtx n a) - point (vtx 0 k) = pt2 (n : ℝ) (d : ℝ) := by
    simpa only [d, add_sub_cancel, Int.cast_natCast] using pow_point_vtx_sub (n : ℤ) d k
  have hshape : μ.val (point (vtx n a) - point (vtx 0 k)) =
      n * slopeCost μ (((a : ℝ) - k) / n) := by
    rw [hv, ← hd, ← norm_point_vtx_eq_mul_slopeCost μ n (by omega) d]
    congr 1
  have hnorm : ‖point (vtx n a) - point (vtx 0 k)‖ ≤ 8 * n := by
    rw [hv]
    exact (pow_norm_pt2_le _ _).trans (by rw [abs_of_nonneg hn₀.le, hd]; linarith only [hka, hn₀])
  let δ := (n : ℝ) ^ (-1 / 10 : ℝ)
  have hδ₁ : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num)
  have hδ₂ : δ ^ (2 : ℕ) * n = (n : ℝ) ^ (4 / 5 : ℝ) := by
    dsimp [δ]
    rw [← Real.rpow_mul_natCast hn₀.le, ← Real.rpow_add_one hn₀.ne']
    norm_num
  have hδ₄ : δ ^ (4 : ℕ) * n = (n : ℝ) ^ (3 / 5 : ℝ) := by
    dsimp [δ]
    rw [← Real.rpow_mul_natCast hn₀.le, ← Real.rpow_add_one hn₀.ne']
    norm_num
  let g := n * slopeCost μ (((a : ℝ) - k) / n)
  let L := A * Real.log n ^ A
  let U := (n : ℝ) ^ (4 / 5 : ℝ)
  let E := {ω | U < |(passageTime ω (vtx 0 k) (vtx n a) : ℝ) - g|}
  let E' := {ω | (passageTime ω (vtx 0 k) (vtx n a) : ℝ≥0∞) + ENNReal.ofReal L <
    stripTime 0 n ω (vtx 0 k) (vtx n a)}
  have hL₀ : 0 ≤ L := mul_nonneg hA.le (Real.rpow_nonneg (Real.log_nonneg hn₁) _)
  have hL : L ≤ A * U := by
    apply mul_le_mul_of_nonneg_left _ hA.le
    simpa only [U, Function.comp_apply, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (Real.rpow_nonneg hn₀.le (4 / 5 : ℝ)),
      abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hn₁) A)] using hnlog
  have hE := htail P hP μ hμ n δ ((le_max_left R S).trans hRS)
    le_rfl hδ₁ (vtx 0 k) (vtx n a) hnorm
  rw [hshape, hδ₂, mul_assoc c, hδ₄] at hE
  change P E ≤ _ at hE
  have hE' := hcomp n hn₂ 0 k a hka
  simp only [zero_add] at hE'
  change P E' ≤ _ at hE'
  have hsub : {ω | g + B * U < powEndpointTime n ω k a} ⊆ E ∪ E' := by
    intro ω hw
    by_contra ht
    have hh : |(passageTime ω (vtx 0 k) (vtx n a) : ℝ) - g| ≤ U :=
      le_of_not_gt (fun h => ht (Or.inl h))
    have hh' : stripTime 0 n ω (vtx 0 k) (vtx n a) ≤
      (passageTime ω (vtx 0 k) (vtx n a) : ℝ≥0∞) + ENNReal.ofReal L :=
      le_of_not_gt (fun h => ht (Or.inr h))
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.coe_ne_top, ENNReal.ofReal_ne_top⟩) hh'
    rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal hL₀] at hreal
    change powEndpointTime n ω k a ≤ _ at hreal
    change g + B * U < _ at hw
    have hbudget : U + A * U ≤ B * U := by
      dsimp only [B]
      nlinarith only [Real.rpow_nonneg hn₀.le (4 / 5 : ℝ),
        mul_nonneg hQ.le (Real.rpow_nonneg hn₀.le (4 / 5 : ℝ))]
    linarith only [hreal, hw, (abs_le.mp hh).2, hL, hbudget]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add
    (hE.trans (ENNReal.ofReal_le_ofReal (hS n ((le_max_right R S).trans hRS)))) hE').trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : (n : ℝ) ^ (- (2 : ℝ)) = (n : ℝ)⁻¹ ^ (2 : ℕ) := by
    rw [Real.rpow_neg hn₀.le, Real.rpow_ofNat, inv_pow]
  rw [he]
  have hi : (n : ℝ)⁻¹ ^ (2 : ℕ) ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hn₁)
  have hh : ((n : ℝ) ^ (2 : ℕ))⁻¹ ^ (2 : ℕ) ≤ (n : ℝ)⁻¹ ^ (2 : ℕ) := by
    rw [← inv_pow, pow_succ _ 1, pow_one]
    exact mul_le_of_le_one_left (by positivity) hi
  dsimp only [B]
  nlinarith only [hh, hA, mul_nonneg hA.le (sq_nonneg ((n : ℝ)⁻¹)), sq_nonneg ((n : ℝ)⁻¹)]

end FPPLattice
