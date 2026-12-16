/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SecondDiff
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Vtx
public import LeanPool.FPPFluctuations.Lattice.CorContact.Defs
public import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Pin
public import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Rates
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Lower.Same.Mean
import LeanPool.FPPFluctuations.Curvature.Lower.Same.Confinement
import LeanPool.FPPFluctuations.Lattice.CorIncrement.Isometry
import LeanPool.FPPFluctuations.Curvature.Lower.Same.Start
import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Oscillation
import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Confinement
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPFluctuations.Lattice.PowPinCore.LowerTail
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! Uniform endpoint confinement and cost oscillation for pl:1573–1593. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice

private theorem same_entry_moment_transfer
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (κ : ℝ)
    (C : ℝ) (hC : 0 < C)
    (hbound : ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
      ∀ q : ℝ, |q| ≤ corVertical μ k - κ → ∀ i j : ℤ,
        (∀ᵐ ω ∂P, ∃ u v : ℝ,
          corLinearExit k N q i ω = (u : EReal) ∧ corLinearExit k N q j ω = (v : EReal)) ∧
        Integrable (fun ω => ((corLinearExit k N q i ω).toReal -
          (corLinearExit k N q j ω).toReal) ^ 2) P ∧
        (∫ ω, ((corLinearExit k N q i ω).toReal -
          (corLinearExit k N q j ω).toReal) ^ 2 ∂P) ≤ C * |(i : ℝ) - j|) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
      ∀ q : ℝ, |q| ≤ corVertical μ k - κ → ∀ i j : ℤ,
        (∀ᵐ ω ∂P, ∃ u v : ℝ,
          corLinearEntry k N q i ω = (u : EReal) ∧ corLinearEntry k N q j ω = (v : EReal)) ∧
        Integrable (fun ω => ((corLinearEntry k N q i ω).toReal -
          (corLinearEntry k N q j ω).toReal) ^ 2) P ∧
        (∫ ω, ((corLinearEntry k N q i ω).toReal -
          (corLinearEntry k N q j ω).toReal) ^ 2 ∂P) ≤ C * |(i : ℝ) - j| := by
  refine ⟨C, hC, ?_⟩
  intro k N hk hN q hq i j
  obtain ⟨R, hR, hEq⟩ := exists_measurePreserving_corLinearEntry_eq_corLinearExit hP k N
  obtain ⟨hfinite, hi, hle⟩ := hbound k N hk hN q hq (-i) (-j)
  have hm (r : ℤ) : Measurable (corLinearEntry k N q r) := by
    unfold corLinearEntry
    exact Measurable.iInf fun t =>
      (measurable_corTimeIn (corStripEdges k 0 N) (corVtx k 0 t) (corVtx k N
        r)).coe_ereal_ennreal.add
        measurable_const
  have hfin : MeasurableSet {ω | ∃ u v : ℝ, corLinearEntry k N q i ω = (u : EReal) ∧
      corLinearEntry k N q j ω = (v : EReal)} := by
    have h (r : ℤ) :
        {ω | ∃ u : ℝ, corLinearEntry k N q r ω = (u : EReal)} =
          {ω | corLinearEntry k N q r ω ≠ ⊤ ∧ corLinearEntry k N q r ω ≠ ⊥} := by
      ext ω
      constructor
      · rintro ⟨u, hu⟩
        rw [mem_ofPred_eq, hu]
        exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
      · intro hw
        exact ⟨_, (EReal.coe_toReal hw.1 hw.2).symm⟩
    rw [show {ω | ∃ u v : ℝ, corLinearEntry k N q i ω = (u : EReal) ∧
        corLinearEntry k N q j ω = (v : EReal)} =
        {ω | ∃ u : ℝ, corLinearEntry k N q i ω = (u : EReal)} ∩
        {ω | ∃ v : ℝ, corLinearEntry k N q j ω = (v : EReal)} by ext ω; simp]
    rw [h i, h j]
    exact (((measurableSet_singleton ⊤).preimage (hm i)).compl.inter
      ((measurableSet_singleton ⊥).preimage (hm i)).compl).inter
        (((measurableSet_singleton ⊤).preimage (hm j)).compl.inter
          ((measurableSet_singleton ⊥).preimage (hm j)).compl)
  have hme : Measurable (fun ω => ((corLinearEntry k N q i ω).toReal -
      (corLinearEntry k N q j ω).toReal) ^ 2) :=
    ((hm i).ereal_toReal.sub (hm j).ereal_toReal).pow_const 2
  refine ⟨?_, ?_, ?_⟩
  · rw [← hR.map_eq, ae_map_iff hR.measurable.aemeasurable hfin]
    simpa only [hEq] using hfinite
  · apply (hR.integrable_comp hme.aestronglyMeasurable).mp
    simpa only [Function.comp_def, hEq] using hi
  · conv_lhs => rw [← hR.map_eq]
    rw [integral_map hR.aemeasurable hme.aestronglyMeasurable]
    simpa only [hEq, Int.cast_neg, neg_sub_neg, abs_sub_comm] using hle

private theorem same_eventually_derivative_gap :
    ∀ᶠ n : ℕ in atTop, (Real.log n) ^ (-40 : ℝ) ≤ (Real.log n) ^ (-4 : ℝ) / 6 := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 36)).comp ht).eventually
    (eventually_le_nhds (show (0 : ℝ) < 1 / 6 by norm_num))
  filter_upwards [ht.eventually_ge_atTop 1, hs] with n hn hs
  simp only [Function.comp_apply] at hs
  have hp := mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg (zero_le_one.trans hn) (-4 : ℝ))
  rw [← Real.rpow_add (zero_lt_one.trans_le hn), show (-36 : ℝ) + -4 = -40 by norm_num] at hp
  linarith only [hp]

private theorem same_div_lam_sq_le {n : ℕ} (hlog : 1 < Real.log n)
    {lam : ℝ} (hlam : (Real.log n) ^ (-4 : ℝ) ≤ lam) :
    (5 / 8 : ℝ) ^ (powEndpointDepth n - 3) / lam ^ (2 : ℕ) ≤ (8 / 5 : ℝ) ^ (3 : ℕ) * (Real.log n) ^
      (-8 / 3 : ℝ) := by
  have hlog₀ := zero_lt_one.trans hlog
  have hpos : 0 < (Real.log n) ^ (-4 : ℝ) := Real.rpow_pos_of_pos hlog₀ _
  calc
    _ ≤ ((8 / 5 : ℝ) ^ (3 : ℕ) * (Real.log n) ^ (-32 / 3 : ℝ)) / ((Real.log n) ^ (-4 : ℝ)) ^ (2 :
      ℕ) :=
      (div_le_div_of_nonneg_right (same_depth_decay hlog) (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hpos)
          (pow_le_pow_left₀ hpos.le hlam 2))
    _ = _ := by
      rw [mul_div_assoc, ← Real.rpow_mul_natCast hlog₀.le, ← Real.rpow_sub hlog₀]
      norm_num

private theorem same_radius_times_error_tendsto (B : ℝ) (hB : 0 ≤ B) :
    Tendsto (fun n : ℕ => 4 * (powEndpointRadius n : ℝ) *
      (B * (n : ℝ) ^ (-1 / 16 : ℝ) + (Real.log n) ^ (-40 : ℝ))) atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl := Real.tendsto_log_atTop.comp hn
  have ht₁ := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 32)).comp hn).const_mul B
  have ht₂ := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 24)).comp hl).const_mul 64
  have ht : Tendsto (fun n : ℕ => B * (n : ℝ) ^ (-1 / 32 : ℝ) +
    64 * (Real.log n) ^ (-24 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, add_zero, neg_div] using ht₁.add ht₂
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) ?_ ht
  filter_upwards [pow_endpoint_eventually_radius (1 / 32) (by norm_num) 4 (by norm_num),
    hl.eventually_gt_atTop 1, eventually_ge_atTop (1 : ℕ)] with n hr hlog hn₁
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog₀ : 0 < Real.log n := zero_lt_one.trans hlog
  have hr' := pow_endpoint_radius_le_log hlog
  rw [mul_add]
  apply add_le_add
  · have hh := mul_le_mul_of_nonneg_right hr (mul_nonneg hB (Real.rpow_nonneg hn₀.le (-1 / 16 : ℝ)))
    exact hh.trans_eq (by
      rw [mul_left_comm, ← Real.rpow_add hn₀]
      norm_num)
  · have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' (by norm_num : (0 : ℝ) ≤
    4))
      (Real.rpow_nonneg hlog₀.le (-40 : ℝ))
    refine hh.trans_eq ?_
    rw [← mul_assoc, mul_assoc (4 * 16 : ℝ), ← Real.rpow_natCast,
      ← Real.rpow_add hlog₀]
    norm_num


/-- Uniform probability control of the two bad events in the proof of p:same. -/
theorem same_bad_events_of_inputs
    (h_measure_stripTime_gt_passageTime_add_le_of_useful :
      ∀ (F : Measure ℝ≥0)
          [IsProbabilityMeasure F] (_hU : UsefulLaw F) (P : Measure (Config 1))
          [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P
            μ)
          (κ : ℝ) (_hκ : 0 < κ),
          ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, ∃ Cq : ℝ, 0 < Cq ∧ ∀ n : ℕ, 2 ≤ n → ∀ a i z : ℤ,
            |deriv (slopeCost μ) (((z : ℝ) - i) / n)| ≤ μ.1 (pt2 0 1) - κ →
              P {ω | (passageTime ω (vtx a i) (vtx (a + n) z) : ℝ≥0∞) +
                    ENNReal.ofReal (C * Real.log n ^ C) <
                  stripTime a (a + n) ω (vtx a i) (vtx (a + n) z)} ≤
                ENNReal.ofReal (Cq * (n : ℝ) ^ (-q)))
    (h_secondDiff_le_rpow_and_isC1HolderOnCircle :
      ∀ (F : Measure ℝ≥0)
          [IsProbabilityMeasure F] (_hF : UsefulLaw F) (P : Measure (Config 1))
            [IsProbabilityMeasure P]
          (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
          (_hε' : ε < 1 / 2),
          (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
            secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε)) ∧
          IsC1HolderOnCircle μ (1 / 2 - ε) ∧
          (∀ t : ℝ, DifferentiableAt ℝ (slopeCost μ) t) ∧
          ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
            |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε))
    (h_integral_sq_sub_corLinearExit_le_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
          (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
          (κ : ℝ) (_hκ : 0 < κ),
          ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
            ∀ q : ℝ, |q| ≤ corVertical μ k - κ → ∀ i j : ℤ,
              (∀ᵐ ω ∂P, ∃ u v : ℝ,
                corLinearExit k N q i ω = (u : EReal) ∧ corLinearExit k N q j ω = (v : EReal)) ∧
              Integrable (fun ω => ((corLinearExit k N q i ω).toReal -
                (corLinearExit k N q j ω).toReal) ^ 2) P ∧
              (∫ ω, ((corLinearExit k N q i ω).toReal -
                (corLinearExit k N q j ω).toReal) ^ 2 ∂P) ≤ C * |(i : ℝ) - j|)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ lam₀ ≤ κ ∧ ∀ θ : ℝ, 0 < θ →
      ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ ∀ (i j a : ℤ) (p lam : ℝ), i < j →
        |p| ≤ μ.1 (pt2 0 1) - 4 * κ → (Real.log n) ^ (-4 : ℝ) ≤ lam → lam ≤ lam₀ →
        (∀ (k y : ℤ), (k = i ∨ k = j) → |(y : ℝ) - a| ≤ powEndpointRadius n →
          |deriv (slopeCost μ) (((y : ℝ) - k) / n) - p| ≤ (Real.log n) ^ (-40 : ℝ)) →
        let L : ℕ := powEndpointRadius n
        let l := a - (L : ℤ)
        let u := a + (L : ℤ)
        P ({ω | ∃ k : ℤ, (k = i ∨ k = j) ∧ ∃ y : ℤ,
          ((2 : ℕ) ^ (powEndpointDepth n - 3) : ℝ) < |(y : ℝ) - a| ∧
          powEndpointTime n ω k y - powEndpointTime n ω k a -
            p * ((y : ℝ) - a) + lam * |(y : ℝ) - a| ≤ 0} ∪
          {ω | 1 < powEndpointTime n ω i u - powEndpointTime n ω j u -
            (powEndpointTime n ω i l - powEndpointTime n ω j l)}) ≤ ENNReal.ofReal θ := by
  have hC1 : IsC1HolderOnCircle μ (1 / 4) := by
    simpa only [show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num] using
      (h_secondDiff_le_rpow_and_isC1HolderOnCircle F hU P hP μ hμ (1 / 4)
        (by norm_num) (by norm_num)).2.1
  obtain ⟨C', hC', hExit⟩ := h_integral_sq_sub_corLinearExit_le_of_useful F hU P hP μ hμ κ hκ
  obtain ⟨C, hC, hmoment⟩ := same_entry_moment_transfer F P hP μ κ C' hC' hExit
  obtain ⟨lam₀, D, hlam₀, hlamκ, hD, hstart⟩ := same_measure_wrong_start_of_inputs
    h_measure_stripTime_gt_passageTime_add_le_of_useful F hU P hP μ hμ hC1 hκ
  obtain ⟨B, hB, hmean⟩ := stripMean_bounds_of_useful_of_inputs
    h_measure_stripTime_gt_passageTime_add_le_of_useful h_secondDiff_le_rpow_and_isC1HolderOnCircle
    F hU P hP μ hμ κ hκ
  obtain ⟨b, hb, hF⟩ := hU.exp_moment
  have hF₁ := integrable_coe_of_exp hb hF
  refine ⟨lam₀, hlam₀, hlamκ, fun θ hθ => ?_⟩
  let E (n : ℕ) := B * (n : ℝ) ^ (-1 / 16 : ℝ) + (Real.log n) ^ (-40 : ℝ)
  let K := (2560000 / 3 : ℝ) * C * (8 / 5 : ℝ) ^ (3 : ℕ)
  let A (n : ℕ) := (2 * D) * (n : ℝ)⁻¹ ^ (2 : ℕ) +
    K * (Real.log n) ^ (-8 / 3 : ℝ) + 4 * (powEndpointRadius n : ℝ) * E n
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl := Real.tendsto_log_atTop.comp hn
  have hA : Tendsto A atTop (𝓝 0) := by
    have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := hn.inv_tendsto_atTop
    have h₁ := (hInv.pow 2).const_mul (2 * D)
    have h₂ := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 8 / 3)).comp hl).const_mul K
    simpa only [A, E, Function.comp_apply, neg_div, zero_pow (by decide : (2 : ℕ) ≠ 0),
      mul_zero, add_zero] using (h₁.add h₂).add (same_radius_times_error_tendsto B hB.le)
  filter_upwards [hA.eventually (eventually_le_nhds hθ), eventually_ge_atTop (2 : ℕ),
    hl.eventually_gt_atTop 1, same_eventually_derivative_gap,
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 40)).comp hl).eventually
      (eventually_le_nhds hκ), hstart] with n hAθ hn₂ hnlog hgap hflat hstart
  refine ⟨hn₂, ?_⟩
  intro i j a p lam hij hp hlam hlam₁ hder
  have hlam₀' : 0 < lam := (Real.rpow_pos_of_pos (zero_lt_one.trans hnlog) _).trans_le hlam
  let m := powEndpointDepth n - 3
  let L : ℕ := powEndpointRadius n
  let l := a - (L : ℤ)
  let u := a + (L : ℤ)
  have hstart' (k : ℤ) (hk : k = i ∨ k = j) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :=
    hstart a k p lam σ hp hlam hlam₁ hσ
      ((hder k a hk (by rw [sub_self, abs_zero]; positivity)).trans
        (hgap.trans (div_le_div_of_nonneg_right hlam (by norm_num))))
  have hminus := hstart' j (Or.inr rfl) 1 (Or.inl rfl)
  have hplus := hstart' i (Or.inl rfl) (-1) (Or.inr rfl)
  simp only [one_mul, sub_pos, Int.cast_lt] at hminus
  simp only [neg_mul, one_mul, neg_pos, sub_lt_zero, Int.cast_lt, neg_div, sub_neg_eq_add] at hplus
  let Q : Set ℝ := {p - lam / 2, p + lam / 2}
  have hvertical : corVertical μ 0 = μ.1 (pt2 0 1) := by
    rw [corVertical, corVtx, zero_mul, sub_zero]
    congr 1
    have hz : point (vtx 0 0) = 0 := by
      change point (0 : Vertex 1) = 0
      exact point_zero
    simpa only [zero_add, hz, sub_zero, Int.cast_zero, Int.cast_one] using pow_point_vtx_sub 0 1 0
  have hq (q : ℝ) (h : q ∈ Q) : |q| ≤ corVertical μ 0 - κ := by
    have hqabs : |q| ≤ |p| + lam / 2 := by
      rcases h with h | h
      · change q = p - lam / 2 at h
        rw [h]
        exact (abs_sub _ _).trans_eq (by rw [abs_of_pos (half_pos hlam₀')])
      · change q = p + lam / 2 at h
        rw [h]
        exact (abs_add_le _ _).trans_eq (by rw [abs_of_pos (half_pos hlam₀')])
    rw [hvertical]
    linarith only [hqabs, hp, hlam₁.trans hlamκ, hκ]
  have hlin (q : ℝ) (hq₀ : q ∈ Q) (x y : ℤ) := hmoment 0 n (by norm_num)
    (by exact_mod_cast hn₂) q (hq q hq₀) x y
  have hbound := same_measure_not_confined P hn₂ (a := a) hij p hlam₀' hC.le m
    (by
      have hfin (q : ℝ) (hq₀ : q ∈ Q) : ∀ᵐ ω ∂P, ∀ y : ℤ, ∃ r : ℝ, powLinearCost n q y ω =
        (r : EReal) :=
        ae_all_iff.mpr fun y => (hlin q hq₀ y y).1.mono fun ω ⟨r, _, hr, _⟩ =>
          ⟨r, by rw [pow_endpoint_linear_eq_corLinearEntry, hr]⟩
      filter_upwards [hfin (p - lam / 2) (mem_insert _ _),
        hfin (p + lam / 2) (mem_insert_of_mem _ (mem_singleton _))] with ω h₁ h₂ q h
      rcases h with h | h
      · change q = p - lam / 2 at h
        exact h ▸ h₁
      · change q = p + lam / 2 at h
        exact h ▸ h₂)
    (fun q h x y => by simpa only [pow_endpoint_linear_eq_corLinearEntry] using (hlin q h x y).2.1)
    (fun q h x y => by simpa only [pow_endpoint_linear_eq_corLinearEntry] using (hlin q h x y).2.2)
  have hu : l + ((2 * L : ℕ) : ℤ) = u := by dsimp [l, u]; omega
  have hos := pow_endpoint_measure_oscillation F hF₁ P hP hn₂ hij l (2 * L) (b := p) (E := E n)
    (fun k hk y hyl hyu => by
      rw [hu] at hyu
      have hyl' : (a : ℝ) - L ≤ y := by exact_mod_cast hyl
      have hyu' : (y : ℝ) ≤ a + L := by exact_mod_cast hyu.le
      have hy : |(y : ℝ) - a| ≤ L := abs_le.mpr
        ⟨by linarith only [hyl'], by linarith only [hyu']⟩
      have hd := hder k y hk hy
      have hband : |deriv (slopeCost μ) (((y : ℝ) - k) / n)| ≤ μ.1 (pt2 0 1) - 3 * κ / 2 := by
        have h := abs_sub_le (deriv (slopeCost μ) (((y : ℝ) - k) / n)) p 0
        rw [sub_zero, sub_zero] at h
        change (Real.log n) ^ (-40 : ℝ) ≤ κ at hflat
        linarith only [h, hd, hp, hflat, hκ]
      have hh := (hmean n hn₂ (y - k)).2
        (by simpa only [Int.cast_sub] using hband)
      rw [Int.cast_sub] at hh
      have htri := abs_sub_le
        ((∫ ω, powEndpointTime n ω 0 (y - k + 1) ∂P) - (∫ ω, powEndpointTime n ω 0 (y - k) ∂P))
        (deriv (slopeCost μ) (((y : ℝ) - k) / n)) p
      exact htri.trans (add_le_add hh hd))
  dsimp only at hos
  rw [hu] at hos
  let GMinus := {ω | ∃ s : ℤ, j < s ∧ powLinearCost n (p - lam / 2) a ω =
    ((powEndpointTime n ω s a + (p - lam / 2) * ((s : ℝ) - a) : ℝ) : EReal)}
  let GPlus := {ω | ∃ s : ℤ, s < i ∧ powLinearCost n (p + lam / 2) a ω =
    ((powEndpointTime n ω s a + (p + lam / 2) * ((s : ℝ) - a) : ℝ) : EReal)}
  let G := GMinus ∩ GPlus
  have hG : P Gᶜ ≤ ENNReal.ofReal ((2 * D) * (n : ℝ)⁻¹ ^ (2 : ℕ)) := by
    change P (GMinus ∩ GPlus)ᶜ ≤ _
    rw [compl_inter]
    refine (measure_union_le _ _).trans ((add_le_add hminus hplus).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  let N := {ω | ∃ k : ℤ, (k = i ∨ k = j) ∧ ∃ y : ℤ,
    ((2 : ℕ) ^ m : ℝ) < |(y : ℝ) - a| ∧
    powEndpointTime n ω k y - powEndpointTime n ω k a -
      p * ((y : ℝ) - a) + lam * |(y : ℝ) - a| ≤ 0}
  let O := {ω | 1 < powEndpointTime n ω i u - powEndpointTime n ω j u -
    (powEndpointTime n ω i l - powEndpointTime n ω j l)}
  have hN : P N ≤ P Gᶜ + ENNReal.ofReal (K * (Real.log n) ^ (-8 / 3 : ℝ)) := by
    refine (measure_mono ?_).trans (hbound.trans (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _))
    · rintro ω ⟨k, hk, y, hy, hcost⟩
      refine ⟨k, hk, y, ?_, hcost⟩
      have hf : ¬ |(y : ℝ) - a| ≤ ((2 : ℕ) ^ m : ℝ) := not_le.mpr hy
      rw [abs_le, not_and_or] at hf
      push Not at hf
      rcases hf with h | h
      · left
        exact_mod_cast (show (y : ℝ) < a - ((2 : ℕ) ^ m : ℝ) by linarith only [h])
      · right
        exact_mod_cast (show (a : ℝ) + ((2 : ℕ) ^ m : ℝ) < y by linarith only [h])
    · rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left (same_div_lam_sq_le hnlog hlam) (by positivity)).trans_eq (by
        dsimp only [K]
        ring)
  have hO : P O ≤ ENNReal.ofReal (4 * (L : ℝ) * E n) := by
    refine hos.trans_eq ?_
    congr 1
    push_cast
    ring
  refine ((measure_union_le N O).trans ?_).trans (ENNReal.ofReal_le_ofReal hAθ)
  refine (add_le_add (hN.trans (add_le_add_left hG _)) hO).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity)]

end FPPCurvature
