/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SecondDiff
public import LeanPool.FPPFluctuations.Lattice.PowTree.Defs
import LeanPool.FPPFluctuations.Curvature.Lower.Dual.Forward
import LeanPool.FPPFluctuations.Curvature.Lower.Shrink.Envelope
import LeanPool.FPPFluctuations.Curvature.Lower.Shrink.Selection
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Symm
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Delayed shrinkage of planar derivative windows from the obstruction (pl:1695–1748). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open CurvatureVariance FPPLattice

/-- Failure of shrinkage bounds the loss of width and all preceding widths. -/
private theorem shrink_earlier_widths (μ : PtNorm 1) (q : ℝ)
    {l₀ k l δ C : ℝ} (hU : windowWidth μ q k ≤ windowEnvelope μ q l₀ k)
    (hu : 0 ≤ windowWidth μ q k)
    (hwidth : ∀ j, l₀ ≤ j → j ≤ k → 0 ≤ windowWidth μ q j ∧ windowWidth μ q j ≤ C) (hδ : 0 ≤
      δ) (hδ' : δ ≤ 1 / 2)
    (hfail : (1 - δ) * windowEnvelope μ q l₀ k < windowWidth μ q l) :
    windowWidth μ q k - windowWidth μ q l ≤ 2 * δ * windowWidth μ q l ∧
    ∀ j : ℝ, l₀ ≤ j → j ≤ k → windowWidth μ q j ≤ 2 * Real.exp (k - j) * windowWidth μ q l := by
  let V := windowEnvelope μ q l₀ k
  let u := windowWidth μ q l
  have hV := hu.trans hU
  change 0 ≤ V at hV
  change (1 - δ) * V < u at hfail
  have htwo : V ≤ 2 * u := by nlinarith only [hδ', hV, hfail]
  constructor
  · change windowWidth μ q k ≤ V at hU
    nlinarith only [hU, hfail, mul_le_mul_of_nonneg_left htwo hδ]
  · intro j hj hjk
    have hb : BddAbove ((fun i => Real.exp (-(k - i)) * windowWidth μ q i) '' Icc l₀ k) := by
      refine ⟨C, ?_⟩
      rintro _ ⟨i, hi, rfl⟩
      obtain ⟨hp, hC⟩ := hwidth i hi.1 hi.2
      exact (mul_le_of_le_one_left hp (Real.exp_le_one_iff.mpr (by linarith only [hi.2]))).trans hC
    have hh : Real.exp (-(k - j)) * windowWidth μ q j ≤ V :=
      le_csSup hb ⟨j, ⟨hj, hjk⟩, rfl⟩
    rw [Real.exp_neg, ← div_eq_inv_mul,
      div_le_iff₀ (Real.exp_pos _)] at hh
    exact hh.trans (by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_right htwo (Real.exp_pos (k - j)).le)

private theorem shrink_error_lt {c D E w m ε M L : ℝ}
    (hD : 0 < D) (hw : 0 < w) (hm : 0 < m) (hε : 0 < ε) (hM : 0 < M) (hE : 0 ≤ E)
    (hbound : E ≤ D * Real.sqrt w * (Real.sqrt (2 * (ε / M)) + Real.exp (-(2 / 5) * L)))
    (hsmall : m * (ε / M + Real.exp (-(4 / 5) * L)) < c / (4 * D ^ 2)) :
    E ^ 2 < c * w / m := by
  let x := ε / M
  let y := Real.exp (-(2 / 5) * L)
  have hx : 0 ≤ x := div_nonneg hε.le hM.le
  have hy : 0 ≤ y := (Real.exp_pos _).le
  have hy₂ : y ^ 2 = Real.exp (-(4 / 5) * L) := by
    dsimp [y]
    rw [pow_two, ← Real.exp_add]
    congr 1; ring
  have hsqrt := Real.sq_sqrt (show 0 ≤ 2 * x by positivity)
  have hsum : (Real.sqrt (2 * x) + y) ^ 2 ≤ 4 * (x + y ^ 2) := by
    nlinarith only [sq_nonneg (Real.sqrt (2 * x) - y), hsqrt, sq_nonneg y]
  have hsq := pow_le_pow_left₀ hE hbound 2
  change E ^ 2 ≤ (D * Real.sqrt w * (Real.sqrt (2 * x) + y)) ^ 2 at hsq
  rw [mul_pow, mul_pow, Real.sq_sqrt hw.le] at hsq
  apply (lt_div_iff₀ hm).mpr
  calc
    E ^ 2 * m ≤ (D ^ 2 * w * (Real.sqrt (2 * x) + y) ^ 2) * m :=
      mul_le_mul_of_nonneg_right hsq hm.le
    _ ≤ (D ^ 2 * w * (4 * (x + y ^ 2))) * m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity)) hm.le
    _ = (4 * D ^ 2) * (m * (x + y ^ 2)) * w := by ring
    _ < c * w := by
      rw [hy₂]
      have h := (lt_div_iff₀ (show 0 < 4 * D ^ 2 by positivity)).mp hsmall
      rw [mul_comm (4 * D ^ 2)]
      exact mul_lt_mul_of_pos_right h hw

private theorem shrink_nat_le_of_log_le {N n : ℕ} (hN : 0 < N) (hn : 0 < n)
    (h : Real.log N ≤ Real.log n) : N ≤ n := by
  exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast hN) (by exact_mod_cast hn)).mp h

private theorem shrink_schedule_growing (l₀ τ : ℝ) (hτ : 0 < τ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ᶠ l : ℝ in atTop,
        let L := 10 * Real.log l
        let M := l / Real.log l ^ 4
        2 ≤ L ∧ L ≤ l / 2 ∧ l₀ ≤ l - L ∧ 1 ≤ M ∧
          ∀ n : ℕ, 2 ≤ n → l ≤ Real.log n → Real.log n ≤ 7 * l →
            0 < planarMovement none n ∧
            (planarMovement none n : ℝ) * (ε / M + Real.exp (-(4 / 5) * L)) < τ := by
  let ε := min (1 / 4) (τ / 56)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hετ : ε ≤ τ / 56 := min_le_right ..
  obtain ⟨N, hN⟩ := eventually_atTop.mp firstMove_asymptotics.2
  let N' := max N 2
  have hN' : 0 < N' := by dsimp [N']; omega
  have hlogsmall := Real.isLittleO_log_id_atTop.bound (show 0 < (1 / 20 : ℝ) by norm_num)
  have hMsmall : Tendsto (fun l : ℝ => Real.log l ^ 4 / l) atTop (𝓝 0) := by
    simpa only [one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero
  have hdecay := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 7 by norm_num)).eventually
    (gt_mem_nhds (show 0 < τ / 28 by positivity))
  refine ⟨ε, hε, min_le_left .., ?_⟩
  filter_upwards [hlogsmall, Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (max 1 (2 * l₀)), hMsmall.eventually (gt_mem_nhds zero_lt_one),
    eventually_ge_atTop (Real.log N'), hdecay] with l hsmall hlog hl hMq hlogN hdecay
  let L := 10 * Real.log l
  let M := l / Real.log l ^ 4
  have hl₀ : 0 < l := zero_lt_one.trans_le ((le_max_left ..).trans hl)
  have hlog₀ : 0 < Real.log l := zero_lt_one.trans_le hlog
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog₀.le, id_eq, abs_of_pos hl₀] at hsmall
  have hL : 2 ≤ L := by dsimp [L]; linarith only [hlog]
  have hL' : L ≤ l / 2 := by dsimp [L]; linarith only [hsmall]
  have hlogpow : 0 < Real.log l ^ 4 := pow_pos hlog₀ _
  have hM : 1 ≤ M := by
    have h := (div_lt_iff₀ hl₀).mp (show Real.log l ^ 4 / l < 1 from hMq)
    exact (le_div_iff₀ hlogpow).mpr (by simpa only [one_mul] using h.le)
  refine ⟨hL, hL', by linarith only [hL', (le_max_right (1 : ℝ) (2 * l₀)).trans hl], hM,
    fun n hn₂ hn hn' => ?_⟩
  have hnN := shrink_nat_le_of_log_le hN' (show 0 < n by omega) (hlogN.trans hn)
  have hnlog : 0 < Real.log n := hl₀.trans_le hn
  have hlogs := Real.log_le_log hl₀ hn
  have hpows := pow_le_pow_left₀ hlog₀.le hlogs 4
  have hdenom : 0 < Real.log (Real.log n) ^ 4 := hlogpow.trans_le hpows
  obtain ⟨hupper, hlower⟩ := hN n ((le_max_left N 2).trans hnN)
  change 0 < firstMove n ∧
    (firstMove n : ℝ) * (ε / M + Real.exp (-(4 / 5) * L)) < τ
  have hmove₀ : (0 : ℝ) < firstMove n := (div_pos hnlog hdenom).trans_le hlower
  have hmoveM : (firstMove n : ℝ) ≤ 14 * M := by
    calc
      _ ≤ 2 * Real.log n / Real.log (Real.log n) ^ 4 := hupper
      _ ≤ (2 * (7 * l)) / Real.log l ^ 4 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hn' (by norm_num)) hlogpow hpows
      _ = 14 * M := by dsimp [M]; ring
  have hM' : M ≤ l := div_le_self hl₀.le (one_le_pow₀ hlog)
  have hD : M * Real.exp (-(4 / 5) * L) < τ / 28 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hM' (Real.exp_pos _).le)
    change l ^ (-(7 : ℝ)) < τ / 28 at hdecay
    convert hdecay using 1
    dsimp [L]
    rw [Real.rpow_def_of_pos hl₀]
    nth_rw 1 [← Real.exp_log hl₀]
    rw [← Real.exp_add]
    congr 1; ring
  refine ⟨by exact_mod_cast hmove₀, ?_⟩
  have hh : (firstMove n : ℝ) * (ε / M + Real.exp (-(4 / 5) * L)) ≤
      14 * ε + 14 * (M * Real.exp (-(4 / 5) * L)) := by
    apply (mul_le_mul_of_nonneg_right hmoveM (by positivity)).trans_eq
    rw [mul_add, mul_assoc, mul_div_cancel₀ _ (ne_of_gt (zero_lt_one.trans_le hM))]
    ring
  linarith only [hh, hD, hετ, hτ]

private theorem shrink_schedule (movementParameter : Option ℕ)
    (hm : ∀ m : ℕ, movementParameter = some m → 0 < m) (l₀ τ : ℝ) (hτ : 0 < τ) :
    ∃ ε L₀ : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ 2 ≤ L₀ ∧
      ∀ᶠ l : ℝ in atTop,
        let L := if movementParameter.isNone then 10 * Real.log l else L₀
        let M := if movementParameter.isNone then l / Real.log l ^ 4 else 1
        2 ≤ L ∧ L ≤ l / 2 ∧ l₀ ≤ l - L ∧ 1 ≤ M ∧
          ∀ n : ℕ, 2 ≤ n → l ≤ Real.log n → Real.log n ≤ 7 * l →
            0 < planarMovement movementParameter n ∧
            (planarMovement movementParameter n : ℝ) * (ε / M + Real.exp (-(4 / 5) * L)) < τ := by
  cases movementParameter with
  | none =>
    obtain ⟨ε, hε, hε', h⟩ := shrink_schedule_growing l₀ τ hτ
    exact ⟨ε, 2, hε, hε', le_rfl, h⟩
  | some m =>
    have hm := hm m rfl
    have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
    let ε := min (1 / 4) (τ / (2 * m))
    have hε : 0 < ε := lt_min (by norm_num) (by positivity)
    obtain ⟨L, hL'⟩ := eventually_atTop.mp
      ((eventually_ge_atTop (2 : ℝ)).and
        (((Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop (show (0 : ℝ) < 4 / 5 by norm_num))).const_mul (m :
            ℝ)).eventually
            (gt_mem_nhds (show (m : ℝ) * 0 < τ / 2 by simpa only [mul_zero] using
              (show 0 < τ / 2 by positivity)))))
    obtain ⟨hL₂, hLsmall⟩ := hL' L le_rfl
    refine ⟨ε, L, hε, min_le_left .., hL₂, ?_⟩
    filter_upwards [eventually_ge_atTop (max (2 * L) (l₀ + L))] with l hl
    refine ⟨hL₂, ?_, ?_, le_rfl, fun _ _ _ _ => ⟨hm, ?_⟩⟩
    · change L ≤ l / 2
      linarith only [(le_max_left (2 * L) (l₀ + L)).trans hl]
    · change l₀ ≤ l - L
      linarith only [(le_max_right (2 * L) (l₀ + L)).trans hl]
    · change (m : ℝ) * (ε / 1 + Real.exp (-(4 / 5) * L)) < τ
      change (m : ℝ) * Real.exp (-(4 / 5 * L)) < τ / 2 at hLsmall
      have hε' := (le_div_iff₀ (show 0 < 2 * (m : ℝ) by positivity)).mp
        (min_le_right (1 / 4 : ℝ) (τ / (2 * m)))
      rw [div_one, mul_add, neg_mul]
      linarith only [hε', hLsmall]

/-- The delayed shrink bound (pl:1695–1748) in both planar movement regimes, given
the published obstruction, width estimates, and smoothness. -/
theorem windowWidth_shrink_of_contactBound_of_inputs
    (h_obstruction_of_contactBound :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
          (c₀ C₀ κ T : ℝ) (_hc₀ : 0 < c₀) (_hC₀ : 0 < C₀) (_hκ : 0 < κ) (_hT : 0 < T),
          ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ (a : ℝ) (movementParameter : Option ℕ),
            (match movementParameter with | none => 0 < a | some m => a = 200 ∧ m₀ ≤ m) →
            ContactBound P μ a →
            ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ t w : ℝ,
              |t| ≤ T → (n : ℝ) ^ c₀ ≤ w → w ≤ C₀ * n →
              |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - 2 * κ →
              |deriv (slopeCost μ) (t - w / (2 * n)) - deriv (slopeCost μ) t| ≤ (Real.log n ^ 40)⁻¹
              →
              |deriv (slopeCost μ) (t + w / (2 * n)) - deriv (slopeCost μ) t| ≤ (Real.log n ^ 40)⁻¹
              →
              c * w / (planarMovement movementParameter n : ℝ) ≤ powErrorScale μ n t w ^ 2)
    (h_windowWidth_bounds_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
          ∃ κ l₀ c C : ℝ, 0 < κ ∧ 1 ≤ l₀ ∧ 0 < c ∧ 0 < C ∧ ∀ s₀ : ℝ, |s₀| ≤ 1 →
            let q := deriv (slopeCost μ) s₀
            ∀ l : ℝ, l₀ ≤ l →
              (derivWindow μ q l).Nonempty ∧ BddAbove (derivWindow μ q l) ∧
              BddBelow (derivWindow μ q l) ∧
              deriv (slopeCost μ) (sSup (derivWindow μ q l)) = q + Real.exp (-l) ∧
              deriv (slopeCost μ) (sInf (derivWindow μ q l)) = q - Real.exp (-l) ∧
              (∀ s ∈ derivWindow μ q l, |deriv (slopeCost μ) s| ≤ μ.val (pt2 0 1) - 3 * κ) ∧
              c * Real.exp (-4 * l) ≤ windowWidth μ q l ∧ windowWidth μ q l ≤ C ∧
              windowWidth μ q l ≤ windowEnvelope μ q l₀ l ∧ windowEnvelope μ q l₀ l ≤ C ∧
              ∀ l' : ℝ, l₀ ≤ l' → l' ≤ l →
                windowWidth μ q l ≤ windowWidth μ q l' ∧
                windowEnvelope μ q l₀ l ≤ windowEnvelope μ q l₀ l')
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
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ (a : ℝ) (movementParameter : Option ℕ),
      (match movementParameter with | none => 0 < a | some m => a = 200 ∧ m₀ ≤ m) →
      ContactBound P μ a →
      ∃ l₀ ε L₀ : ℝ, 1 ≤ l₀ ∧ 0 < ε ∧ 2 ≤ L₀ ∧
      ∀ᶠ l : ℝ in atTop, ∀ s₀ : ℝ, |s₀| ≤ 1 →
        let q := deriv (slopeCost μ) s₀
        let L := if movementParameter.isNone then 10 * Real.log l else L₀
        let M := if movementParameter.isNone then l / Real.log l ^ 4 else 1
        l₀ ≤ l - L ∧
          windowWidth μ q l ≤ (1 - ε / M) * windowEnvelope μ q l₀ (l - L) := by
  obtain ⟨κ, l₀, b, C₀, hκ, hl₀, hb, hC₀, hwidth⟩ :=
    h_windowWidth_bounds_of_useful F hU P hP μ hμ
  obtain ⟨_, hcircle, hd, _⟩ :=
    h_secondDiff_le_rpow_and_isC1HolderOnCircle F hU P hP μ hμ (1 / 4) (by norm_num) (by norm_num)
  have hm : Monotone (deriv (slopeCost μ)) :=
    fun s t hst => (slopeCost_convexOn μ).monotoneOn_deriv (fun u _ => hd u)
      (mem_univ s) (mem_univ t) hst
  obtain ⟨T, hT, hslope⟩ := exists_deriv_slopeCost_eq_bounded μ (by norm_num : (0 : ℝ) < 1 / 2 - 1 /
  4)
    hcircle (timeConstant_refl F P hP μ hμ) (3 * κ) (by positivity)
  have hends (q : ℝ) (hq : ∃ s₀ : ℝ, |s₀| ≤ 1 ∧ q = deriv (slopeCost μ) s₀)
      (i : ℝ) (hi : l₀ ≤ i) :
      let x := sInf (derivWindow μ q i)
      let y := sSup (derivWindow μ q i)
      |deriv (slopeCost μ) x| ≤ μ.val (pt2 0 1) - 3 * κ ∧
      |deriv (slopeCost μ) y| ≤ μ.val (pt2 0 1) - 3 * κ := by
    obtain ⟨s₀, hs₀, rfl⟩ := hq
    obtain ⟨_, _, _, hy, hx, hband, _⟩ := hwidth s₀ hs₀ i hi
    constructor
    · apply hband
      change |deriv (slopeCost μ) _ - _| ≤ _
      rw [hx, sub_sub_cancel_left, abs_neg, abs_of_pos (Real.exp_pos _)]
    · apply hband
      change |deriv (slopeCost μ) _ - _| ≤ _
      rw [hy, add_sub_cancel_left, abs_of_pos (Real.exp_pos _)]
  obtain ⟨C, hC, henv⟩ := shrink_endpoint_envelope_bound μ hd hm hb
    (T := T) (fun q hq i hi => by
      have ⟨hxT, hyT⟩ := hends q hq i hi
      obtain ⟨s₀, hs₀, rfl⟩ := hq
      obtain ⟨hne, ha, hlower, hy, hx, _, hu, _⟩ := hwidth s₀ hs₀ i hi
      exact ⟨hne, ha, hlower, (hslope _ hxT).2 _ rfl, (hslope _ hyT).2 _ rfl, hx, hy, hu⟩)
  obtain ⟨m₀, hm₀, hobst⟩ :=
    h_obstruction_of_contactBound F hU P hP μ hμ (1 / 8) C₀ κ T (by norm_num) hC₀ hκ hT
  refine ⟨m₀, hm₀, fun a movementParameter hreg hcontact => ?_⟩
  obtain ⟨c, hc, N, hN, hobst⟩ := hobst a movementParameter hreg hcontact
  let D := 4 + 2 * C
  have hD : 0 < D := by dsimp only [D]; positivity
  have hmove (m : ℕ) (hm : movementParameter = some m) : 0 < m := by
    rw [hm] at hreg
    exact lt_of_lt_of_le Nat.zero_lt_one (hm₀.trans hreg.2)
  obtain ⟨ε, L₀, hε, hε', hL₀, hsched⟩ :=
    shrink_schedule movementParameter hmove l₀ (c / (4 * D ^ 2)) (by positivity)
  refine ⟨l₀, ε, L₀, hl₀, hε, hL₀, ?_⟩
  filter_upwards [hsched, shrink_selected_length b C₀ hb hC₀, shrink_selected_error μ hd hm,
    eventually_ge_atTop (Real.log N)] with l hsch hlen herr hlarge s₀ hs₀
  let q := deriv (slopeCost μ) s₀
  let L := if movementParameter.isNone then 10 * Real.log l else L₀
  let M := if movementParameter.isNone then l / Real.log l ^ 4 else 1
  let k := l - L
  let x := sInf (derivWindow μ q l)
  let y := sSup (derivWindow μ q l)
  let u := windowWidth μ q l
  let t := (x + y) / 2
  let n := ⌈Real.exp (2 * l - L) / u⌉₊
  let w := (n : ℝ) * u
  obtain ⟨hL, hL', hk, hM, hmove⟩ := hsch
  change l₀ ≤ k at hk
  have hkl : k + 2 ≤ l := by dsimp only [k]; linarith only [hL]
  have hl : l₀ ≤ l := by linarith only [hk, hkl]
  have hL₀' : 0 ≤ L := by linarith only [hL]
  obtain ⟨_, _, _, hy, hx, _, hu, huC, _⟩ := hwidth s₀ hs₀ l hl
  obtain ⟨hn, hnlog, hnlog', hw, hw', hwp⟩ := hlen L u hL' hu huC
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hMn : 0 < M := zero_lt_one.trans_le hM
  have hδ : 0 ≤ ε / M := by positivity
  have hδ' : ε / M ≤ 1 / 2 := (div_le_self hε.le hM).trans (hε'.trans (by norm_num))
  refine ⟨hk, ?_⟩
  by_contra! hfail
  obtain ⟨_, _, _, _, _, _, huk, _, hUk, _⟩ := hwidth s₀ hs₀ k hk
  obtain ⟨hf₁, hf₂⟩ := shrink_earlier_widths μ q hUk
    ((mul_pos hb (Real.exp_pos _)).le.trans huk) (fun j hj _ => by
      obtain ⟨_, _, _, _, _, _, hjlo, hjhi, _⟩ := hwidth s₀ hs₀ j hj
      exact ⟨(mul_pos hb (Real.exp_pos _)).le.trans hjlo, hjhi⟩) hδ hδ' hfail
  have hq : ∃ s : ℝ, |s| ≤ 1 ∧ q = deriv (slopeCost μ) s := ⟨s₀, hs₀, rfl⟩
  have hB (s : ℝ) (hs : s ∈ ({x, y} : Set ℝ)) :
      envelopeB μ (1 / 10) 1 n s ≤ Real.sqrt (2 * (2 * (ε / M)) * w) +
        C * w ^ (1 / 10 : ℝ) * Real.exp ((l - L) * (4 / 5)) :=
    henv q l k n (2 * (ε / M)) hq hk hkl hnR hf₁ hf₂ s
      (by simpa only [mem_insert_iff, mem_singleton_iff] using hs)
  have huv : y - x = u := rfl
  have hxy : x ≤ y := sub_nonneg.mp ((mul_pos hb (Real.exp_pos _)).le.trans hu)
  have hgap : deriv (slopeCost μ) y - deriv (slopeCost μ) x = 2 * Real.exp (-l) := by
    change deriv (slopeCost μ) x = _ at hx
    change deriv (slopeCost μ) y = _ at hy
    rw [hx, hy]
    ring
  obtain ⟨hpx, hpy⟩ := hends q hq l hl
  have hxT : |x| ≤ T := (hslope _ hpx).2 _ rfl
  have hyT : |y| ≤ T := (hslope _ hpy).2 _ rfl
  obtain ⟨ht, hpt, hleft, hright, hE, hE'⟩ :=
    herr n x y L (2 * (ε / M)) C T _ hn (hnlog' hL₀')
      hxy hxT hyT hpx hpy hgap hL₀' (by positivity) hC.le (by rwa [huv]) (by rwa [huv])
      (by simpa only [huv] using hB)
  rw [huv] at hleft hright hE hE'
  obtain ⟨hmpos, hmsmall⟩ := hmove n hn hnlog (hnlog' hL₀')
  have hmpos' : (0 : ℝ) < planarMovement movementParameter n := by exact_mod_cast hmpos
  have hwpos : 0 < w := (Real.exp_pos _).trans_le hw
  have hlt := shrink_error_lt hD hwpos hmpos' hε hMn hE hE' hmsmall
  have hNn := shrink_nat_le_of_log_le (show 0 < N by omega) (show 0 < n by omega)
    (hlarge.trans hnlog)
  have hwC : w ≤ C₀ * n := by
    rw [mul_comm C₀]
    exact mul_le_mul_of_nonneg_left huC (Nat.cast_nonneg _)
  have hpt' : |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - 2 * κ := by
    linarith only [hpt, hκ]
  exact (not_lt_of_ge (hobst n hNn t w ht (hwp hL₀') hwC hpt' hleft hright)) hlt

end FPPCurvature
