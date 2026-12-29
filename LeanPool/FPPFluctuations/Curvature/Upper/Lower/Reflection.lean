/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Lattice.ScLargeLower.Cells
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Symm
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Lattice.Crude.LowerTail
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPFluctuations.Lattice.StripCompare.Boxes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Reflection gives a linear shape gap for backward pieces (pl:975, 979). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem upperLower_point_eq_pt2 (z : Vertex 1) : point z = pt2 z.1 (z.2 0) := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rfl
  · ext i
    fin_cases i
    rfl

theorem upperLower_chart_bounds {n w C H t : ℝ} (hn : 0 < n) (hw : 0 < w)
    (hwC : w ≤ C * n) (hH : 0 ≤ H) (ht : |t| ≤ 1) {z : Vertex 1}
    (hz : max |scCoordR n z| |scCoordY t w z| ≤ H) :
    |(z.1 : ℝ)| ≤ H * n ∧ |(z.2 0 : ℝ)| ≤ (C + 1) * H * n := by
  have hr := (le_max_left _ _).trans hz
  have hy := (le_max_right _ _).trans hz
  rw [scCoordR, abs_div, abs_of_pos hn, div_le_iff₀ hn] at hr
  rw [scCoordY, abs_div, abs_of_pos hw, div_le_iff₀ hw] at hy
  have htR : |t * (z.1 : ℝ)| ≤ H * n := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul ht hr (abs_nonneg _) zero_le_one
  have h := abs_add_le ((z.2 0 : ℝ) - t * z.1) (t * z.1)
  rw [sub_add_cancel] at h
  refine ⟨hr, ?_⟩
  nlinarith only [h, hy, htR, mul_le_mul_of_nonneg_left hwC hH]

theorem upperLower_reflected_gap (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) {n w Q t b₀ b g η H : ℝ}
    (hn : 0 < n) (hw : 0 < w) (hg : 0 < g) (hη : 0 ≤ η)
    (hb₀ : ∀ s : ℝ, slopeCost μ t + b₀ * (s - t) ≤ slopeCost μ s)
    (hζ : g ≤ slopeCost μ t - t * b₀) (hb : |b - b₀| ≤ Q / w) {z : Vertex 1}
    (hr : scCoordR n z ≤ -η) (hrneg : scCoordR n z < 0)
    (hy : |scCoordY t w z| ≤ H) :
    scLinear μ t b z + 2 * g * η * n - Q * H ≤ μ.val (point z) := by
  have hz : (z.1 : ℝ) < 0 := by
    have h := (div_lt_iff₀ hn).mp hrneg
    simpa only [zero_mul] using h
  have hr' : η * n ≤ -(z.1 : ℝ) := by
    have h := (div_le_iff₀ hn).mp hr
    linarith only [h]
  let s := (z.2 0 : ℝ) / -(z.1 : ℝ)
  have hc := mul_le_mul_of_nonneg_left (hb₀ s) (neg_pos.mpr hz).le
  have hmul : -(z.1 : ℝ) * s = z.2 0 := by
    exact mul_div_cancel₀ _ (neg_pos.mpr hz).ne'
  have hgap := mul_le_mul hζ hr' (mul_nonneg hη hn.le)
    (hg.le.trans hζ)
  have hb' : |b - b₀| * w ≤ Q := (le_div_iff₀ hw).mp hb
  have hQ : 0 ≤ Q := (mul_nonneg (abs_nonneg _) hw.le).trans hb'
  have hloss : (b - b₀) * w * scCoordY t w z ≤ Q * H := calc
    _ ≤ |(b - b₀) * w * scCoordY t w z| := le_abs_self _
    _ = |b - b₀| * w * |scCoordY t w z| := by rw [abs_mul, abs_mul, abs_of_pos hw]
    _ ≤ _ := mul_le_mul hb' hy (abs_nonneg _) hQ
  rw [upperLower_point_eq_pt2, ← timeConstant_pt2_neg_left F P hP μ hμ,
    timeConstant_pt2_eq_mul_slopeCost μ (neg_pos.mpr hz),
    scLargeLower_linear_chart μ b hn hw]
  have hx : n * scCoordR n z = z.1 := by
    rw [scCoordR, mul_div_cancel₀ _ hn.ne']
  have hy' : w * scCoordY t w z = (z.2 0 : ℝ) - t * z.1 := by
    rw [scCoordY, mul_div_cancel₀ _ hw.ne']
  rw [hx]
  change -(z.1 : ℝ) * (slopeCost μ t + b₀ * (s - t)) ≤
    -(z.1 : ℝ) * slopeCost μ s at hc
  change _ ≤ -(z.1 : ℝ) * slopeCost μ s
  nlinarith only [hc, hgap, hmul, hloss, hy',
    show b * w * scCoordY t w z = (b - b₀) * w * scCoordY t w z +
      b₀ * ((z.2 0 : ℝ) - t * z.1) by rw [← hy']; ring,
    show -(z.1 : ℝ) * (slopeCost μ t + b₀ * (s - t)) =
      (z.1 : ℝ) * slopeCost μ t + b₀ * ((z.2 0 : ℝ) - t * z.1) +
        2 * (slopeCost μ t - t * b₀) * -(z.1 : ℝ) by
      linear_combination b₀ * hmul]

theorem upperLower_norm_le_chart (C H : ℝ) {n w t : ℝ} (hn : 0 < n) (hw : 0 < w)
    (hwC : w ≤ C * n) (hH : 0 ≤ H) (ht : |t| ≤ 1) {z : Vertex 1}
    (hz : max |scCoordR n z| |scCoordY t w z| ≤ H) :
    ‖point z‖ ≤ ((C + 2) * H) * n := by
  obtain ⟨hr, hy⟩ := upperLower_chart_bounds hn hw hwC hH ht hz
  rw [upperLower_point_eq_pt2, apGeom_pt2_norm]
  calc
    _ ≤ |(z.1 : ℝ)| + |(z.2 0 : ℝ)| := by
      rw [← Real.sqrt_sq (show 0 ≤ |(z.1 : ℝ)| + |(z.2 0 : ℝ)| by positivity)]
      apply Real.sqrt_le_sqrt
      nlinarith only [sq_abs (z.1 : ℝ), sq_abs (z.2 0 : ℝ),
        mul_nonneg (abs_nonneg (z.1 : ℝ)) (abs_nonneg (z.2 0 : ℝ))]
    _ ≤ _ := by linarith only [hr, hy, show (C + 2) * H * n = H * n + (C + 1) * H * n by ring]

/-- At fixed box size and fixed separation in scaled time, the ordinary lower tail is
exponentially small in the base length, uniformly over pairs in the box. -/
theorem upperLower_measure_crude_box (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) {K η ε : ℝ}
    (hK : 0 < K) (hη : 0 < η) (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      P {ω | ∃ p z : Vertex 1, ‖point p‖ ≤ K * n ∧ ‖point z‖ ≤ K * n ∧
        η * n ≤ ‖point z - point p‖ ∧
        (passageTime ω p z : ℝ) < μ.val (point z - point p) - ε * ‖point z - point p‖} ≤
      ENNReal.ofReal (Real.exp (-(a * n))) := by
  obtain ⟨B, b, hB, hb, htail⟩ := crude_measure_free_lower F hF.assumptionW hε
  let a := b * η / 2
  have ha : 0 < a := by dsimp [a]; positivity
  let L := 2 * K + 3
  have hL : 0 < L := by dsimp [L]; positivity
  have he := ((isLittleO_pow_exp_pos_mul_atTop 4 ha).const_mul_left (L ^ 4 * B)).bound
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually he)
  refine ⟨a, ha, max 1 N₀, ?_⟩
  intro n hn
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (le_max_left 1 N₀).trans hn
  let r := ⌈K * n⌉₊
  let V := stripCompareBox 0 r
  let E (p z : Vertex 1) : Set (Config 1) := {ω | η * n ≤ ‖point z - point p‖ ∧
    (passageTime ω p z : ℝ) < μ.val (point z - point p) - ε * ‖point z - point p‖}
  have hsub : {ω | ∃ p z : Vertex 1, ‖point p‖ ≤ K * n ∧ ‖point z‖ ≤ K * n ∧ ω ∈ E p z} ⊆
      ⋃ p ∈ V, ⋃ z ∈ V, E p z := by
    rintro ω ⟨p, z, hp, hz, he⟩
    have hm (u : Vertex 1) (hu : ‖point u‖ ≤ K * n) : u ∈ V := by
      apply stripCompare_mem_box
      simpa only [CurvatureVariance.Infra.FPP.point_zero, sub_zero] using hu.trans (Nat.le_ceil _)
    exact mem_iUnion₂.mpr ⟨p, hm p hp, mem_iUnion₂.mpr ⟨z, hm z hz, he⟩⟩
  have hprob (p z : Vertex 1) : P (E p z) ≤ ENNReal.ofReal (B * Real.exp (-(2 * a * n))) := by
    by_cases h : η * n ≤ ‖point z - point p‖
    · refine ((measure_mono (s := E p z) (fun _ hw => hw.2)).trans (htail P hP μ hμ p z)).trans ?_
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB.le
      dsimp only [a]
      nlinarith only [mul_le_mul_of_nonneg_left h hb.le]
    · simp [E, h]
  have hcard : (V.card : ℝ) ≤ (L * n) ^ 2 := by
    have hr : (r : ℝ) ≤ K * n + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hc : (V.card : ℝ) ≤ (2 * (r : ℝ) + 1) ^ 2 := by
      exact_mod_cast stripCompare_card_box_le 0 r
    refine hc.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    dsimp only [L]
    nlinarith only [hr, hn₁]
  have hsum : P (⋃ p ∈ V, ⋃ z ∈ V, E p z) ≤
      ENNReal.ofReal ((V.card : ℝ) * (V.card : ℝ) * (B * Real.exp (-(2 * a * n)))) := by
    refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun p _ =>
      (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun z _ => hprob p z)) |>.trans_eq ?_
    simp only [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
  refine ((measure_mono hsub).trans hsum).trans (ENNReal.ofReal_le_ofReal ?_)
  have hdom := hN₀ n ((le_max_right _ _).trans hn)
  have hh : L ^ 4 * B * (n : ℝ) ^ 4 ≤ Real.exp (a * n) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg
      (show 0 ≤ L ^ 4 * B * (n : ℝ) ^ 4 by positivity),
      abs_of_nonneg (Real.exp_nonneg _), one_mul] using hdom
  calc
    _ ≤ (L * n) ^ 2 * (L * n) ^ 2 * (B * Real.exp (-(2 * a * n))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hcard hcard (by positivity) (by positivity)) (by
      positivity)
    _ = (L ^ 4 * B * (n : ℝ) ^ 4) * Real.exp (-(2 * a * n)) := by ring
    _ ≤ Real.exp (a * n) * Real.exp (-(2 * a * n)) :=
      mul_le_mul_of_nonneg_right hh (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem upperLower_good_backward (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) {ω : Config 1}
    {n t w Q C H η ε g b₀ b D K : ℝ} (hn : 0 < n) (hw : 0 < w) (hQ : 0 < Q)
    (hH : 0 ≤ H) (hη : 0 < η) (hε : 0 ≤ ε) (hg : 0 < g) (ht : |t| ≤ 1) (hwC : w ≤ C * n)
    (hK : (C + 2) * H ≤ K) (hsmall : ε * ((C + 2) * H) ≤ g * η)
    (hsmallQ : Q * (H + D) ≤ g * η * n)
    (hb₀ : ∀ s : ℝ, slopeCost μ t + b₀ * (s - t) ≤ slopeCost μ s)
    (hζ : g ≤ slopeCost μ t - t * b₀) (hb : |b - b₀| ≤ Q / w)
    (hgood : ω ∉ {ω | ∃ p z : Vertex 1, ‖point p‖ ≤ K * n ∧ ‖point z‖ ≤ K * n ∧
        η * n ≤ ‖point z - point p‖ ∧
        (passageTime ω p z : ℝ) < μ.val (point z - point p) - ε * ‖point z - point p‖})
    {p z : Vertex 1}
    (hp : max |scCoordR n p| |scCoordY t w p| ≤ H)
    (hz : max |scCoordR n z| |scCoordY t w z| ≤ H)
    (hd : max |scCoordR n (z - p)| |scCoordY t w (z - p)| ≤ H)
    (hr : scCoordR n (z - p) ≤ -η) :
    D ≤ ((passageTime ω p z : ℝ) - scLinear μ t b (z - p)) / Q := by
  have hnK := mul_le_mul_of_nonneg_right hK hn.le
  have hpK := (upperLower_norm_le_chart C H hn hw hwC hH ht hp).trans hnK
  have hzK := (upperLower_norm_le_chart C H hn hw hwC hH ht hz).trans hnK
  have hdK := upperLower_norm_le_chart C H hn hw hwC hH ht hd
  rw [CurvatureVariance.Infra.FPP.point_sub] at hdK
  have hsep : η * n ≤ ‖point z - point p‖ := by
    have hh := (div_le_iff₀ hn).mp hr
    have hfst := stripCompare_abs_fst_le_norm (point z - point p)
    rw [← CurvatureVariance.Infra.FPP.point_sub] at hfst
    change |((z - p).1 : ℝ)| ≤ _ at hfst
    rw [CurvatureVariance.Infra.FPP.point_sub] at hfst
    exact (show η * n ≤ -((z - p).1 : ℝ) by linarith only [hh]).trans
      ((neg_le_abs _).trans hfst)
  have hlo : μ.val (point z - point p) - ε * ‖point z - point p‖ ≤ (passageTime ω p z : ℝ) :=
    le_of_not_gt (fun h => hgood ⟨p, z, hpK, hzK, hsep, h⟩)
  have hgap := upperLower_reflected_gap F P hP μ hμ hn hw hg hη.le hb₀ hζ hb hr
    (hr.trans_lt (neg_neg_of_pos hη)) ((le_max_right _ _).trans hd)
  rw [CurvatureVariance.Infra.FPP.point_sub] at hgap
  apply (le_div_iff₀ hQ).2
  nlinarith only [hgap, hlo, hsmallQ, mul_le_mul_of_nonneg_left hdK hε,
    mul_le_mul_of_nonneg_right hsmall hn.le]

end FPPCurvature
