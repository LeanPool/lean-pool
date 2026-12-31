/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorFill.Interior
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.CorChart.Rectangle
import LeanPool.FPPFluctuations.Lattice.CorChart.Tube
import LeanPool.FPPFluctuations.Lattice.LocTest.FreeTest
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Inputs.AeExistsIsPathWalkCostEqPassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Pairwise upper-tail tests for connectors and short confined free paths. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

theorem corFill_measure_not_connector_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
      ∀ {k N : ℤ} {p x y : Vertex 1} {r m : ℕ}, |k| ≤ 1 → 2 ≤ N →
        1 ≤ r → 1 ≤ m → corInStrip k 0 N p →
        x ∈ corBox k p r → y ∈ corBox k p r →
        corInStrip k 0 N x → corInStrip k 0 N y →
        |corColumn k y - corColumn k x| ≤ m → |y.2 0 - x.2 0| ≤ m →
        P (corCheapPath (corFillEdges k N p r) x y (B * m))ᶜ ≤
          ENNReal.ofReal (B * Real.exp (-(c * m))) := by
  obtain ⟨B, c, hB, hc, hfixed⟩ := measure_walkCost_gt_le F hexp
  refine ⟨5 * B + 1, c, by positivity, hc, ?_⟩
  intro k N p x y r m hk hN hr hm hp hx hy hxs hys hl hj
  obtain ⟨γ, hγ, hγin, hγlen⟩ := exists_corWalkIn_box_isPath hk
    (by omega : 0 + 2 ≤ N) hr hp hx hy hxs hys
  have hlen : (γ.length : ℝ) ≤ 5 * m := by
    rw [abs_sub_comm] at hl hj
    exact_mod_cast (show (γ.length : ℤ) ≤ 5 * (m : ℤ) by omega)
  have hsub : (corCheapPath (corFillEdges k N p r) x y ((5 * B + 1) * m))ᶜ ⊆
      {ω | B * γ.length + m < (walkCost ω γ : ℝ)} := by
    intro ω hω
    change B * γ.length + m < (walkCost ω γ : ℝ)
    by_contra! h
    apply hω
    exact ⟨γ, hγ, hγin, by nlinarith only [h, mul_le_mul_of_nonneg_left hlen hB.le]⟩
  refine (measure_mono hsub).trans ((hfixed P hP γ hγ.isTrail m (Nat.cast_nonneg _)).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg _)) hc.le)))
    (Real.exp_nonneg _) (by positivity)

theorem corFill_measure_not_short_path_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ a B c : ℝ, 0 < a ∧ 0 < B ∧ 0 < c ∧
      ∀ {k N : ℤ} {p x y : Vertex 1} {r m : ℕ} {v δ d : ℝ},
        |k| ≤ 1 → corFillInterior k N p r m x → 1 ≤ m → 1 ≤ v → 0 ≤ d →
        ‖point y - point x‖ ≤ d → B * d + δ ≤ a * m →
        B * (Real.sqrt (d * v) + v + (1 + d) ^ (3 / 4 : ℝ)) ≤ δ →
        P (corCheapPath (corFillEdges k N p r) x y (μ.val (point (y - x)) + δ))ᶜ ≤
          ENNReal.ofReal (Real.exp (-v)) + ENNReal.ofReal (B * Real.exp (-(c * m))) := by
  have hW := (⟨hexp, hzero⟩ : AssumptionW 1 F)
  obtain ⟨a, c, K, ha, hc, hK, hkesten⟩ :=
    measure_exists_isPath_walkCost_le_mul_length_le F hW.2
  obtain ⟨A, hA, hconc⟩ := measure_abs_passageTime_sub_integral_gt_le F hW
  obtain ⟨M, hM, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F hW
  obtain ⟨D, hD, hnorm⟩ := locTest_timeConstant_le F hW
  let B := max K (max A (max (8 * M) D))
  have hBK : K ≤ B := le_max_left _ _
  have hBA : A ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBM : 8 * M ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hBD : D ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hB := hK.trans_le hBK
  refine ⟨a, B, c, ha, hB, hc, ?_⟩
  intro k N p x y r m v δ d hk hx hm hv hd hdist hcost hthreshold
  have hv₀ : 0 ≤ v := by linarith
  have hδ : 0 ≤ δ := (by positivity : 0 ≤ B * (Real.sqrt (d * v) + v +
    (1 + d) ^ (3 / 4 : ℝ))).trans hthreshold
  by_cases hxy : x = y
  · subst y
    have hgood : corCheapPath (corFillEdges k N p r) x x (μ.val (point (x - x)) + δ) = univ := by
      ext ω
      refine ⟨fun _ => mem_univ _, fun _ => ⟨.nil, SimpleGraph.Walk.IsPath.nil, corWalkIn.nil
        (corFillEdges k N p r) x, ?_⟩⟩
      change (0 : ℝ) ≤ μ.val (point (x - x)) + δ
      simpa only [sub_self, point_zero, map_zero, zero_add] using hδ
    rw [hgood, compl_univ, measure_empty]
    exact bot_le
  let n₀ := ‖point y - point x‖
  let T := μ.val (point (y - x)) + δ
  let E := {ω | T < (passageTime ω x y : ℝ)}
  let G := {ω | ∃ (z : Vertex 1) (γ : (latticeGraph 1).Walk x z), γ.IsPath ∧
    m ≤ γ.length ∧ (walkCost ω γ : ℝ) ≤ a * γ.length}
  have hlog : Real.log (2 + n₀) ≤ 8 * (1 + d) ^ (1 / 4 : ℝ) := by
    have h₁ : 2 + n₀ ≤ 2 * (1 + d) := by linarith
    have h₂ : (2 * (1 + d)) ^ (1 / 4 : ℝ) ≤ 2 * (1 + d) ^ (1 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by linarith)]
      gcongr
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 1)
    have h₃ := (Real.rpow_le_rpow (by positivity : 0 ≤ 2 + n₀) h₁
      (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans h₂
    have h₄ := Real.log_le_rpow_div (x := 2 + n₀) (ε := 1 / 4) (by positivity) (by norm_num)
    linarith
  have hroot : Real.sqrt n₀ ≤ (1 + d) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (by linarith)
  have hmeanerr : (∫ ω, (passageTime ω x y : ℝ) ∂P) ≤
      μ.val (point (y - x)) + B * (1 + d) ^ (3 / 4 : ℝ) := by
    have hterm := mul_le_mul hroot hlog
      (Real.log_nonneg (by linarith [norm_nonneg (point y - point x)])) (by positivity)
    rw [mul_left_comm, ← Real.rpow_add (by linarith : 0 < 1 + d),
      show (1 / 2 + 1 / 4 : ℝ) = 3 / 4 by norm_num] at hterm
    have h := (hmean P hP μ hμ x y hxy).2
    change _ ≤ μ.val (point y - point x) + M * Real.sqrt n₀ * Real.log (2 + n₀) at h
    rw [← point_sub y x, mul_assoc] at h
    have h₁ := mul_le_mul_of_nonneg_left hterm hM.le
    have h₂ := mul_le_mul_of_nonneg_right hBM (Real.rpow_nonneg (by linarith : 0 ≤ 1 + d) (3 / 4))
    nlinarith only [h, h₁, h₂]
  have hE : P E ≤ ENNReal.ofReal (Real.exp (-v)) := by
    refine (measure_mono ?_).trans (hconc P hP x y hxy v hv)
    intro ω hω
    have hroot' := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hdist hv₀)
    have hcoef := mul_le_mul hBA (add_le_add_right hroot' v) (by positivity) hB.le
    change μ.val (point (y - x)) + δ < (passageTime ω x y : ℝ) at hω
    change A * (Real.sqrt (n₀ * v) + v) <
      |(passageTime ω x y : ℝ) - ∫ ω', (passageTime ω' x y : ℝ) ∂P|
    have habs := le_abs_self ((passageTime ω x y : ℝ) - ∫ ω', (passageTime ω' x y : ℝ) ∂P)
    nlinarith only [hcoef, hthreshold, hmeanerr, hω, habs]
  have hG : P G ≤ ENNReal.ofReal (B * Real.exp (-(c * m))) :=
    (hkesten P hP x m).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hBK (Real.exp_nonneg _)))
  have hsub : ∀ᵐ ω ∂P, ω ∈ (corCheapPath (corFillEdges k N p r) x y T)ᶜ → ω ∈ E ∪ G := by
    filter_upwards [ae_exists_isPath_walkCost_eq_passageTime le_rfl F hW.2 P hP] with ω hgeo hbad
    by_contra hgood
    have hnot : ω ∉ E ∧ ω ∉ G := by simpa only [mem_union, not_or] using hgood
    obtain ⟨γ, hγ, hγcost⟩ := hgeo x y
    have hω : (walkCost ω γ : ℝ) ≤ T := by
      rw [hγcost]
      exact le_of_not_gt hnot.1
    have hT : T ≤ a * m := by
      have hμd := (hnorm P hP μ hμ x y).trans
        (mul_le_mul hBD hdist (norm_nonneg _) hB.le)
      rw [← point_sub] at hμd
      dsimp only [T]
      linarith
    have hlen : γ.length < m := by
      by_contra! hlen
      apply hnot.2
      exact ⟨y, γ, hγ, hlen, hω.trans (hT.trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hlen) ha.le))⟩
    exact hbad ⟨γ, hγ, corWalkIn_fill_of_length_lt hk hx γ hlen, hω⟩
  exact (measure_mono_ae hsub).trans ((measure_union_le _ _).trans (add_le_add hE hG))

end FPPLattice
