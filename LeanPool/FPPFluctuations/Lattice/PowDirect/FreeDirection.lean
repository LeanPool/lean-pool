/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.PowDirect.FreeGeometry
import LeanPool.FPPFluctuations.Lattice.PowDirect.FreeLocalization
import LeanPool.FPPFluctuations.Lattice.ScRegular
import LeanPool.FPPFluctuations.Lattice.StripCompare.Boxes
import LeanPool.FPPFluctuations.Lattice.StripCompare.LocalTests
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPFluctuations.CurvatureVariance.Paper.Closing.MainExp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The free-geodesic direction estimate of regularity.tex, line 428. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

private theorem pow_direct_eventually_free_cutoff {C : ℝ} (hC : 1 ≤ C) (q : ℝ) :
    ∀ᶠ l : ℝ in atTop,
      let R := C * Real.log (2 + l) ^ (4 : ℝ)
      C ≤ R ∧ R ≤ l / 4 ∧ Real.exp (-Real.sqrt R) ≤ l ^ (-q) := by
  have hlog : Tendsto (fun l : ℝ => Real.log (2 + l)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
  have hsmall := (isLittleO_log_rpow_rpow_atTop 4 (show 0 < (1 : ℝ) by norm_num)).def
    (show 0 < 1 / (8 * C) by positivity)
  have hshift : Tendsto (fun l : ℝ => 2 + l) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  filter_upwards [hlog.eventually_ge_atTop (max 1 q), hshift.eventually hsmall,
    eventually_ge_atTop (2 : ℝ)] with l hlogl hsize hl
  let s := Real.log (2 + l)
  have hs : 1 ≤ s := (le_max_left _ _).trans hlogl
  have hq : q ≤ s := (le_max_right _ _).trans hlogl
  have hl₀ : 0 < l := by linarith only [hl]
  have hlogle : Real.log l ≤ s := Real.log_le_log hl₀ (by linarith)
  have hs₀ : 0 ≤ s := zero_le_one.trans hs
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  change C ≤ C * s ^ (4 : ℝ) ∧ C * s ^ (4 : ℝ) ≤ l / 4 ∧ _
  refine ⟨le_mul_of_one_le_right hC₀.le (Real.one_le_rpow hs (by norm_num)), ?_, ?_⟩
  · have hsize' : s ^ (4 : ℝ) ≤ (1 / (8 * C)) * (2 + l) := by
      simpa only [s, Real.rpow_one, Real.norm_of_nonneg (Real.rpow_nonneg hs₀ _),
        Real.norm_of_nonneg (by positivity : 0 ≤ 2 + l)] using hsize
    calc
      _ ≤ C * ((1 / (8 * C)) * (2 + l)) := mul_le_mul_of_nonneg_left hsize' hC₀.le
      _ = (2 + l) / 8 := by field_simp
      _ ≤ _ := by linarith only [hl]
  · have hsR : s ^ (2 : ℕ) ≤ Real.sqrt (C * s ^ (4 : ℝ)) := by
      rw [← Real.sqrt_sq (sq_nonneg s), ← pow_mul]
      apply Real.sqrt_le_sqrt
      norm_num
      rw [← Real.rpow_natCast]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hs₀ _) hC
    have hlogs : 0 ≤ Real.log l := Real.log_nonneg (by linarith only [hl])
    have hmul := mul_le_mul hq hlogle hlogs hs₀
    rw [Real.rpow_def_of_pos hl₀]
    exact Real.exp_le_exp.mpr (by nlinarith only [hmul, hsR])

private theorem pow_direct_one_le_norm_point {z : Vertex 1} (hz : z ≠ 0) : 1 ≤ ‖point z‖ :=
  CurvatureVariance.Paper.Closing.one_le_norm_point hz

private theorem pow_direct_measure_wrong_free_direction_le
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hW : AssumptionW 1 F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) (hC1 : IsC1HolderOnCircle μ (1 / 4))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧
      ∀ z : Vertex 1, z ≠ 0 →
      P {ω | ∃ γ : (latticeGraph 1).Walk 0 z, γ.IsPath ∧ walkCost ω γ = passageTime ω 0 z ∧
        ∃ i j : ℕ, i < j ∧ j ≤ γ.length ∧
          let d := point (γ.getVert j) - point (γ.getVert i)
          C * (Real.log (2 + ‖point z‖)) ^ (4 : ℝ) ≤ ‖d‖ ∧
          ε < ‖‖d‖⁻¹ • d - ‖point z‖⁻¹ • point z‖} ≤
        ENNReal.ofReal (Cq * ‖point z‖ ^ (-q)) := by
  obtain ⟨M, A, c, hM, hA, hc, hlen⟩ := pow_direct_measure_long_geodesic_le F hW
  obtain ⟨K, hK, hfit⟩ := measure_exists_abs_passageTime_sub_timeConstant_gt_of_mem_finset_le F hW
  let B := 2 * (M + 1)
  have hB : 1 ≤ B := by dsimp [B]; linarith only [hM]
  obtain ⟨C, hC, hdir⟩ := exists_pow_direct_free_chord_direction μ hS hC1 hK hB hε
  refine ⟨C, zero_lt_one.trans_le hC, fun q hq => ?_⟩
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((pow_direct_eventually_free_cutoff hC (q + 4)).and (pow_direct_eventually_exp_le_rpow hc q))
  let J := (2 * M + 3) ^ (4 : ℕ)
  let Cq := J + A + (max T 1) ^ q
  have hCq : 0 < Cq := by dsimp [Cq]; positivity
  refine ⟨Cq, hCq, ?_⟩
  intro z hz
  let l := ‖point z‖
  have hl₁ : 1 ≤ l := pow_direct_one_le_norm_point hz
  have hl : 0 < l := zero_lt_one.trans_le hl₁
  by_cases hlarge : T ≤ l
  · obtain ⟨⟨hR, hcut, htail⟩, hexp⟩ := hT l hlarge
    let R := C * Real.log (2 + l) ^ (4 : ℝ)
    let N := ⌈M * l⌉₊
    let S := stripCompareBox 0 N
    let H : Set (Config 1) := {ω | ∃ γ : (latticeGraph 1).Walk 0 z, γ.IsPath ∧
      walkCost ω γ = passageTime ω 0 z ∧ N ≤ γ.length}
    let E : Set (Config 1) := {ω | ∃ u ∈ S, ∃ v ∈ S,
      K * (max R ‖point v - point u‖) ^ (3 / 4 : ℝ) <
        |(passageTime ω u v : ℝ) - μ.val (point v - point u)|}
    have hN : (N : ℝ) ≤ (M + 1) * l := by
      have hh := Nat.ceil_lt_add_one (show 0 ≤ M * l by positivity)
      linarith only [hh.le, hl₁, add_mul M 1 l, one_mul l]
    have hJ : (S.card : ℝ) ^ (2 : ℕ) ≤ J * l ^ (4 : ℕ) := by
      have hcard : (S.card : ℝ) ≤ (2 * (N : ℝ) + 1) ^ (2 : ℕ) := by
        exact_mod_cast stripCompare_card_box_le (0 : Vertex 1) N
      have hh : 2 * (N : ℝ) + 1 ≤ (2 * M + 3) * l := by
        nlinarith only [hN, hl₁]
      calc
        _ ≤ ((2 * (N : ℝ) + 1) ^ (2 : ℕ)) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hcard _
        _ ≤ (((2 * M + 3) * l) ^ (2 : ℕ)) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hh _) _
        _ = _ := by rw [← pow_mul, mul_pow]
    have hE : P E ≤ ENNReal.ofReal (J * l ^ (-q)) := by
      refine (hfit P hP μ hμ R (hC.trans hR) S).trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ ≤ (J * l ^ (4 : ℕ)) * l ^ (-(q + 4)) :=
          mul_le_mul hJ htail (Real.exp_nonneg _) (by positivity)
        _ = _ := by
          rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hl]
          congr 2
          push_cast
          ring
    have hH : P H ≤ ENNReal.ofReal (A * l ^ (-q)) :=
      (hlen P hP z).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp hA.le))
    refine (measure_mono (t := H ∪ E) ?_).trans ((measure_union_le _ _).trans
      ((add_le_add hH hE).trans ?_))
    · rintro ω ⟨γ, hγ, hγcost, i, j, hij, hj, hd, hwrong⟩
      by_contra hbad
      rw [mem_union, not_or] at hbad
      have hshort : γ.length ≤ N := le_of_lt (lt_of_not_ge (fun hh => hbad.1 ⟨γ, hγ, hγcost, hh⟩))
      have hdist (u : Vertex 1) (hu : u ∈ γ.support) : ‖point u - point (0 : Vertex 1)‖ ≤ (N : ℝ) :=
        (norm_point_sub_le_length_of_mem γ hu).trans (by exact_mod_cast hshort)
      have hdia (u : Vertex 1) (hu : u ∈ γ.support) (v : Vertex 1) (hv : v ∈ γ.support) :
          ‖point v - point u‖ ≤ B * l := by
        have hh := norm_sub_le_norm_sub_add_norm_sub (point v) (point (0 : Vertex 1)) (point u)
        rw [norm_sub_rev (point (0 : Vertex 1)) (point u)] at hh
        dsimp only [B]
        linarith only [hh, hdist u hu, hdist v hv, hN]
      have htest (u : Vertex 1) (hu : u ∈ γ.support) (v : Vertex 1) (hv : v ∈ γ.support) :
          |(passageTime ω u v : ℝ) - μ.val (point v - point u)| ≤
            K * (max R ‖point v - point u‖) ^ (3 / 4 : ℝ) :=
        le_of_not_gt fun hh => hbad.2 ⟨u, stripCompare_mem_box (hdist u hu),
          v, stripCompare_mem_box (hdist v hv), hh⟩
      have hgood := hdir R hR ω γ (by rwa [point_zero, sub_zero])
        (by rwa [point_zero, sub_zero]) hγcost (by simpa only [point_zero, sub_zero] using hdia)
        htest i j hij.le hj hd
      rw [point_zero, sub_zero] at hgood
      exact hwrong.not_ge hgood
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hl.le _)
      dsimp only [Cq]
      linarith only [Real.rpow_nonneg (le_max_right T 1 |>.trans' zero_le_one) q]
  · have hpow : l ^ q ≤ Cq := by
      refine (Real.rpow_le_rpow hl.le ((lt_of_not_ge hlarge).le.trans (le_max_left T 1))
        hq.le).trans ?_
      dsimp only [Cq]
      exact le_add_of_nonneg_left (by positivity)
    have hone : 1 ≤ Cq * l ^ (-q) := by
      rw [Real.rpow_neg hl.le, ← div_eq_mul_inv]
      exact (one_le_div (Real.rpow_pos_of_pos hl q)).mpr hpow
    exact prob_le_one.trans (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hone)

/-- Every sufficiently long chord of any minimizing path has the direction of the full
displacement, outside an event of arbitrarily small polynomial probability. -/
theorem pow_measure_wrong_free_direction_le_of_atom_lt_half_of_inputs
    (h_scaleR_mul_envelopeB_pow_three_ge_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
        (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) →
        F {minWeight F} < 1 / 2 → ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
          IsIIDWeights P F → ∀ μ : PtNorm 1, IsTimeConstant P μ →
            ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 3 →
              ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 2 →
                c * n ≤ scaleR μ n t * envelopeB μ ρ 1 n t ^ 3)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ D C : ℝ, 0 < D ∧ 0 < C ∧ ∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧
      ∀ z : Vertex 1, z ≠ 0 →
      P {ω | ∃ γ : (latticeGraph 1).Walk 0 z, γ.IsPath ∧ walkCost ω γ = passageTime ω 0 z ∧
        ∃ i j : ℕ, i < j ∧ j ≤ γ.length ∧
          let d := point (γ.getVert j) - point (γ.getVert i)
          C * (Real.log (2 + ‖point z‖)) ^ D ≤ ‖d‖ ∧
          ε < ‖‖d‖⁻¹ • d - ‖point z‖⁻¹ • point z‖} ≤
        ENNReal.ofReal (Cq * ‖point z‖ ^ (-q)) := by
  have hW := assumptionW_of_atom_lt_half F hexp hatom
  have hS := strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ
  have hC1 : IsC1HolderOnCircle μ (1 / 4) := by
    simpa only [show (1 : ℝ) / 2 - 1 / 4 = 1 / 4 by norm_num] using
      isC1HolderOnCircle_of_atom_lt_half_of_inputs
      h_scaleR_mul_envelopeB_pow_three_ge_of_atom_lt_half
        F hexp hatom P hP μ hμ (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨C, hC, h⟩ := pow_direct_measure_wrong_free_direction_le F hW P hP μ hμ hS hC1 ε hε
  exact ⟨4, C, by norm_num, hC, h⟩

end FPPLattice
