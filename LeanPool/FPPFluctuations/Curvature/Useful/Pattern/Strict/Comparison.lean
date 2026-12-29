/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Space.Point
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Pt2
public import LeanPool.FPPFluctuations.Lattice.Classical.Bump
import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Percolation.Weights.Levels
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Curvature.Useful.Oriented.Basic.Threshold
import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.Half.Comparison
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPFluctuations.Lattice.Classical.BumpLaw
import LeanPool.FPPFluctuations.Lattice.Classical.BumpPassage
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.RegPaths

/-! # Strict time-constant comparisons for useful laws

The comparison for a positive minimum weight uses the mean heavy-edge count on a
measurably selected geodesic in the increased law (pl:275–286).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance CurvatureVariance.Infra.FPP
  FPPLattice
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

private theorem strict_exists_threshold (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (h : F {minWeight F} < 1) :
    ∃ v : ℝ≥0, minWeight F < v ∧ 0 < F (Ici v) := by
  let τ := minWeight F
  have hbelow : F (Iio τ) = 0 :=
    AhlbergHoffman.Strict.Percolation.measure_Iio_weightEssInf F
  have habove : 0 < F (Ioi τ) := by
    by_contra! hz
    have hnull := measure_union_null hbelow (le_antisymm hz bot_le)
    rw [Iio_union_Ioi, measure_compl (measurableSet_singleton _) (measure_ne_top _ _),
      measure_univ] at hnull
    exact (ne_of_gt (tsub_pos_of_lt h)) hnull
  let v (n : ℕ) : ℝ≥0 := τ + 1 / (n + 1)
  have hv (n : ℕ) : τ < v n := by
    dsimp [v]
    exact lt_add_of_pos_right _ (by positivity)
  have hcover : (⋃ n : ℕ, Ici (v n)) = Ioi τ := by
    ext x
    simp only [mem_iUnion, mem_Ici, mem_Ioi]
    refine ⟨fun ⟨n, hn⟩ => (hv n).trans_le hn, fun hx => ?_⟩
    have hx' : (0 : ℝ) < (x : ℝ) - τ := sub_pos.mpr (NNReal.coe_lt_coe.mpr hx)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx'
    refine ⟨n, NNReal.coe_le_coe.mp ?_⟩
    push_cast [v]
    exact (lt_sub_iff_add_lt'.mp hn).le
  obtain ⟨n, hn⟩ : ∃ n, 0 < F (Ici (v n)) := by
    by_contra! hzero
    exact habove.ne' (hcover ▸ measure_iUnion_null (fun n => le_antisymm (hzero n) bot_le))
  exact ⟨v n, hv n, hn⟩

private theorem strict_measurable_bumpWeight (v : ℝ≥0) : Measurable (bumpWeight v) :=
  measurable_id.add (Measurable.ite measurableSet_Ici measurable_const measurable_const)

private theorem strict_map_bumpWeight_Ici (F : Measure ℝ≥0) (v : ℝ≥0) :
    (F.map (bumpWeight v)) (Ici (v + 1)) = F (Ici v) := by
  rw [Measure.map_apply (strict_measurable_bumpWeight v) measurableSet_Ici]
  congr 1
  ext x
  change v + 1 ≤ bumpWeight v x ↔ v ≤ x
  by_cases hx : v ≤ x
  · simp only [bumpWeight, hx, ite_true, add_le_add_iff_right]
  · have hlt : x < v + 1 := (lt_of_not_ge hx).trans_le (le_add_of_nonneg_right zero_le)
    simp only [bumpWeight, hx, ite_false, add_zero, hlt.not_ge]

private theorem strict_measurable_heavyCount (v : ℝ≥0) {x y : Vertex 1}
    (γ : (latticeGraph 1).Walk x y) : Measurable fun ω => heavyCount v ω γ := by
  unfold heavyCount
  induction γ.darts with
  | nil => exact measurable_const
  | cons d ds ih =>
    let A : Set (Config 1) := {ω | v ≤ ω ⟨d.edge, d.edge_mem⟩}
    have hA : MeasurableSet A := measurableSet_le measurable_const (measurable_pi_apply _)
    have hcons : (fun ω : Config 1 =>
        ((d :: ds).filter fun t => decide (v ≤ ω ⟨t.edge, t.edge_mem⟩)).length) =
        A.piecewise
          (fun ω => ((ds.filter fun t => decide (v ≤ ω ⟨t.edge, t.edge_mem⟩)).length).succ)
          (fun ω => ((ds.filter fun t => decide (v ≤ ω ⟨t.edge, t.edge_mem⟩)).length)) := by
      funext ω
      by_cases hw : v ≤ ω ⟨d.edge, d.edge_mem⟩ <;> simp [A, Set.piecewise, hw]
    rw [hcons]
    exact (Measurable.of_discrete.comp ih).piecewise hA ih

private theorem strict_measurable_selectedHeavyCount (M : ℝ≥0) (z : Vertex 1) :
    Measurable (fun ω => (heavyCount M ω (regSelectedWalk 0 z ω) : ℝ≥0∞)) := by
  have hm : Measurable (fun ω => heavyCount M ω (regSelectedWalk 0 z ω)) := by
    apply measurable_to_countable'
    intro k
    have hset : {ω | heavyCount M ω (regSelectedWalk 0 z ω) = k} =
        ⋃ p : (latticeGraph 1).Walk 0 z,
          {ω | regSelectedWalk 0 z ω = p} ∩ {ω | heavyCount M ω p = k} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨p, hp, hk⟩ => hp ▸ hk⟩
    change MeasurableSet {ω | heavyCount M ω (regSelectedWalk 0 z ω) = k}
    rw [hset]
    exact MeasurableSet.iUnion fun p => (measurableSet_regSelectedWalk_eq p).inter
      (measurableSet_eq_fun (strict_measurable_heavyCount M p) measurable_const)
  exact (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ≥0∞))).comp hm

private theorem strict_integral_bump_sub_ge (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (v : ℝ≥0) (c C : ℝ)
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (z : Vertex 1)
    (hcount : ENNReal.ofReal (c * (l1Dist 0 z : ℝ) - C) ≤
      ∫⁻ ω, (heavyCount (v + 1) ω (regSelectedWalk 0 z ω) : ℝ≥0∞) ∂(P.map (bumpConfig v)))
    (hsel : ∀ᵐ ω ∂(P.map (bumpConfig v)),
      walkCost ω (regSelectedWalk 0 z ω) = passageTime ω 0 z) :
    c * (l1Dist 0 z : ℝ) - C ≤
      ∫ ω, ((passageTime (bumpConfig v ω) 0 z : ℝ) - passageTime ω 0 z) ∂P := by
  let D (ω : Config 1) : ℝ := (passageTime (bumpConfig v ω) 0 z : ℝ) - passageTime ω 0 z
  have hD : Integrable D P :=
    (integrable_passageTime_bumpConfig_of_exp F hW.1 P hP v 0 z).sub
      (integrable_passageTime_of_exp F hW.1 P hP 0 z)
  have hDnonneg (ω : Config 1) : 0 ≤ D ω :=
    sub_nonneg.mpr (NNReal.coe_le_coe.mpr (passageTime_le_passageTime_bumpConfig v ω 0 z))
  rw [lintegral_map (strict_measurable_selectedHeavyCount (v + 1) z)
    (measurable_bumpConfig v)] at hcount
  change _ ≤ ∫ ω, D ω ∂P
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hDnonneg)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hD (ae_of_all _ hDnonneg)]
  refine hcount.trans (lintegral_mono_ae ?_)
  filter_upwards [ae_of_ae_map (measurable_bumpConfig v).aemeasurable hsel] with ω hω
  let γ := regSelectedWalk 0 z (bumpConfig v ω)
  change walkCost (bumpConfig v ω) γ = passageTime (bumpConfig v ω) 0 z at hω
  have hle : (heavyCount v ω γ : ℝ) ≤ D ω := by
    have hcost : (passageTime ω 0 z : ℝ) ≤ walkCost ω γ :=
      NNReal.coe_le_coe.mpr (passageTime_le_walkCost ω γ)
    have hbump := walkCost_bumpConfig v ω γ
    rw [hω] at hbump
    dsimp [D]
    linarith only [hcost, hbump]
  simpa only [heavyCount_add_one_bumpConfig, ENNReal.ofReal_natCast, γ] using
    ENNReal.ofReal_le_ofReal hle

private theorem strict_norm_pt2_bounds (a b : ℝ) :
    (|a| + |b|) / 2 ≤ ‖pt2 a b‖ ∧ ‖pt2 a b‖ ≤ |a| + |b| := by
  rw [apGeom_pt2_norm]
  constructor
  · rw [Real.le_sqrt (by positivity) (by positivity)]
    nlinarith only [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|)]
  · rw [Real.sqrt_le_left (by positivity)]
    nlinarith only [sq_abs a, sq_abs b, mul_nonneg (abs_nonneg a) (abs_nonneg b)]

/-- `b:strict`, `b:strictest` (pl:275–282), given the CV-COUNT mean bound. -/
theorem exists_strictComparison_of_useful_of_inputs
    (h_exists_lintegral_heavyCount_geodesic_ge :
      ∀ (G : Measure ℝ≥0) [IsProbabilityMeasure G],
        (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) G) →
        0 < minWeight G → G {minWeight G} < ENNReal.ofReal orientedCriticalProb →
        ∀ (M : ℝ≥0), 0 < G (Ici M) →
          ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
            IsIIDWeights P G → ∀ z : Vertex 1, ∀ γ : Config 1 → (latticeGraph 1).Walk 0 z,
              (∀ p, MeasurableSet {ω | γ ω = p}) →
              (∀ᵐ ω ∂P, walkCost ω (γ ω) = passageTime ω 0 z) →
              ENNReal.ofReal (c * (l1Dist 0 z : ℝ) - C) ≤
                ∫⁻ ω, (heavyCount M ω (γ ω) : ℝ≥0∞) ∂P)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F) :
    ∃ v : ℝ≥0, minWeight F < v ∧ 0 < F (Ici v) ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
        ∀ μ μp : PtNorm 1, IsTimeConstant P μ → IsTimeConstant (P.map (bumpConfig v)) μp →
          ∀ a b : ℝ, μ.val (pt2 a b) + c * ‖pt2 a b‖ ≤ μp.val (pt2 a b) ∧
            (minWeight F : ℝ) * (|a| + |b|) + c * ‖pt2 a b‖ ≤ μ.val (pt2 a b) := by
  by_cases hatom : F {minWeight F} < 1 / 2
  · exact exists_strictComparison_of_atom_lt_half_planar F hU.exp_moment hatom
  have hpos : 0 < minWeight F := pos_iff_ne_zero.mpr fun hzero =>
    hatom (by simpa only [hzero] using hU.atom_zero hzero)
  have hlt : F {minWeight F} < 1 :=
    (hU.atom_min hpos).trans_le (by simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_le_ofReal orientedCriticalProb_le_one))
  obtain ⟨v, hv, hmass⟩ := strict_exists_threshold F hlt
  let G := F.map (bumpWeight v)
  have hmin : minWeight G = minWeight F := minWeight_map_bumpWeight F v hv
  have huse : G {minWeight G} < ENNReal.ofReal orientedCriticalProb := by
    rw [hmin, map_bumpWeight_apply_singleton_minWeight F v hv]
    exact hU.atom_min hpos
  have hW := hU.assumptionW
  have hWG : AssumptionW 1 G := assumptionW_map_bumpWeight hW v
  obtain ⟨c, C, hc, _, hcount⟩ := h_exists_lintegral_heavyCount_geodesic_ge G hWG.1
    (hmin.symm ▸ hpos) huse (v + 1) ((strict_map_bumpWeight_Ici F v).symm ▸ hmass)
  have hmean (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
      (z : Vertex 1) :
      c * (l1Dist 0 z : ℝ) - C ≤
        ∫ ω, ((passageTime (bumpConfig v ω) 0 z : ℝ) - passageTime ω 0 z) ∂P := by
    let Q := P.map (bumpConfig v)
    have hQ : IsIIDWeights Q G := isIIDWeights_map_bumpConfig hP v
    have hsel : ∀ᵐ ω ∂Q, walkCost ω (regSelectedWalk 0 z ω) = passageTime ω 0 z := by
      filter_upwards [CurvatureVariance.Infra.Geodesics.ae_exists_isPath_walkCost_eq_passageTime
        le_rfl G hWG.2 Q hQ] with ω hω
      exact (regSelectedWalk_spec (hω 0 z)).2.1
    exact strict_integral_bump_sub_ge F hW v c C P hP z
      (hcount Q hQ z (regSelectedWalk 0 z) measurableSet_regSelectedWalk_eq hsel) hsel
  let d : ℝ := (v : ℝ) - minWeight F
  have hd : 0 < d := sub_pos.mpr (NNReal.coe_lt_coe.mpr hv)
  refine ⟨v, hv, hmass, min c (d * c), lt_min hc (mul_pos hd hc), ?_⟩
  intro P _ hP μ μp hμ hμp a b
  have hcmp := timeConstant_add_le_bump_of_integral F hW v c C hmean P hP μ μp hμ hμp a b
  have hgap := bump_sub_mul_le_timeConstant_sub_minWeight F hW v hv.le P hP μ μp hμ hμp a b
  have hnorm := (strict_norm_pt2_bounds a b).2
  have hcmp' : c * ‖pt2 a b‖ ≤ μp.val (pt2 a b) - μ.val (pt2 a b) :=
    (mul_le_mul_of_nonneg_left hnorm hc.le).trans (le_sub_iff_add_le'.mpr hcmp)
  constructor
  · exact le_sub_iff_add_le'.mp
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans hcmp')
  · apply le_sub_iff_add_le'.mp
    calc
      _ ≤ (d * c) * ‖pt2 a b‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ = d * (c * ‖pt2 a b‖) := mul_assoc _ _ _
      _ ≤ d * (μp.val (pt2 a b) - μ.val (pt2 a b)) := mul_le_mul_of_nonneg_left hcmp' hd.le
      _ ≤ _ := hgap

/-- The second inequality of `b:strictest` in the lattice gap form. -/
theorem exists_gap_of_useful_of_inputs
    (h_exists_lintegral_heavyCount_geodesic_ge :
      ∀ (G : Measure ℝ≥0) [IsProbabilityMeasure G],
        (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) G) →
        0 < minWeight G → G {minWeight G} < ENNReal.ofReal orientedCriticalProb →
        ∀ (M : ℝ≥0), 0 < G (Ici M) →
          ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
            IsIIDWeights P G → ∀ z : Vertex 1, ∀ γ : Config 1 → (latticeGraph 1).Walk 0 z,
              (∀ p, MeasurableSet {ω | γ ω = p}) →
              (∀ᵐ ω ∂P, walkCost ω (γ ω) = passageTime ω 0 z) →
              ENNReal.ofReal (c * (l1Dist 0 z : ℝ) - C) ≤
                ∫⁻ ω, (heavyCount M ω (γ ω) : ℝ≥0∞) ∂P)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F) :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ a b : ℝ,
        ((minWeight F : ℝ) + c) * (|a| + |b|) ≤ μ.val (pt2 a b) := by
  obtain ⟨v, _, _, c, hc, hcmp⟩ :=
    exists_strictComparison_of_useful_of_inputs h_exists_lintegral_heavyCount_geodesic_ge F hU
  refine ⟨c / 2, by positivity, ?_⟩
  intro P _ hP μ hμ a b
  obtain ⟨μp, hμp⟩ := exists_isTimeConstant_map_bumpConfig F hU.assumptionW P hP v
  have hn := mul_le_mul_of_nonneg_left (strict_norm_pt2_bounds a b).1 hc.le
  rw [add_mul, div_mul_eq_mul_div, mul_div_assoc]
  exact (add_le_add_right hn _).trans (hcmp P hP μ μp hμ hμp a b).2

/-- The time constant is strictly above the minimum-weight cost at every slope. -/
theorem minWeight_mul_lt_timeConstant_pt2_of_useful_of_inputs
    (h_exists_lintegral_heavyCount_geodesic_ge :
      ∀ (G : Measure ℝ≥0) [IsProbabilityMeasure G],
        (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) G) →
        0 < minWeight G → G {minWeight G} < ENNReal.ofReal orientedCriticalProb →
        ∀ (M : ℝ≥0), 0 < G (Ici M) →
          ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
            IsIIDWeights P G → ∀ z : Vertex 1, ∀ γ : Config 1 → (latticeGraph 1).Walk 0 z,
              (∀ p, MeasurableSet {ω | γ ω = p}) →
              (∀ᵐ ω ∂P, walkCost ω (γ ω) = passageTime ω 0 z) →
              ENNReal.ofReal (c * (l1Dist 0 z : ℝ) - C) ≤
                ∫⁻ ω, (heavyCount M ω (γ ω) : ℝ≥0∞) ∂P)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) :
    (minWeight F : ℝ) * (1 + |t₀|) < μ.val (pt2 1 t₀) := by
  obtain ⟨c, hc, hgap⟩ := exists_gap_of_useful_of_inputs h_exists_lintegral_heavyCount_geodesic_ge
    F hU
  have h := hgap P hP μ hμ 1 t₀
  rw [abs_one] at h
  exact (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ hc) (by positivity)).trans_le h

end FPPCurvature
