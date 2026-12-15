/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.RegPredictable.Variance
public import Mathlib.Probability.Moments.Covariance
import LeanPool.FPPFluctuations.Lattice.RegPredictable.Resampling
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! # The predictable variance test

The centered edge sum has a variance bound across the middle columns and a
positive covariance contribution from the selected path's heavy edges
(regularity.tex, lines 475–503).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open CurvatureVariance.Infra.EfronStein
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem reg_integral_heavy_edge_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    {u z : Vertex 1} (v a : ℝ≥0) (hav : a < v) (δ : ℝ) (hδ : δ ≤ (v : ℝ) - a)
    (γ : Config 1 → (latticeGraph 1).Walk u z) (hγ : ∀ w, MeasurableSet {ω | γ ω = w})
    (hpath : ∀ᵐ ω ∂P, (γ ω).IsPath ∧ walkCost ω (γ ω) = passageTime ω u z)
    (hT : Integrable (fun ω => (passageTime ω u z : ℝ)) P)
    (i : ℤ) (e : Edge 1) (he : e ∉ regPastEdges i)
    (p : Config 1 → ℝ) (hp : StronglyMeasurable[regPast i] p)
    (hb : ∀ᵐ ω ∂P, 0 ≤ p ω ∧ p ω ≤ 1) :
    (δ * F.real (Iic a) / 2) *
      (∫ ω, p ω * (regHeavyEvent γ v e).indicator (fun _ => (1 : ℝ)) ω ∂P) ≤
      ∫ ω, ((passageTime ω u z : ℝ) * p ω) * regCenteredWeight F v e ω ∂P := by
  let T : Config 1 → ℝ := fun ω => passageTime ω u z
  let X : Config 1 → ℝ := fun ω => T ω * p ω
  let U := fun q : Config 1 × Config 1 => resample ({e}ᶜ : Set (Edge 1)) q.1 q.2
  let B := regCenteredWeight F v e
  let D := fun q : Config 1 × Config 1 => (X q.1 - X (U q)) * (B q.1 - B q.2)
  let A := regHeavyEvent γ v e
  let C := (fun ξ : Config 1 => ξ e) ⁻¹' Iic a
  let M := P.prod P
  have hm := (hp.mono (regPast_le i)).aestronglyMeasurable (μ := P)
  have hnorm : ∀ᵐ ω ∂P, ‖p ω‖ ≤ 1 := by
    filter_upwards [hb] with ω hw
    rw [Real.norm_of_nonneg hw.1]
    exact hw.2
  have hX : Integrable X P := reg_integrable_mul_of_norm_le hT hm hnorm
  have hpI : Integrable p P := (integrable_const (1 : ℝ)).mono' hm hnorm
  have hpU (q : Config 1 × Config 1) : p (U q) = p q.1 := by
    refine reg_past_measurable_congr hp.measurable fun f hf => ?_
    exact reg_resample_other (e := e) (f := f) (fun h => he (h ▸ hf)) q.1 q.2
  have hD : Integrable D M ∧ (∫ q, D q ∂M) = 2 * ∫ ω, X ω * B ω ∂P :=
    reg_integral_resampled_diff F P hP v e X hX
  have hA : MeasurableSet A := reg_measurableSet_heavyEvent γ hγ v e
  have hC : MeasurableSet C := (measurable_pi_apply e) measurableSet_Iic
  let L : Config 1 × Config 1 → ℝ :=
    fun q => (δ * A.indicator p q.1) * C.indicator (fun _ => (1 : ℝ)) q.2
  have hL : Integrable L M :=
    ((hpI.indicator hA).const_mul δ).mul_prod ((integrable_const (1 : ℝ)).indicator hC)
  have hlower : L ≤ᵐ[M] D := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hpath,
      Measure.quasiMeasurePreserving_fst.ae hb] with q hq hpos
    have hDform : D q = p q.1 * ((T q.1 - T (U q)) * (B q.1 - B q.2)) := by
      dsimp only [D, X]
      rw [hpU]
      ring
    rw [hDform]
    by_cases hqa : q.1 ∈ A
    · by_cases hqc : q.2 ∈ C
      · have hv : v ≤ q.1 e := hqa.2
        have ha : q.2 e ≤ a := hqc
        have hv' : ¬ v ≤ q.2 e := not_le.mpr (ha.trans_lt hav)
        have hB : B q.1 - B q.2 = 1 := by simp [B, regCenteredWeight, hv, hv']
        have hdrop := reg_passageTime_drop (ξ := q.2) hq.1 hq.2 hqa.1
        have hgap : δ ≤ (q.1 e : ℝ) - q.2 e :=
          hδ.trans (sub_le_sub (NNReal.coe_le_coe.mpr hv) (NNReal.coe_le_coe.mpr ha))
        have h := mul_le_mul_of_nonneg_left (hgap.trans hdrop) hpos.1
        simpa only [L, indicator_of_mem hqa, indicator_of_mem hqc, mul_one, hB, mul_comm δ] using h
      · simp only [L, indicator_of_notMem hqc, mul_zero]
        exact mul_nonneg hpos.1 (reg_passageTime_centered_diff_nonneg F v u z e q.1 q.2)
    · simp only [L, indicator_of_notMem hqa, mul_zero, zero_mul]
      exact mul_nonneg hpos.1 (reg_passageTime_centered_diff_nonneg F v u z e q.1 q.2)
  have hmass : (∫ q, L q ∂M) =
      δ * (∫ ω, p ω * A.indicator (fun _ => (1 : ℝ)) ω ∂P) * F.real (Iic a) := by
    change (∫ q, (δ * A.indicator p q.1) * C.indicator (fun _ => (1 : ℝ)) q.2 ∂M) = _
    have hcoord : P C = F (Iic a) := by
      change P ((fun ξ : Config 1 => ξ e) ⁻¹' Iic a) = F (Iic a)
      rw [← (hP.2 e).map_eq, Measure.map_apply (measurable_pi_apply e) measurableSet_Iic]
    have hmul : A.indicator p = fun ω => p ω * A.indicator (fun _ => (1 : ℝ)) ω := by
      funext ω
      by_cases hw : ω ∈ A <;> simp [hw]
    calc
      _ = (∫ ω, δ * A.indicator p ω ∂P) * ∫ ξ, C.indicator (fun _ => (1 : ℝ)) ξ ∂P :=
        integral_prod_mul (fun ω => δ * A.indicator p ω) (C.indicator (fun _ => (1 : ℝ)))
      _ = _ := by
        rw [integral_const_mul, hmul, integral_indicator hC, setIntegral_const,
          smul_eq_mul, mul_one, measureReal_def, hcoord]
        rfl
  have h := integral_mono_ae hL hD.1 hlower
  rw [hmass, hD.2] at h
  linarith only [h]

theorem reg_covariance_variance_test_ge_of_minWeight_lt (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (_hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (v : ℝ≥0) (hv : minWeight F < v) :
    ∃ c : ℝ, 0 < c ∧ ∀ (η t : ℝ) (n b : ℕ) (i : ℤ),
      ∀ (γ : Config 1 → (latticeGraph 1).Walk 0 (regTarget n t)),
      (∀ w, MeasurableSet {ω | γ ω = w}) →
      (∀ᵐ ω ∂P, (γ ω).IsPath ∧ walkCost ω (γ ω) = passageTime ω 0 (regTarget n t)) →
        c * (∑ y ∈ regHeights μ η n t i,
           ∫ ω, regPosterior P γ i y ω * (regHeavyIn v i y b ω (γ ω) : ℝ) ∂P) ≤
          covariance (fun ω => (passageTime ω 0 (regTarget n t) : ℝ))
            (regVarianceTest F P μ η t v n b γ i) P := by
  classical
  let a : ℝ≥0 := (v + minWeight F) / 2
  let δ : ℝ := ((v : ℝ) - minWeight F) / 2
  let c := δ * F.real (Iic a) / 2
  have ha : (a : ℝ) = ((v : ℝ) + minWeight F) / 2 := by simp [a]
  have hv' := NNReal.coe_lt_coe.mpr hv
  have hmin : minWeight F < a := NNReal.coe_lt_coe.mp (by linarith only [ha, hv'])
  have hav : a < v := NNReal.coe_lt_coe.mp (by linarith only [ha, hv'])
  have hδ : δ ≤ (v : ℝ) - a := by dsimp only [δ]; linarith only [ha]
  have hδpos : 0 < δ := half_pos (sub_pos.mpr hv')
  have hc : 0 < c := half_pos (mul_pos hδpos (reg_measure_Iic_pos_of_minWeight_lt F hmin))
  refine ⟨c, hc, ?_⟩
  intro η t n b i γ hγ hpath
  let Y := regHeights μ η n t i
  let T : Config 1 → ℝ := fun ω => passageTime ω 0 (regTarget n t)
  let V := regVarianceTest F P μ η t v n b γ i
  let p := regPosterior P γ i
  let H := fun e => (regHeavyEvent γ v e).indicator (fun _ => (1 : ℝ))
  let B := regCenteredWeight F v
  have hT : Integrable T P := integrable_passageTime_of_exp F hexp P hP _ _
  have hV : Integrable V P := reg_integrable_varianceTest F P μ η t v n b γ hγ i
  have hV0 : (∫ ω, V ω ∂P) = 0 := by
    rw [← integral_condExp (regPast_le i) (f := V),
      integral_congr_ae (reg_condExp_varianceTest F P hP μ η t v n b γ hγ i), integral_zero]
  have hp (y : ℤ) : Integrable (p y) P := integrable_condExp
  have hpT (y : ℤ) : Integrable (fun ω => T ω * p y ω) P :=
    reg_integrable_mul_of_norm_le hT (hp y).aestronglyMeasurable
      (reg_ae_norm_posterior_le P γ hγ i y)
  have hB (y : ℤ) (e : Edge 1) : Integrable (fun ω => (T ω * p y ω) * B e ω) P :=
    reg_integrable_mul_of_norm_le (hpT y) (reg_measurable_centeredWeight F v e).aestronglyMeasurable
      (ae_of_all _ (reg_norm_centeredWeight_le F v e))
  have hH (y : ℤ) (e : Edge 1) : Integrable (fun ω => p y ω * H e ω) P := by
    have heq : (fun ω => p y ω * H e ω) = (regHeavyEvent γ v e).indicator (p y) := by
      funext ω
      by_cases hw : ω ∈ regHeavyEvent γ v e <;> simp [H, hw]
    rw [heq]
    exact (hp y).indicator (reg_measurableSet_heavyEvent γ hγ v e)
  have heq (y : ℤ) : (∫ ω, p y ω * (regHeavyIn v i y b ω (γ ω) : ℝ) ∂P) =
      ∑ e ∈ regVarianceFinset i y b, ∫ ω, p y ω * H e ω ∂P := by
    rw [← integral_finsetSum _ (fun e _ => hH y e)]
    apply integral_congr_ae
    filter_upwards [hpath] with ω hw
    rw [reg_heavyIn_eq_sum_indicator γ v i y b ω hw.1, Finset.mul_sum]
  have hcov : covariance T V P = ∑ y ∈ Y, ∑ e ∈ regVarianceFinset i y b,
      ∫ ω, (T ω * p y ω) * B e ω ∂P := by
    have hTV : Integrable (fun ω => T ω * V ω) P :=
      reg_integrable_mul_of_norm_le hT hV.aestronglyMeasurable
        (reg_ae_norm_varianceTest_le F P μ η t v n b γ hγ i)
    rw [covariance, hV0]
    simp only [sub_zero, sub_mul]
    rw [integral_sub hTV (hV.const_mul _), integral_const_mul, hV0, mul_zero, sub_zero]
    have hinner (y : ℤ) := integral_finsetSum (regVarianceFinset i y b) (fun e _ => hB y e)
    simp_rw [← hinner]
    rw [← integral_finsetSum Y (fun y _ => integrable_finsetSum _ (fun e _ => hB y e))]
    apply integral_congr_ae
    exact ae_of_all _ fun ω => by
      dsimp only [V]
      rw [reg_varianceTest_eq_sum F P μ η t v n b γ i]
      simp only [Y, Finset.mul_sum, mul_assoc, p, B]
  change c * (∑ y ∈ Y, ∫ ω, p y ω * (regHeavyIn v i y b ω (γ ω) : ℝ) ∂P) ≤ covariance T V P
  simp_rw [heq, hcov, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun e he => ?_
  have hne : e ∉ regPastEdges i :=
    fun h => Set.disjoint_left.mp (regVarianceEdges_disjoint_past i y b)
      (reg_mem_varianceFinset.mp he) h
  exact reg_integral_heavy_edge_le F P hP v a hav δ hδ γ hγ hpath hT i e hne (p y)
    (regPosterior_properties P γ hγ i y).1 (regPosterior_properties P γ hγ i y).2.1

end FPPLattice
