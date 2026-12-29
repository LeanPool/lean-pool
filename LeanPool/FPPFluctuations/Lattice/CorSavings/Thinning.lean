/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorSavings.Cover
public import LeanPool.FPPFluctuations.Lattice.CorThin
public import LeanPool.FPPFluctuations.Lattice.CorRate.Events
import LeanPool.FPPFluctuations.Lattice.CorSavings.Trials
import LeanPool.FPPFluctuations.Lattice.Classical.BumpLaw
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.ConcentrationRestricted
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Conditional savings on distinct heavy edges of a covered path. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem corSavings_fresh_joint (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) (α : Icc (0 : ℝ≥0) 1) :
    (P.prod (Measure.infinitePi (fun _ : Edge 1 => corThinSelector α))).map
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ≥0 Bool (Edge 1)).symm =
      Measure.infinitePi (fun _ : Edge 1 => F.prod (corThinSelector α)) := by
  rw [IsIIDWeights.eq_infinitePi hP]
  let zip := (MeasurableEquiv.arrowProdEquivProdArrow ℝ≥0 Bool (Edge 1)).symm
  refine (Measure.isProjectiveLimit_infinitePi (fun _ : Edge 1 =>
    F.prod (corThinSelector α))).unique ?_ |>.symm
  intro s
  let zipS := (MeasurableEquiv.arrowProdEquivProdArrow ℝ≥0 Bool s).symm
  have hre : s.restrict ∘ zip = zipS ∘ Prod.map s.restrict s.restrict := rfl
  change (((Measure.infinitePi _).prod (Measure.infinitePi _)).map zip).map s.restrict = _
  rw [Measure.map_map (s.measurable_restrict) zip.measurable, hre,
    ← Measure.map_map zipS.measurable ((s.measurable_restrict).prodMap (s.measurable_restrict)),
    ← Measure.map_prod_map _ _ (s.measurable_restrict) (s.measurable_restrict),
    Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
  exact ((measurePreserving_arrowProdEquivProdArrow ℝ≥0 Bool s
    (fun _ => F) (fun _ => corThinSelector α)).symm zipS.symm).map_eq

private noncomputable def corSavings_heavyEdges {w : Vertex 1} (v : ℝ≥0) (ω : Config 1)
    (γ : (latticeGraph 1).Walk 0 w) : Finset (Edge 1) := by
  classical
  exact (walkEdgeFinset γ).filter fun e => v ≤ ω e

private theorem corSavings_heavyEdges_card {w : Vertex 1} (v : ℝ≥0) (ω : Config 1)
    (γ : (latticeGraph 1).Walk 0 w) (hγ : γ.IsPath) :
    ((corSavings_heavyEdges v ω γ).card : ℝ) = heavyCount v ω γ := by
  classical
  have hh := walkCost_bumpConfig v ω γ
  rw [walkCost_eq_sum_walkEdgeFinset _ γ hγ,
    walkCost_eq_sum_walkEdgeFinset _ γ hγ] at hh
  have he (e : Edge 1) :
      ((bumpConfig v ω e : ℝ≥0) : ℝ) = ω e + if v ≤ ω e then 1 else 0 := by
    by_cases h : v ≤ ω e <;> simp [bumpConfig, bumpWeight, h]
  simp_rw [he] at hh
  rw [Finset.sum_add_distrib] at hh
  have hs : (∑ e ∈ walkEdgeFinset γ, (if v ≤ ω e then 1 else 0 : ℝ)) =
      (corSavings_heavyEdges v ω γ).card := by
    rw [← Finset.sum_filter]
    simp [corSavings_heavyEdges]
  linarith only [hh, hs]

private theorem corSavings_path_cost_sample {w : Vertex 1} (v u : ℝ≥0)
    (A : Finset (Edge 1)) (ω ξ : Config 1) (β : Edge 1 → Bool)
    (γ : (latticeGraph 1).Walk 0 w) (hγ : γ.IsPath) (hA : corWalkIn (↑A) γ) (huv : u ≤ v) :
    (walkCost (corThinSample A ((ω, ξ), β)) γ : ℝ) +
      ((v : ℝ) - u) * (∑ e ∈ corSavings_heavyEdges v ω γ,
        ((Iic u ×ˢ {true}).indicator (fun _ => (1 : ℝ))) (ξ e, β e)) ≤
      (walkCost ω γ : ℝ) := by
  classical
  rw [walkCost_eq_sum_walkEdgeFinset _ γ hγ,
    walkCost_eq_sum_walkEdgeFinset _ γ hγ, corSavings_heavyEdges, Finset.sum_filter,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e he
  have hea : e ∈ A := by
    rw [walkEdgeFinset, List.mem_toFinset, List.mem_map] at he
    obtain ⟨d, hd, rfl⟩ := he
    exact hA d hd
  have hle : (corThinSample A ((ω, ξ), β) e : ℝ) ≤ ω e := by
    unfold corThinSample
    split
    · exact NNReal.coe_le_coe.mpr (min_le_left _ _)
    · exact le_rfl
  by_cases hv : v ≤ ω e
  · by_cases hg : (ξ e, β e) ∈ Iic u ×ˢ ({true} : Set Bool)
    · have hξ : ξ e ≤ u := hg.1
      have hβ : β e = true := hg.2
      have hsample : corThinSample A ((ω, ξ), β) e = ξ e := by
        simp only [corThinSample, hea, hβ, and_self, ite_true]
        exact min_eq_right (hξ.trans (huv.trans hv))
      simp only [hv, ite_true, indicator_of_mem hg, mul_one, hsample]
      exact (by have hu : (ξ e : ℝ) ≤ u := NNReal.coe_le_coe.mpr hξ
                have hv' : (v : ℝ) ≤ ω e := NNReal.coe_le_coe.mpr hv
                linarith only [hu, hv'])
    · simpa only [hv, ite_true, indicator_of_notMem hg, mul_zero, add_zero] using hle
  · simpa only [hv, ite_false, mul_zero, add_zero] using hle

theorem corSavings_thin_given_cover (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (A : Finset (Edge 1)) (α : Icc (0 : ℝ≥0) 1)
    (w : Vertex 1) (v u : ℝ≥0) (huv : u ≤ v)
    {length heavy cost H : ℝ}
    (hp : 0 < (α.val : ℝ) * F.real (Iic u))
    (htrials : 8 ≤ heavy * ((α.val : ℝ) * F.real (Iic u)) ^ 2)
    (hsaving : H ≤ ((v : ℝ) - u) * (heavy * ((α.val : ℝ) * F.real (Iic u)) / 2)) :
    P (corSavingsPaths w v length heavy cost (↑A)) * (2 : ℝ≥0∞)⁻¹ ≤
      corThinLaw F A α (corFreeEvent 0 w (cost - H)) := by
  let E := corSavingsPaths w v length heavy cost (↑A)
  let Q := Measure.infinitePi (fun _ : Edge 1 => corThinSelector α)
  let G := corFreeEvent 0 w (cost - H)
  let Z := corThinSample A ⁻¹' G
  let ae : ((Config 1 × Config 1) × (Edge 1 → Bool)) ≃ᵐ
      (Config 1 × Config 1 × (Edge 1 → Bool)) := MeasurableEquiv.prodAssoc
  let Z' := ae.symm ⁻¹' Z
  have hZ : MeasurableSet Z := (corFreeEvent_measurable 0 w _).preimage (measurable_corThinSample A)
  have hZ' : MeasurableSet Z' := hZ.preimage MeasurableEquiv.prodAssoc.symm.measurable
  have hmap := (measurePreserving_prodAssoc P P Q).map_eq
  have he : corThinLaw F A α G = (P.prod (P.prod Q)) Z' := by
    rw [← corThinSample_map_eq F P hP A α, Measure.map_apply (measurable_corThinSample A)
      (corFreeEvent_measurable 0 w _)]
    change ((P.prod P).prod Q) Z = _
    rw [← hmap, Measure.map_apply MeasurableEquiv.prodAssoc.measurable hZ']
    rfl
  have hslice (ω : Config 1) (hω : ω ∈ E) :
      (2 : ℝ≥0∞)⁻¹ ≤ (P.prod Q) (Prod.mk ω ⁻¹' Z') := by
    obtain ⟨γ, hγ, _, hv, hcost, hA⟩ := hω
    let S := corSavings_heavyEdges v ω γ
    let M := F.prod (corThinSelector α)
    let B : Set (ℝ≥0 × Bool) := Iic u ×ˢ {true}
    let p : ℝ := (α.val : ℝ) * F.real (Iic u)
    let zip := (MeasurableEquiv.arrowProdEquivProdArrow ℝ≥0 Bool (Edge 1)).symm
    let V : Set (Edge 1 → ℝ≥0 × Bool) := {y | (S.card : ℝ) * p / 2 ≤
      ∑ e ∈ S, B.indicator (fun _ => (1 : ℝ)) (y e)}
    have hB : MeasurableSet B := measurableSet_Iic.prod (measurableSet_singleton _)
    have hV : MeasurableSet V := measurableSet_le measurable_const
      (Finset.measurable_sum _ fun e _ => (measurable_const.indicator hB).comp
        (measurable_pi_apply e))
    have hM : M.real B = p := by
      simp only [M, B, measureReal_def, Measure.prod_prod, corThinSelector_apply_true,
        ENNReal.toReal_mul, ENNReal.coe_toReal, p, mul_comm]
    have hcard := hv.trans_eq (corSavings_heavyEdges_card v ω γ hγ).symm
    have hsize := htrials.trans (mul_le_mul_of_nonneg_right hcard (sq_nonneg p))
    have htrial := corSavings_many_successes M S B hB p hp hM hsize
    change (2 : ℝ≥0∞)⁻¹ ≤ (Measure.infinitePi (fun _ : Edge 1 => M)) V at htrial
    rw [← corSavings_fresh_joint F P hP α, Measure.map_apply zip.measurable hV] at htrial
    refine htrial.trans (measure_mono ?_)
    rintro ⟨ξ, β⟩ hξ
    have hs : (S.card : ℝ) * p / 2 ≤
        ∑ e ∈ S, B.indicator (fun _ => (1 : ℝ)) (ξ e, β e) := hξ
    have hg := corSavings_path_cost_sample v u A ω ξ β γ hγ hA huv
    have hbudget := hsaving.trans (mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hp.le) (by norm_num)).trans hs)
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr huv)))
    have hpass := NNReal.coe_le_coe.mpr (passageTime_le_walkCost (corThinSample A ((ω, ξ), β)) γ)
    change (passageTime (corThinSample A ((ω, ξ), β)) 0 w : ℝ) ≤ cost - H
    linarith only [hpass, hg, hbudget, hcost]
  rw [he, Measure.prod_apply hZ']
  have hE := corSavingsPaths_measurable w v length heavy cost (↑A)
  calc
    _ = ∫⁻ ω, E.indicator (fun _ => (2 : ℝ≥0∞)⁻¹) ω ∂P := by
      rw [lintegral_indicator hE, setLIntegral_const, mul_comm]
    _ ≤ _ := by
      apply lintegral_mono
      intro ω
      by_cases hw : ω ∈ E
      · rw [indicator_of_mem hw]
        exact hslice ω hw
      · simp [indicator_of_notMem hw]

theorem corSavings_undo_thinning (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (A : Finset (Edge 1)) (α : Icc (0 : ℝ≥0) 1) (E : Set (Config 1)) (hE : MeasurableSet E)
    {B : ℝ} (h : ENNReal.ofReal (Real.exp (-B)) ≤ corThinLaw F A α E) :
    ENNReal.ofReal (Real.exp (-(2 * B + A.card * (α.val : ℝ) ^ 2))) ≤ P E := by
  let V := (A.card : ℝ) * (α.val : ℝ) ^ 2
  have ht := (pow_le_pow_left h 2).trans (corThinLaw_measure_sq_le F P hP A α E hE)
  have he : ENNReal.ofReal (Real.exp (-(2 * B + V))) * ENNReal.ofReal (Real.exp V) =
      ENNReal.ofReal (Real.exp (-B)) ^ 2 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← ENNReal.ofReal_pow
      (Real.exp_nonneg _), ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  rw [← he, mul_comm (ENNReal.ofReal (Real.exp (-(2 * B + V))))] at ht
  exact (ENNReal.mul_le_mul_iff_right (by positivity : ENNReal.ofReal (Real.exp V) ≠ 0)
    (ENNReal.ofReal_ne_top)).mp ht

end FPPLattice
