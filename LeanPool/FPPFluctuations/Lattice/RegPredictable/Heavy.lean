/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.RegPredictable.Fields
public import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.ConcentrationRestricted
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! The measurable heavy-edge count and the effect of replacing one weight on passage time. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open CurvatureVariance.Infra.FPP CurvatureVariance.Infra.EfronStein
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

/-- A selected path uses the edge and its weight is at least the threshold. -/
@[expose] def regHeavyEvent {u z : Vertex 1}
    (γ : Config 1 → (latticeGraph 1).Walk u z) (v : ℝ≥0) (e : Edge 1) : Set (Config 1) :=
  {ω | e ∈ walkEdgeFinset (γ ω) ∧ v ≤ ω e}

theorem reg_measurableSet_heavyEvent {u z : Vertex 1}
    (γ : Config 1 → (latticeGraph 1).Walk u z) (hγ : ∀ w, MeasurableSet {ω | γ ω = w})
    (v : ℝ≥0) (e : Edge 1) : MeasurableSet (regHeavyEvent γ v e) := by
  let W := {w : (latticeGraph 1).Walk u z | e ∈ walkEdgeFinset w}
  have heq : regHeavyEvent γ v e =
      (⋃ w : W, {ω | γ ω = w.val}) ∩ {ω | v ≤ ω e} := by
    ext ω
    simp only [regHeavyEvent, mem_ofPred_eq, mem_inter_iff, mem_iUnion, Subtype.exists, W]
    constructor
    · exact fun ⟨hw, hv⟩ => ⟨⟨γ ω, hw, rfl⟩, hv⟩
    · rintro ⟨⟨w, hw, heq⟩, hv⟩
      exact ⟨heq.symm ▸ hw, hv⟩
  rw [heq]
  exact (MeasurableSet.iUnion fun w : W => hγ w.val).inter
    (measurableSet_le measurable_const (measurable_pi_apply e))

theorem reg_heavyIn_eq_sum_indicator {u z : Vertex 1}
    (γ : Config 1 → (latticeGraph 1).Walk u z) (v : ℝ≥0)
    (i y : ℤ) (b : ℕ) (ω : Config 1) (h : (γ ω).IsPath) :
    (regHeavyIn v i y b ω (γ ω) : ℝ) =
      ∑ e ∈ regVarianceFinset i y b, (regHeavyEvent γ v e).indicator (fun _ => (1 : ℝ)) ω := by
  classical
  let D := (γ ω).darts.map fun d => (⟨d.edge, d.edge_mem⟩ : Edge 1)
  let pred := fun e => e ∈ regVarianceEdges i y b ∧ v ≤ ω e
  have hn : D.Nodup := by
    apply List.Nodup.of_map (Subtype.val : Edge 1 → Sym2 (Vertex 1))
    simpa only [D, List.map_map, Function.comp_def, SimpleGraph.Walk.edges] using
      h.isTrail.edges_nodup
  have hc : regHeavyIn v i y b ω (γ ω) = (D.filter (fun e => decide (pred e))).toFinset.card := by
    rw [List.toFinset_card_of_nodup (hn.filter _)]
    unfold regHeavyIn
    change ((γ ω).darts.filter (fun d => decide (pred ⟨d.edge, d.edge_mem⟩))).length =
      (D.filter (fun e => decide (pred e))).length
    dsimp only [D]
    rw [List.filter_map, List.length_map]
    rfl
  have hfilter : D.toFinset.filter pred =
      (regVarianceFinset i y b).filter (fun e => ω ∈ regHeavyEvent γ v e) := by
    ext e
    constructor
    · intro he
      obtain ⟨hd, hb, hv⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨reg_mem_varianceFinset.mpr hb, hd, hv⟩
    · intro he
      obtain ⟨hb, hd, hv⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨hd, reg_mem_varianceFinset.mp hb, hv⟩
  rw [hc, List.toFinset_filter]
  simp only [decide_eq_true_eq]
  rw [hfilter]
  simpa only [Set.indicator] using
    (Finset.sum_boole (R := ℝ) (fun e => ω ∈ regHeavyEvent γ v e)
      (regVarianceFinset i y b)).symm

theorem reg_passageTime_mono {ω ξ : Config 1} (h : ω ≤ ξ) (u z : Vertex 1) :
    passageTime ω u z ≤ passageTime ξ u z := by
  have : Nonempty ((latticeGraph 1).Walk u z) := nonempty_walk u z
  refine le_ciInf fun p => (passageTime_le_walkCost ω p).trans ?_
  apply NNReal.coe_le_coe.mp
  rw [coe_walkCost_eq_sum, coe_walkCost_eq_sum]
  exact Finset.sum_le_sum fun j _ => NNReal.coe_le_coe.mpr (h (dartEdge p j))

theorem reg_resample_edge (e : Edge 1) (ω ξ : Config 1) :
    resample ({e}ᶜ : Set (Edge 1)) ω ξ e = ξ e :=
  resample_apply_of_notMem (by simp)

theorem reg_resample_other {e f : Edge 1} (hf : f ≠ e) (ω ξ : Config 1) :
    resample ({e}ᶜ : Set (Edge 1)) ω ξ f = ω f :=
  resample_apply_of_mem (by simpa using hf)

private theorem reg_resample_le {e : Edge 1} {ω ξ : Config 1} (h : ξ e ≤ ω e) :
    resample ({e}ᶜ : Set (Edge 1)) ω ξ ≤ ω := by
  intro f
  by_cases hf : f = e
  · subst f
    rwa [reg_resample_edge]
  · rw [reg_resample_other hf]

private theorem reg_le_resample {e : Edge 1} {ω ξ : Config 1} (h : ω e ≤ ξ e) :
    ω ≤ resample ({e}ᶜ : Set (Edge 1)) ω ξ := by
  intro f
  by_cases hf : f = e
  · subst f
    rwa [reg_resample_edge]
  · rw [reg_resample_other hf]

theorem reg_passageTime_centered_diff_nonneg (F : Measure ℝ≥0) (v : ℝ≥0)
    (u z : Vertex 1) (e : Edge 1) (ω ξ : Config 1) :
    0 ≤ ((passageTime ω u z : ℝ) - passageTime (resample ({e}ᶜ : Set (Edge 1)) ω ξ) u z) *
      (regCenteredWeight F v e ω - regCenteredWeight F v e ξ) := by
  by_cases hw : v ≤ ω e <;> by_cases hx : v ≤ ξ e
  · simp [regCenteredWeight, hw, hx]
  · have h := reg_passageTime_mono (reg_resample_le (e := e) (ω := ω) (ξ := ξ)
      ((lt_of_not_ge hx).trans_le hw).le) u z
    have hc : regCenteredWeight F v e ω - regCenteredWeight F v e ξ = 1 := by
      simp [regCenteredWeight, hw, hx]
    rw [hc, mul_one]
    exact sub_nonneg.mpr (NNReal.coe_le_coe.mpr h)
  · have h := reg_passageTime_mono (reg_le_resample (e := e) (ω := ω) (ξ := ξ)
      ((lt_of_not_ge hw).trans_le hx).le) u z
    have hc : regCenteredWeight F v e ω - regCenteredWeight F v e ξ = -1 := by
      simp [regCenteredWeight, hw, hx]
      ring
    rw [hc, mul_neg_one, neg_nonneg]
    exact sub_nonpos.mpr (NNReal.coe_le_coe.mpr h)
  · simp [regCenteredWeight, hw, hx]

theorem reg_passageTime_drop {u z : Vertex 1} {e : Edge 1}
    {ω ξ : Config 1} {p : (latticeGraph 1).Walk u z}
    (hp : p.IsPath) (hc : walkCost ω p = passageTime ω u z) (he : e ∈ walkEdgeFinset p) :
    (ω e : ℝ) - ξ e ≤
      (passageTime ω u z : ℝ) - passageTime (resample ({e}ᶜ : Set (Edge 1)) ω ξ) u z := by
  classical
  let ρ := resample ({e}ᶜ : Set (Edge 1)) ω ξ
  have hsame : ∑ f ∈ (walkEdgeFinset p).erase e, (ρ f : ℝ) =
      ∑ f ∈ (walkEdgeFinset p).erase e, (ω f : ℝ) :=
    Finset.sum_congr rfl fun f hf => congrArg ((↑) : ℝ≥0 → ℝ)
      (reg_resample_other (Finset.mem_erase.mp hf).1 ω ξ)
  have hsum (π : Config 1) :
      ∑ f ∈ (walkEdgeFinset p).erase e, (π f : ℝ) + π e = (walkCost π p : ℝ) := by
    rw [walkCost_eq_sum_walkEdgeFinset π p hp, Finset.sum_erase_add _ _ he]
  have htest := NNReal.coe_le_coe.mpr (passageTime_le_walkCost ρ p)
  change _ ≤ (passageTime ω u z : ℝ) - passageTime ρ u z
  linarith only [hsame, hsum ρ, hsum ω, congrArg ((↑) : ℝ≥0 → ℝ) (reg_resample_edge e ω ξ),
    htest, congrArg ((↑) : ℝ≥0 → ℝ) hc]

theorem reg_measure_Iic_pos_of_minWeight_lt (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {a : ℝ≥0} (ha : minWeight F < a) : 0 < F.real (Iic a) := by
  have hb : BddAbove {x : ℝ≥0 | F (Iio x) = 0} := by
    have hu : (⋃ n : ℕ, Iio (n : ℝ≥0)) = univ := by
      ext x
      simp only [mem_iUnion, mem_Iio, mem_univ, iff_true]
      exact exists_nat_gt x
    have hn : ∃ n : ℕ, F (Iio (n : ℝ≥0)) ≠ 0 := by
      by_contra! h
      have hz := (measure_iUnion_null_iff (μ := F)).2 h
      rw [hu, measure_univ] at hz
      exact one_ne_zero hz
    obtain ⟨n, hn⟩ := hn
    refine ⟨n, fun x hx => le_of_not_gt fun h => hn ?_⟩
    exact measure_mono_null (Iio_subset_Iio h.le) hx
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  intro h
  have h' : a ∈ {x : ℝ≥0 | F (Iio x) = 0} := measure_mono_null Iio_subset_Iic_self h
  exact (not_le_of_gt ha) (le_csSup hb h')

end FPPLattice
