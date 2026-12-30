/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.Probability.Moments.Covariance
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.EfronStein.Coordinates
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.ConcentrationRestricted
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Probability.Moments.IntegrableExpMul
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! # Single-edge covariance for planar passage time

This is the covariance estimate in the pinned lattice draft `scales.tex`, lines 627–632.
We exchange the weight of a single edge between two independent configurations.
The event of a heavy edge in a minimizing path is a countable union over fixed paths.
-/

public section

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open CurvatureVariance.Infra.FPP
open CurvatureVariance.Infra.EfronStein
open scoped NNReal ENNReal BigOperators

namespace FPPLattice

/-- The edge has weight at least `v` and belongs to a self-avoiding geodesic from zero to `z`. -/
@[expose] def scHeavyGeodesicEdge (v : ℝ≥0) (z : Vertex 1) (e : Edge 1) : Set (Config 1) :=
  {ω | v ≤ ω e ∧ ∃ γ : (latticeGraph 1).Walk 0 z, γ.IsPath ∧
    walkCost ω γ = passageTime ω 0 z ∧ e.val ∈ γ.edges}

private theorem sc_measurableSet_heavyGeodesicEdge (v : ℝ≥0) (z : Vertex 1) (e : Edge 1) :
    MeasurableSet (scHeavyGeodesicEdge v z e) := by
  let paths (γ : (latticeGraph 1).Walk 0 z) : Set (Config 1) :=
    {ω | γ.IsPath} ∩ {ω | walkCost ω γ = passageTime ω 0 z} ∩ {ω | e.val ∈ γ.edges}
  have heq : scHeavyGeodesicEdge v z e = {ω | v ≤ ω e} ∩ ⋃ γ, paths γ := by
    ext ω
    simp only [scHeavyGeodesicEdge, mem_ofPred_eq, mem_inter_iff, mem_iUnion, paths, and_assoc]
  rw [heq]
  refine (measurableSet_le measurable_const (measurable_pi_apply e)).inter
    (MeasurableSet.iUnion fun γ => ?_)
  exact ((MeasurableSet.const _).inter
    (measurableSet_eq_fun (measurable_walkCost γ) (measurable_passageTime 0 z))).inter
      (MeasurableSet.const _)

private theorem sc_memLp_passageTime_of_exp (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) (z : Vertex 1) :
    MemLp (fun ω => (passageTime ω 0 z : ℝ)) 2 P := by
  obtain ⟨b, hb, hpos⟩ := hexp
  have hneg : Integrable (fun x : ℝ≥0 => Real.exp (-b * (x : ℝ))) F := by
    refine (integrable_const (1 : ℝ)).mono'
      (measurable_coe_nnreal_real.const_mul (-b)).exp.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le)
      x.coe_nonneg)
  have hweight : MemLp (fun x : ℝ≥0 => (x : ℝ)) 2 F :=
    (memLp_two_iff_integrable_sq measurable_coe_nnreal_real.aestronglyMeasurable).2
      (integrable_pow_of_integrable_exp_mul hb.ne' hpos hneg 2)
  obtain ⟨γ⟩ := nonempty_walk (m := 1) 0 z
  have hwalk : MemLp (fun ω => (walkCost ω γ : ℝ)) 2 P := by
    rw [walkCost_eq_sum_fun]
    exact memLp_finsetSum' _ fun i _ =>
      ((IsIIDWeights.identDistrib hP (dartEdge γ i)).memLp_iff).2 hweight
  refine hwalk.mono (measurable_passageTime_real 0 z).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (NNReal.coe_nonneg _), Real.norm_of_nonneg (NNReal.coe_nonneg _)]
  exact NNReal.coe_le_coe.mpr (passageTime_le_walkCost ω γ)

private theorem sc_passageTime_mono {ω η : Config 1} (h : ω ≤ η) (z : Vertex 1) :
    passageTime ω 0 z ≤ passageTime η 0 z := by
  have : Nonempty ((latticeGraph 1).Walk 0 z) := nonempty_walk 0 z
  refine le_ciInf fun γ => (passageTime_le_walkCost ω γ).trans ?_
  apply NNReal.coe_le_coe.mp
  rw [coe_walkCost_eq_sum, coe_walkCost_eq_sum]
  exact Finset.sum_le_sum fun i _ => NNReal.coe_le_coe.mpr (h (dartEdge γ i))

private theorem sc_resample_edge (e : Edge 1) (ω η : Config 1) :
    resample ({e}ᶜ : Set (Edge 1)) ω η e = η e :=
  resample_apply_of_notMem (by simp)

private theorem sc_resample_other {e i : Edge 1} (hi : i ≠ e) (ω η : Config 1) :
    resample ({e}ᶜ : Set (Edge 1)) ω η i = ω i :=
  resample_apply_of_mem (by simpa using hi)

private theorem sc_resample_le {e : Edge 1} {ω η : Config 1} (h : η e ≤ ω e) :
    resample ({e}ᶜ : Set (Edge 1)) ω η ≤ ω := by
  intro i
  by_cases hi : i = e
  · subst i
    rwa [sc_resample_edge]
  · rw [sc_resample_other hi]

private theorem sc_le_resample {e : Edge 1} {ω η : Config 1} (h : ω e ≤ η e) :
    ω ≤ resample ({e}ᶜ : Set (Edge 1)) ω η := by
  intro i
  by_cases hi : i = e
  · subst i
    rwa [sc_resample_edge]
  · rw [sc_resample_other hi]

private theorem sc_passageTime_drop {v : ℝ≥0} {z : Vertex 1} {e : Edge 1}
    {ω η : Config 1} (hω : ω ∈ scHeavyGeodesicEdge v z e) :
    (ω e : ℝ) - η e ≤
      (passageTime ω 0 z : ℝ) - passageTime (resample ({e}ᶜ : Set (Edge 1)) ω η) 0 z := by
  classical
  obtain ⟨_, γ, hγ, hcost, he⟩ := hω
  have hmem : e ∈ walkEdgeFinset γ := by
    change e.val ∈ γ.darts.map (fun d => d.edge) at he
    obtain ⟨d, hd, heq⟩ := List.mem_map.mp he
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨d, hd, Subtype.ext heq⟩)
  let ξ := resample ({e}ᶜ : Set (Edge 1)) ω η
  have hsame : ∑ i ∈ (walkEdgeFinset γ).erase e, (ξ i : ℝ) =
      ∑ i ∈ (walkEdgeFinset γ).erase e, (ω i : ℝ) :=
    Finset.sum_congr rfl fun i hi => congrArg ((↑) : ℝ≥0 → ℝ)
      (sc_resample_other (Finset.mem_erase.mp hi).1 ω η)
  have hone (ρ : Config 1) :
      ∑ i ∈ (walkEdgeFinset γ).erase e, (ρ i : ℝ) + ρ e = (walkCost ρ γ : ℝ) := by
    rw [walkCost_eq_sum_walkEdgeFinset ρ γ hγ, Finset.sum_erase_add _ _ hmem]
  have hξ : ξ e = η e := sc_resample_edge e ω η
  have htest := NNReal.coe_le_coe.mpr (passageTime_le_walkCost ξ γ)
  have hcost' := congrArg ((↑) : ℝ≥0 → ℝ) hcost
  change _ ≤ (passageTime ω 0 z : ℝ) - passageTime ξ 0 z
  linarith only [hsame, hone ξ, hone ω, congrArg ((↑) : ℝ≥0 → ℝ) hξ, htest, hcost']

private theorem sc_integral_comp {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f : A → B} {g : B → ℝ}
    (hf : MeasurePreserving f μ ν) (hg : AEStronglyMeasurable g ν) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← hf.map_eq] at hg ⊢
  exact (integral_map hf.measurable.aemeasurable hg).symm

/-- A heavy edge used by a geodesic makes a quantified contribution to the covariance. -/
theorem sc_covariance_ge_geodesic_edge_of_atom_lt_half
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (_hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F)
    (v : ℝ≥0) (hv : minWeight F < v) (z : Vertex 1) (e : Edge 1) :
    let I := fun ω : Config 1 => if v ≤ ω e then (1 : ℝ) else 0
    let Δ := ((v : ℝ) - (minWeight F : ℝ)) / 2
    let mid := (v + minWeight F) / 2
    Δ * (F (Iic mid)).toReal * (P (scHeavyGeodesicEdge v z e)).toReal ≤
      covariance (fun ω => (passageTime ω 0 z : ℝ)) I P := by
  classical
  intro I Δ mid
  let T : Config 1 → ℝ := fun ω => passageTime ω 0 z
  let M := P.prod P
  let U (q : Config 1 × Config 1) := resample ({e}ᶜ : Set (Edge 1)) q.1 q.2
  let S (q : Config 1 × Config 1) := (U q, U q.swap)
  have hS : MeasurePreserving S M M := by
    dsimp only [M]
    rw [IsIIDWeights.eq_infinitePi hP]
    exact measurePreserving_swap_outside (fun _ : Edge 1 => F) {e}ᶜ
  have hU : MeasurePreserving U M P := measurePreserving_fst.comp hS
  have hUe (q : Config 1 × Config 1) : U q e = q.2 e := sc_resample_edge e q.1 q.2
  have hIU (q : Config 1 × Config 1) : I (U q) = I q.2 := by
    dsimp only [I]
    rw [hUe]
  have hT : MemLp T 2 P := sc_memLp_passageTime_of_exp F hexp P hP z
  have hthreshold : MeasurableSet {ω : Config 1 | v ≤ ω e} :=
    measurableSet_le measurable_const (measurable_pi_apply e)
  have hI : MemLp I 2 P := (memLp_const (1 : ℝ)).indicator hthreshold.nullMeasurableSet
  have hTf : MemLp (fun q : Config 1 × Config 1 => T q.1) 2 M :=
    hT.comp_measurePreserving measurePreserving_fst
  have hIf : MemLp (fun q : Config 1 × Config 1 => I q.1) 2 M :=
    hI.comp_measurePreserving measurePreserving_fst
  have hIs : MemLp (fun q : Config 1 × Config 1 => I q.2) 2 M :=
    hI.comp_measurePreserving measurePreserving_snd
  have hTu : MemLp (fun q => T (U q)) 2 M := hT.comp_measurePreserving hU
  let D (q : Config 1 × Config 1) := (T q.1 - T (U q)) * (I q.1 - I q.2)
  have hD : Integrable D M := (hTf.sub hTu).integrable_mul (hIf.sub hIs)
  -- The diagonal terms have the original law and the cross terms factor by independence.
  have hdiag : (∫ q, T q.1 * I q.1 ∂M) = ∫ ω, T ω * I ω ∂P :=
    sc_integral_comp measurePreserving_fst (hT.integrable_mul hI).aestronglyMeasurable
  have hdiag' : (∫ q, T (U q) * I q.2 ∂M) = ∫ ω, T ω * I ω ∂P := by
    simp_rw [← hIU]
    exact sc_integral_comp hU (hT.integrable_mul hI).aestronglyMeasurable
  have hcross : (∫ q, T q.1 * I q.2 ∂M) = (∫ ω, T ω ∂P) * (∫ ω, I ω ∂P) :=
    integral_prod_mul T I
  have hcross' : (∫ q, T (U q) * I q.1 ∂M) = ∫ q, T q.1 * I q.2 ∂M := by
    simpa only [Function.comp_apply, S, Prod.swap, hIU] using
      sc_integral_comp hS (g := fun q : Config 1 × Config 1 => T q.1 * I q.2)
        (hTf.integrable_mul hIs).aestronglyMeasurable
  have hid : (∫ q, D q ∂M) = 2 * covariance T I P := by
    change (∫ q, (T q.1 - T (U q)) * (I q.1 - I q.2) ∂M) = _
    simp_rw [sub_mul, mul_sub]
    have hsplit := integral_sub ((hTf.integrable_mul hIf).sub (hTf.integrable_mul hIs))
      ((hTu.integrable_mul hIf).sub (hTu.integrable_mul hIs))
    have hleft := integral_sub (hTf.integrable_mul hIf) (hTf.integrable_mul hIs)
    have hright := integral_sub (hTu.integrable_mul hIf) (hTu.integrable_mul hIs)
    simp only [Pi.sub_apply, Pi.mul_apply] at hsplit hleft hright
    rw [hsplit, hleft, hright, hdiag, hdiag', hcross', hcross, covariance_eq_sub hT hI]
    simp only [Pi.mul_apply]
    ring
  have hv' : (minWeight F : ℝ) < (v : ℝ) := NNReal.coe_lt_coe.mpr hv
  have hmid : (mid : ℝ) = ((v : ℝ) + (minWeight F : ℝ)) / 2 := by
    push_cast [mid]
    rfl
  have hmidlt : mid < v := NNReal.coe_lt_coe.mp (by linarith only [hmid, hv'])
  have hnonneg (q : Config 1 × Config 1) : 0 ≤ D q := by
    by_cases h₁ : v ≤ q.1 e <;> by_cases h₂ : v ≤ q.2 e
    · simp [D, I, h₁, h₂]
    · have hle := sc_passageTime_mono (sc_resample_le (ω := q.1) (η := q.2)
          (e := e) (le_of_lt ((lt_of_not_ge h₂).trans_le h₁))) z
      have h : T (U q) ≤ T q.1 := NNReal.coe_le_coe.mpr hle
      simpa [D, I, h₁, h₂] using sub_nonneg.mpr h
    · have hle := sc_passageTime_mono (sc_le_resample (ω := q.1) (η := q.2)
          (e := e) (le_of_lt ((lt_of_not_ge h₁).trans_le h₂))) z
      have h : T q.1 ≤ T (U q) := NNReal.coe_le_coe.mpr hle
      simpa [D, I, h₁, h₂] using neg_nonneg.mpr (sub_nonpos.mpr h)
    · simp [D, I, h₁, h₂]
  let B : Set (Config 1 × Config 1) :=
    scHeavyGeodesicEdge v z e ×ˢ ((fun ω : Config 1 => ω e) ⁻¹' Iic mid)
  have hB : MeasurableSet B :=
    (sc_measurableSet_heavyGeodesicEdge v z e).prod
      ((measurable_pi_apply e) measurableSet_Iic)
  have hlower (q : Config 1 × Config 1) (hq : q ∈ B) : Δ ≤ D q := by
    have h₁ : v ≤ q.1 e := hq.1.1
    have h₂ : q.2 e ≤ mid := hq.2
    have h₂' : ¬ v ≤ q.2 e := not_le.mpr (h₂.trans_lt hmidlt)
    have hdrop := sc_passageTime_drop (η := q.2) hq.1
    have h₁r := NNReal.coe_le_coe.mpr h₁
    have h₂r := NNReal.coe_le_coe.mpr h₂
    have hgap : Δ ≤ (q.1 e : ℝ) - q.2 e := by
      dsimp only [Δ]
      linarith only [hmid, h₁r, h₂r]
    simpa [D, I, T, U, h₁, h₂'] using hgap.trans hdrop
  -- The exchange reverses both differences and preserves their product.
  have hsymm (q : Config 1 × Config 1) : D (S q) = D q := by
    have hinv : U (S q) = q.1 := by
      funext i
      by_cases hi : i = e
      · subst i
        rw [hUe]
        exact hUe q.swap
      · exact (sc_resample_other hi (U q) (U q.swap)).trans
          (sc_resample_other hi q.1 q.2)
    change (T (U q) - T (U (S q))) * (I (U q) - I (U q.swap)) = _
    rw [hinv, hIU, hIU]
    change (T (U q) - T q.1) * (I q.2 - I q.1) = _
    dsimp only [D]
    ring
  let L : (Config 1 × Config 1) → ℝ := B.indicator (fun _ => Δ)
  have hL : Integrable L M := (integrable_const Δ).indicator hB
  -- The original and exchanged events are disjoint because `mid < v`.
  have hbound (q : Config 1 × Config 1) : L q + L (S q) ≤ D q := by
    by_cases hq : q ∈ B
    · have hq' : S q ∉ B := by
        intro hs
        have hhigh : v ≤ U q e := hs.1.1
        rw [hUe] at hhigh
        exact (not_le.mpr ((show q.2 e ≤ mid from hq.2).trans_lt hmidlt)) hhigh
      simpa [L, hq, hq'] using hlower q hq
    · by_cases hs : S q ∈ B
      · simpa [L, hq, hs, hsymm] using hlower (S q) hs
      · simpa [L, hq, hs] using hnonneg q
  have hLS : Integrable (fun q => L (S q)) M := hS.integrable_comp_of_integrable hL
  have hint := integral_mono (hL.add hLS) hD hbound
  change (∫ q, L q + L (S q) ∂M) ≤ _ at hint
  rw [integral_add hL hLS, sc_integral_comp hS hL.aestronglyMeasurable, hid] at hint
  have hcoord : P ((fun ω : Config 1 => ω e) ⁻¹' Iic mid) = F (Iic mid) := by
    rw [← (hP.2 e).map_eq, Measure.map_apply (measurable_pi_apply e) measurableSet_Iic]
  have hmass : (∫ q, L q ∂M) =
      Δ * (F (Iic mid)).toReal * (P (scHeavyGeodesicEdge v z e)).toReal := by
    change (∫ q, B.indicator (fun _ => Δ) q ∂M) = _
    rw [integral_indicator_const Δ hB]
    dsimp only [measureReal_def, M, B]
    rw [Measure.prod_prod, hcoord, ENNReal.toReal_mul, smul_eq_mul]
    ring
  rw [hmass] at hint
  linarith only [hint]

end FPPLattice
