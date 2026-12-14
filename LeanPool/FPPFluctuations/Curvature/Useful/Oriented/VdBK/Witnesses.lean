/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Useful.Oriented.Basic.Arms
public import LeanPool.FPPFluctuations.Frozen.Curvature.Defs.OrientedCriticalProb
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
public import LeanPool.FPPFluctuations.Curvature.Useful.Oriented.Runs.Defs
public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Kesten.Coupling
public import LeanPool.FPPFluctuations.Lattice.BK.Defs
import LeanPool.FPPFluctuations.Curvature.Useful.Oriented.Runs.Decomposition
import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Percolation.Weights.Levels
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Threshold laws and oriented witnesses

The event that a run has total weight below one half forces every edge of the
run to be open in the threshold configuration at one half. Thresholding an
i.i.d. law preserves independence, and the subcritical atom condition
persists at a sufficiently small positive distance above the minimum weight.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set FPPLattice
open scoped NNReal ENNReal Topology
open CurvatureVariance CurvatureVariance.Infra.Percolation
open CurvatureVariance.Infra.FPP CurvatureVariance.Infra.Kesten

namespace FPPCurvature.Oriented

/-- The witness set of chains from `x` to `v` with at most `j` defects (threshold `1/2`). -/
def chainWitness (x v : Vertex 1) (j : ℕ) : Set (Finset (Edge 1) × ℝ) :=
  {w | RunChain x v j w.1 ∧ w.2 = 1 / 2}

/-- The witness set of single oriented runs from `x` to `y`. -/
def runWitness (x y : Vertex 1) : Set (Finset (Edge 1) × ℝ) :=
  {w | (∃ γ : (latticeGraph 1).Walk x y, IsOrientedWalk γ ∧ w.1 = walkEdgeFinset γ) ∧ w.2 = 1 / 2}

/-- Zero-one weights: `1` on the edges of weight `> b`, `0` elsewhere. -/
noncomputable def highConfig (b : ℝ≥0) (ω : Config 1) : Config 1 :=
  fun e => if b < ω e then 1 else 0

/-- The growth constant of the chain recursion: `1 + 4 e^{c/2} S`, `S = ((1 + e^{-c/2})/(1 -
e^{-c/2}))²`
the sum of `e^{-(c/2)|z|₁}` over `z ∈ ℤ²`. -/
noncomputable def chainConst (c : ℝ) : ℝ :=
  1 + 4 * Real.exp (c / 2) * ((1 + Real.exp (-(c / 2))) / (1 - Real.exp (-(c / 2)))) ^ 2

private theorem measurable_highWeight (b : ℝ≥0) :
    Measurable (fun t : ℝ≥0 => if b < t then (1 : ℝ≥0) else 0) :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

theorem measurable_highConfig (b : ℝ≥0) : Measurable (highConfig b) :=
  measurable_pi_iff.mpr fun e => (measurable_highWeight b).comp (measurable_pi_apply e)

theorem isIIDWeights_map_highConfig {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (b : ℝ≥0) :
    IsIIDWeights (P.map (highConfig b))
      (F.map fun t : ℝ≥0 => if b < t then (1 : ℝ≥0) else 0) := by
  rw [IsIIDWeights.eq_infinitePi hP]
  have hmap : (Measure.infinitePi (fun _ : Edge 1 => F)).map (highConfig b) =
      Measure.infinitePi (fun _ : Edge 1 => F.map (fun t : ℝ≥0 => if b < t then 1 else 0)) :=
    Measure.infinitePi_map_pi (fun _ : Edge 1 => F) (fun _ => measurable_highWeight b)
  rw [hmap]
  exact isIIDWeights_infinitePi _

theorem smallWeightProb_map_highWeight (F : Measure ℝ≥0) [IsProbabilityMeasure F] (b : ℝ≥0) :
    smallWeightProb (F.map fun t : ℝ≥0 => if b < t then (1 : ℝ≥0) else 0) (1 / 2) =
      smallWeightProb F b := by
  apply Subtype.ext
  change (F.map (fun t : ℝ≥0 => if b < t then (1 : ℝ≥0) else 0)).real (Iic (1 / 2)) =
    F.real (Iic b)
  rw [measureReal_def, measureReal_def, Measure.map_apply (measurable_highWeight b)
  measurableSet_Iic]
  apply congrArg (fun s : Set ℝ≥0 => (F s).toReal)
  ext t
  change (if b < t then (1 : ℝ≥0) else 0) ≤ 1 / 2 ↔ t ≤ b
  by_cases h : b < t
  · simp [h, not_le.mpr h]
  · simp [h, le_of_not_gt h]

theorem exists_smallWeightProb_lt_orientedCriticalProb (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (huse : F {minWeight F} < ENNReal.ofReal orientedCriticalProb) :
    ∃ ε : ℝ≥0, 0 < ε ∧ (smallWeightProb F (minWeight F + ε) : ℝ) < orientedCriticalProb := by
  let s : ℕ → Set ℝ≥0 := fun k => Iic (minWeight F + 1 / ((k : ℝ≥0) + 1))
  have hs : Antitone s := by
    intro i j hij
    apply Iic_subset_Iic.mpr
    gcongr
  have hinter : (⋂ k, s k) = Iic (minWeight F) := by
    ext x
    simp only [mem_iInter, s, mem_Iic]
    constructor
    · intro h
      by_contra hx
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (tsub_pos_iff_lt.mpr (not_le.mp hx))
      have hlt : minWeight F + 1 / ((k : ℝ≥0) + 1) < x := by
        simpa only [add_comm] using lt_tsub_iff_right.mp hk
      exact (not_lt_of_ge (h k)) hlt
    · intro h k
      exact h.trans (le_add_of_nonneg_right (by positivity))
  have hatom : F (Iic (minWeight F)) = F {minWeight F} :=
    AhlbergHoffman.Strict.Percolation.measure_Iic_weightEssInf F
  have ht := tendsto_measure_iInter_atTop (μ := F)
    (fun _ => measurableSet_Iic.nullMeasurableSet) hs ⟨0, measure_ne_top _ _⟩
  rw [hinter, hatom] at ht
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds huse)).exists
  refine ⟨1 / ((k : ℝ≥0) + 1), by positivity, ?_⟩
  have hp : 0 < orientedCriticalProb :=
    ENNReal.ofReal_pos.mp (bot_le.trans_lt huse)
  change (F (s k)).toReal < orientedCriticalProb
  rw [← ENNReal.toReal_ofReal hp.le]
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hk

private theorem oriented_run_coords_le {x y : Vertex 1} {γ : (latticeGraph 1).Walk x y}
    (hγ : IsOrientedWalk γ) : x.1 ≤ y.1 ∧ x.2 0 ≤ y.2 0 := by
  induction γ with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | @cons a b z h γ ih =>
    have hstep : IsOrientedStep a b := hγ ⟨(a, b), h⟩ (by simp)
    obtain ⟨h₁, h₂⟩ := ih (fun d hd => hγ d (by simp [hd]))
    have hcoords : a.1 ≤ b.1 ∧ a.2 0 ≤ b.2 0 := by
      rcases hstep with rfl | rfl
      · exact ⟨by change a.1 ≤ a.1 + 1; omega, le_rfl⟩
      · exact ⟨le_rfl, by change a.2 0 ≤ a.2 0 + 1; omega⟩
    exact ⟨hcoords.1.trans h₁, hcoords.2.trans h₂⟩

private theorem oriented_run_level_eq {x y : Vertex 1} {γ : (latticeGraph 1).Walk x y}
    (hγ : IsOrientedWalk γ) : level y = level x + (l1Dist x y : ℤ) := by
  obtain ⟨h₁, h₂⟩ := oriented_run_coords_le hγ
  rw [l1Dist_comm, l1Dist_eq, Fin.sum_univ_one, abs_of_nonneg (sub_nonneg.mpr h₁),
    abs_of_nonneg (sub_nonneg.mpr h₂)]
  unfold level
  omega

theorem measure_witnessEvent_runWitness_le {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {Q : Measure (Config 1)} (hQ : IsIIDWeights Q F) {c : ℝ}
    (hc : ∀ (x : Vertex 1) (n : ℕ),
      percolation (latticeGraph 1) (smallWeightProb F (1 / 2)) (orientedArm x n) ≤
        ENNReal.ofReal (Real.exp (-(c * n))))
    (x y : Vertex 1) :
    Q (witnessEvent (runWitness x y)) ≤ ENNReal.ofReal (Real.exp (-(c * (l1Dist x y : ℝ)))) := by
  have hsub : witnessEvent (runWitness x y) ⊆ openConfig (1 / 2) ⁻¹' orientedArm x (l1Dist x y) :=
  by
    classical
    rintro ω ⟨⟨A, t⟩, ⟨⟨γ, hγ, rfl⟩, rfl⟩, hcost⟩
    refine ⟨y, oriented_run_level_eq hγ, γ, hγ, fun d hd => ⟨mem_univ _, ?_⟩⟩
    let e : Edge 1 := ⟨d.edge, d.edge_mem⟩
    have he : e ∈ walkEdgeFinset γ := by
      rw [walkEdgeFinset, List.mem_toFinset]
      exact List.mem_map.2 ⟨d, hd, rfl⟩
    have hle : (ω e : ℝ) ≤ ∑ e ∈ walkEdgeFinset γ, (ω e : ℝ) :=
      Finset.single_le_sum (fun e _ => NNReal.coe_nonneg (ω e)) he
    have hlt : (ω e : ℝ) < 1 / 2 := hle.trans_lt hcost
    change decide (ω e ≤ (1 : ℝ≥0) / 2) = true
    exact decide_eq_true (by exact_mod_cast hlt.le)
  calc
    _ ≤ Q (openConfig (1 / 2) ⁻¹' orientedArm x (l1Dist x y)) := measure_mono hsub
    _ ≤ (Q.map (openConfig (1 / 2))) (orientedArm x (l1Dist x y)) :=
      Measure.le_map_apply (measurable_openConfig _).aemeasurable _
    _ ≤ _ := by rw [map_openConfig_of_isIIDWeights hQ]; exact hc x (l1Dist x y)

end FPPCurvature.Oriented
