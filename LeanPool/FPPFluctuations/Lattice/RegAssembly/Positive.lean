/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.MeanSkeleton
import LeanPool.FPPFluctuations.Lattice.RegPredictable.Heavy
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges

/-! # Positive passage-time variance at each nonzero displacement -/

public section

namespace FPPLattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology BigOperators

private theorem regAssembly_measure_cylinder_pos {F : Measure ℝ≥0}
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (S : Finset (Edge 1))
    {A : Set ℝ≥0} (hA : MeasurableSet A) (hpos : 0 < F A) :
    0 < P (⋂ e ∈ S, (fun ω : Config 1 => ω e) ⁻¹' A) := by
  rw [hP.1.measure_inter_preimage_eq_mul S (fun _ _ => hA)]
  apply pos_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro e _
  rw [← Measure.map_apply (measurable_pi_apply e) hA, (hP.2 e).map_eq]
  exact hpos.ne'

private theorem regAssembly_walkCost_le {x z : Vertex 1}
    (p : (latticeGraph 1).Walk x z) (ω : Config 1) (a : ℝ≥0)
    (h : ∀ e ∈ walkEdges p, ω e ≤ a) : walkCost ω p ≤ p.length * a := by
  induction p with
  | nil => simp [walkCost]
  | @cons x y z hadj p ih =>
    have hfirst := h ⟨s(x, y), hadj⟩ (mem_walkEdges.mpr (by simp))
    have htail := ih fun e he => h e (mem_walkEdges.mpr (by
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons]
      exact Or.inr (mem_walkEdges.mp he)))
    rw [walkCost_cons, SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm (p.length * a) a]
    exact add_le_add hfirst htail

private theorem regAssembly_le_walkCost {x z : Vertex 1}
    (p : (latticeGraph 1).Walk x z) (ω : Config 1) (a : ℝ≥0)
    (h : ∀ e ∈ walkEdges p, a ≤ ω e) : p.length * a ≤ walkCost ω p := by
  induction p with
  | nil => simp [walkCost]
  | @cons x y z hadj p ih =>
    have hfirst := h ⟨s(x, y), hadj⟩ (mem_walkEdges.mpr (by simp))
    have htail := ih fun e he => h e (mem_walkEdges.mpr (by
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons]
      exact Or.inr (mem_walkEdges.mp he)))
    rw [walkCost_cons, SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm (p.length * a) a]
    exact add_le_add hfirst htail

private theorem regAssembly_passageTime_ge_of_edgesNear {z : Vertex 1} {ω : Config 1} {b : ℝ≥0}
    (hω : ∀ e ∈ edgesNear 1 (l1Dist 0 z), b ≤ ω e) :
    (l1Dist 0 z : ℝ≥0) * b ≤ passageTime ω 0 z := by
  let d := l1Dist 0 z
  have : Nonempty ((latticeGraph 1).Walk 0 z) := by
    obtain ⟨p, _, _⟩ := exists_isPath_length_eq_l1Dist 0 z
    exact ⟨p⟩
  rw [passageTime]
  apply le_ciInf
  intro p
  let q := p.take d
  have hq : q.length = d := by
    rw [SimpleGraph.Walk.take_length, inf_eq_left.mpr (l1Dist_le_length p)]
  have he : walkEdges q ⊆ edgesNear 1 (d : ℝ) := by
    simpa only [point_zero, norm_zero, hq, zero_add] using walkEdges_subset_edgesNear q
  calc
    (d : ℝ≥0) * b = q.length * b := by rw [hq]
    _ ≤ walkCost ω q := regAssembly_le_walkCost q ω b fun e he' => hω e (he he')
    _ ≤ walkCost ω p := by
      rw [← walkCost_take_add_drop ω p d]
      exact le_add_of_nonneg_right zero_le

/-- Finite independent cylinders put the passage time on opposite sides of a strict gap. -/
theorem regAssembly_evariance_pos {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hatom : F {minWeight F} < 1 / 2)
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) {z : Vertex 1} (hz : z ≠ 0) :
    0 < evariance (fun ω => (passageTime ω 0 z : ℝ)) P := by
  obtain ⟨b, hb, hbmass, _⟩ := exists_fewHeavy_bound F hatom
  obtain ⟨a, ha, hab⟩ := exists_between hb
  have hamass : 0 < F (Iic a) := by
    have hreal := reg_measure_Iic_pos_of_minWeight_lt F ha
    exact pos_iff_ne_zero.mpr fun h => hreal.ne' (by simp [Measure.real, h])
  obtain ⟨p, _, hp⟩ := exists_isPath_length_eq_l1Dist 0 z
  let d := l1Dist 0 z
  have hd : 0 < d := by
    by_contra! h
    have hnil : p.Nil := SimpleGraph.Walk.length_eq_zero_iff.mp (hp.trans (Nat.eq_zero_of_le_zero
      h))
    exact hz hnil.eq.symm
  let E : Set (Config 1) := ⋂ e ∈ walkEdges p, (fun ω : Config 1 => ω e) ⁻¹' Iic a
  let G : Set (Config 1) := ⋂ e ∈ edgesNear 1 (d : ℝ), (fun ω : Config 1 => ω e) ⁻¹' Ici b
  have hE : 0 < P E := regAssembly_measure_cylinder_pos hP _ measurableSet_Iic hamass
  have hG : 0 < P G := regAssembly_measure_cylinder_pos hP _ measurableSet_Ici hbmass
  apply pos_iff_ne_zero.mpr
  intro hzvar
  let X := fun ω => (passageTime ω 0 z : ℝ)
  have hc : X =ᵐ[P] fun _ => P[X] :=
    (evariance_eq_zero_iff (measurable_passageTime_real 0 z).aemeasurable).mp hzvar
  obtain ⟨ω, hω, hωc⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hE.ne' (ae_restrict_of_ae hc)
  obtain ⟨η, hη, hηc⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hG.ne' (ae_restrict_of_ae hc)
  have hlo : passageTime ω 0 z ≤ (d : ℝ≥0) * a := by
    change passageTime ω 0 z ≤ (l1Dist 0 z : ℝ≥0) * a
    rw [← hp]
    exact (passageTime_le_walkCost ω p).trans
      (regAssembly_walkCost_le p ω a fun e he => mem_iInter₂.mp hω e he)
  have hhi : (d : ℝ≥0) * b ≤ passageTime η 0 z :=
    regAssembly_passageTime_ge_of_edgesNear fun e he => mem_iInter₂.mp hη e he
  have hlt : (d : ℝ) * a < (d : ℝ) * b :=
    mul_lt_mul_of_pos_left (NNReal.coe_lt_coe.mpr hab) (by exact_mod_cast hd)
  have hlo' : X ω ≤ (d : ℝ) * a := by exact_mod_cast hlo
  have hhi' : (d : ℝ) * b ≤ X η := by exact_mod_cast hhi
  exact hlt.not_ge (hhi'.trans (hηc.trans hωc.symm).le |>.trans hlo')

end FPPLattice
