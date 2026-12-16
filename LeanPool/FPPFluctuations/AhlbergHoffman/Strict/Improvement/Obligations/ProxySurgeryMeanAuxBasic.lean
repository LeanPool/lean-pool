/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Detours
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Cylinder
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Perimeter independence and moments for `proxy_surgery_mean` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ProxySurgeryMean

theorem disjoint_perimeterEdges (u : ℤ × ℤ) {r s : ℕ} (hrs : r ≠ s) :
    Disjoint (perimeterEdges u r) (perimeterEdges u s) := by
  rw [Finset.disjoint_left]
  intro e he hf
  simp only [perimeterEdges, Finset.mem_union, Finset.mem_image, Finset.mem_Ico] at he hf
  rcases he with ((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
  all_goals
    rcases hf with ((⟨b, hb, hab⟩ | ⟨b, hb, hab⟩) | ⟨b, hb, hab⟩) | ⟨b, hb, hab⟩
    all_goals
      first
      | have h := hEdge_injective hab; simp only [Prod.mk.injEq] at h; omega
      | have h := vEdge_injective hab; simp only [Prod.mk.injEq] at h; omega
      | exact hEdge_ne_vEdge _ _ hab
      | exact hEdge_ne_vEdge _ _ hab.symm

theorem measurable_perimeterCost (u : ℤ × ℤ) (r : ℕ) :
    Measurable fun ω : Config => perimeterCost ω u r := by
  exact Finset.measurable_sum _ (fun _ _ => measurable_pi_apply _)

theorem measurable_perimeterCost_cylinder (u : ℤ × ℤ) (r : ℕ) :
    Measurable[cylinderEvents (perimeterEdges u r)]
      (fun ω : Config => (perimeterCost ω u r : ℝ≥0∞)) := by
  apply Shape.measurable_cylinderEvents_of_dependsOn
    (measurable_perimeterCost u r).coe_nnreal_ennreal
  intro ω ω' h
  exact congrArg (fun t : ℝ≥0 => (t : ℝ≥0∞))
    (Finset.sum_congr rfl fun e he => h e he)

theorem integral_perimeter (P : Measure Config) (F : Measure ℝ≥0)
    (hPF : IsIIDWeights P F) (u : ℤ × ℤ) (r : ℕ) :
    ∫⁻ ω, (perimeterCost ω u r : ℝ≥0∞) ∂P =
      (8 * r : ℕ) * ∫⁻ t, (t : ℝ≥0∞) ∂F := by
  simp only [perimeterCost, ENNReal.ofNNReal_finsetSum]
  rw [lintegral_finsetSum _ (fun e _ => (measurable_pi_apply e).coe_nnreal_ennreal)]
  simp only [(hPF.2 _).lintegral_comp measurable_coe_nnreal_ennreal.aemeasurable,
    Finset.sum_const, nsmul_eq_mul, card_perimeterEdges]

theorem integral_prod_perimeter (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) (hPF : IsIIDWeights P F) (u : ℤ × ℤ) (s : Finset ℕ) :
    ∫⁻ ω, ∏ r ∈ s, (perimeterCost ω u r : ℝ≥0∞) ∂P =
      ∏ r ∈ s, ∫⁻ ω, (perimeterCost ω u r : ℝ≥0∞) ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    rw [← ih]
    apply lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      (Mf := cylinderEvents (perimeterEdges u a))
      (Mg := cylinderEvents (⋃ r ∈ s, (perimeterEdges u r : Set Edge)))
      cylinderEvents_le_pi cylinderEvents_le_pi
    · apply Shape.indep_cylinderEvents hPF
      rw [Set.disjoint_iUnion₂_right]
      intro r hr
      exact_mod_cast disjoint_perimeterEdges u (show a ≠ r from fun h => ha (h ▸ hr))
    · exact measurable_perimeterCost_cylinder u a
    · apply Finset.measurable_prod
      intro r hr
      exact (measurable_perimeterCost_cylinder u r).mono
        (cylinderEvents_mono (Set.subset_biUnion_of_mem (u := fun r =>
          (perimeterEdges u r : Set Edge)) hr)) le_rfl

theorem moment_minPerimeter (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) (hPF : IsIIDWeights P F) (u : ℤ × ℤ) :
    ∫⁻ ω, (minPerimeterCost ω u : ℝ≥0∞) ^ 64 ∂P ≤
      (520 * ∫⁻ t, (t : ℝ≥0∞) ∂F) ^ 64 := by
  calc
    ∫⁻ ω, (minPerimeterCost ω u : ℝ≥0∞) ^ 64 ∂P ≤
        ∫⁻ ω, ∏ r ∈ perimeterRadii, (perimeterCost ω u r : ℝ≥0∞) ∂P := by
      apply lintegral_mono
      intro ω
      calc
        (minPerimeterCost ω u : ℝ≥0∞) ^ 64 =
            ∏ _r ∈ perimeterRadii, (minPerimeterCost ω u : ℝ≥0∞) := by
          rw [Finset.prod_const, card_perimeterRadii]
        _ ≤ _ := Finset.prod_le_prod fun r hr => by
          exact_mod_cast minPerimeterCost_le ω u hr
    _ = ∏ r ∈ perimeterRadii, ((8 * r : ℕ) : ℝ≥0∞) * ∫⁻ t, (t : ℝ≥0∞) ∂F := by
      rw [integral_prod_perimeter P F hPF]
      simp_rw [integral_perimeter P F hPF]
    _ ≤ ∏ _r ∈ perimeterRadii, (520 * ∫⁻ t, (t : ℝ≥0∞) ∂F) := by
      apply Finset.prod_le_prod
      intro r hr
      apply mul_le_mul_left
      have hr' : r ≤ 65 := (Finset.mem_Icc.mp hr).2
      exact_mod_cast (show 8 * r ≤ 520 by omega)
    _ = _ := by rw [Finset.prod_const, card_perimeterRadii]

end AhlbergHoffman.Strict.Improvement.ProxySurgeryMean
