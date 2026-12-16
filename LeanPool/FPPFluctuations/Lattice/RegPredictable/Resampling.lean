/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.RegPredictable.Heavy
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! The two-sample identity for a centered coordinate test with a predictable multiplier. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open CurvatureVariance.Infra.FPP CurvatureVariance.Infra.EfronStein
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem reg_integral_comp_preserving {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f : A → B} {g : B → ℝ}
    (hf : MeasurePreserving f μ ν) (hg : AEStronglyMeasurable g ν) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← hf.map_eq] at hg ⊢
  exact (integral_map hf.measurable.aemeasurable hg).symm

/-- The probability law of replacing one coordinate by that of an independent copy. -/
theorem reg_measurePreserving_resample_edge (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) (e : Edge 1) :
    MeasurePreserving (fun q : Config 1 × Config 1 => resample ({e}ᶜ : Set (Edge 1)) q.1 q.2)
      (P.prod P) P := by
  classical
  rw [IsIIDWeights.eq_infinitePi hP]
  simpa only [update_eq_resample] using measurePreserving_update_pair (fun _ : Edge 1 => F) e

/-- The centered test has two zero cross integrals under a single-coordinate exchange. -/
theorem reg_integral_resampled_diff (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (v : ℝ≥0) (e : Edge 1) (X : Config 1 → ℝ) (hX : Integrable X P) :
    let U := fun q : Config 1 × Config 1 => resample ({e}ᶜ : Set (Edge 1)) q.1 q.2
    let B := regCenteredWeight F v e
    let D := fun q : Config 1 × Config 1 => (X q.1 - X (U q)) * (B q.1 - B q.2)
    Integrable D (P.prod P) ∧
      (∫ q, D q ∂P.prod P) = 2 * ∫ ω, X ω * B ω ∂P := by
  intro U B D
  let M := P.prod P
  let S := fun q : Config 1 × Config 1 => (U q, U q.swap)
  have hS : MeasurePreserving S M M := by
    dsimp only [M]
    rw [IsIIDWeights.eq_infinitePi hP]
    exact measurePreserving_swap_outside (fun _ : Edge 1 => F) {e}ᶜ
  have hU : MeasurePreserving U M P := reg_measurePreserving_resample_edge F P hP e
  have hBU (q : Config 1 × Config 1) : B (U q) = B q.2 := by
    dsimp only [B, regCenteredWeight, U]
    rw [reg_resample_edge]
  have hXm : Integrable (fun q : Config 1 × Config 1 => X q.1) M :=
    measurePreserving_fst.integrable_comp_of_integrable hX
  have hXu : Integrable (fun q => X (U q)) M := hU.integrable_comp_of_integrable hX
  have hBm := reg_measurable_centeredWeight F v e
  have hB := reg_norm_centeredWeight_le F v e
  have hmul {Z : Config 1 × Config 1 → ℝ} (hZ : Integrable Z M) :
      Integrable (fun q => Z q * B q.1) M ∧ Integrable (fun q => Z q * B q.2) M :=
    ⟨reg_integrable_mul_of_norm_le hZ (hBm.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun q => hB q.1),
      reg_integrable_mul_of_norm_le hZ (hBm.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun q => hB q.2)⟩
  have hdiag : (∫ q, X q.1 * B q.1 ∂M) = ∫ ω, X ω * B ω ∂P :=
    reg_integral_comp_preserving measurePreserving_fst
      (hX.aestronglyMeasurable.mul hBm.aestronglyMeasurable)
  have hdiag' : (∫ q, X (U q) * B q.2 ∂M) = ∫ ω, X ω * B ω ∂P := by
    simp_rw [← hBU]
    exact reg_integral_comp_preserving hU (hX.aestronglyMeasurable.mul hBm.aestronglyMeasurable)
  have hcross : (∫ q, X q.1 * B q.2 ∂M) = 0 := by
    rw [integral_prod_mul, reg_integral_centeredWeight F P hP v e, mul_zero]
  have hcross' : (∫ q, X (U q) * B q.1 ∂M) = 0 := by
    have h := reg_integral_comp_preserving hS (g := fun q => X q.1 * B q.2)
      (hmul hXm).2.aestronglyMeasurable
    simpa only [S, hBU, Prod.swap, hcross] using h
  have hd : D = ((fun q => X q.1 * B q.1) - (fun q => X q.1 * B q.2)) -
      ((fun q => X (U q) * B q.1) - (fun q => X (U q) * B q.2)) := by
    funext q
    dsimp only [D, Pi.sub_apply]
    ring
  rw [hd]
  have h₁ := (hmul hXm).1
  have h₂ := (hmul hXm).2
  have h₃ := (hmul hXu).1
  have h₄ := (hmul hXu).2
  refine ⟨(h₁.sub h₂).sub (h₃.sub h₄), ?_⟩
  rw [integral_sub' (h₁.sub h₂) (h₃.sub h₄), integral_sub' h₁ h₂, integral_sub' h₃ h₄,
    hdiag, hdiag', hcross, hcross']
  ring

end FPPLattice
