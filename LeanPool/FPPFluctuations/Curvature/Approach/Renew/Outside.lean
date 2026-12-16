/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Approach.Renew.Renewal
import LeanPool.FPPFluctuations.Curvature.Approach.Renew.Scales
import LeanPool.FPPFluctuations.Curvature.Approach.Renew.Probability
import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.API
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! Conditional probability of an approach and its box test at a regular radius (pl:4184–4192). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice CurvatureVariance.Infra.FPP

/-- (o:out) (pl:4184–4192): for every family of tests `G` reading only the weights of their boxes
with
probability at least `9/10` (large `n, ρ`), at a regular radius of an encounter
`E[1_{E_z(C₀) ∩ G_z} | ℋ_z] ≥ 1/2` for every `C₀ ≥ C₀*` (boxes at length `Tr`, `T = T₀ + 2`). -/
theorem condOutside_approach_ge_half_of_regularRadius_of_inputs
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (lam₁ lam₂ υ A₀ : ℝ) (hlam₁ : 0 < lam₁)
    (hlam₁₂ : lam₁ < lam₂) (hlam₂ : lam₂ < 1 / 20) (hυ : 0 < υ) (hυ' : υ < lam₁ / 2)
    (hA₀ : 1 ≤ A₀) (T₀ : ℕ) (hT₀ : 4 ≤ T₀) (D₀ α Creg D CD : ℝ) (hD₀ : 1 ≤ D₀) (hα : 0 < α)
    (hCreg : 0 < Creg) (hD : 10 * ((T₀ : ℝ) + 2) < D) (hDC : 10 * Creg < D) (hCD : 0 < CD) :
    ∃ C₀s : ℝ, 10 ≤ C₀s ∧ ∀ C₀ : ℝ, C₀s ≤ C₀ →
    ∀ G : ℕ → ℝ → ℕ → ℤ → ℤ → Set (Config 1),
    (∀ k t ρ κ y, MeasurableSet (G k t ρ κ y) ∧
      IsDeterminedOutside (approachBoxEdges μ t (k ^ 19) ρ κ y)ᶜ (G k t ρ κ y)) →
    (∃ k₁ ρ₁ : ℕ, ∀ k : ℕ, k₁ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ ρ : ℕ, ρ₁ ≤ ρ → ∀ κ y : ℤ,
      ENNReal.ofReal (9 / 10) ≤ P (G k t ρ κ y)) →
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ (f g : Fin 2 → ℤ → EReal) (j : ℕ),
      ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₂) ≤ ((2 ^ j * k ^ 19 : ℕ) : ℝ) →
      ((2 ^ j * k ^ 19 : ℕ) : ℝ) ≤ ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁) →
      ∀ (i h : ℤ) (ω : Config 1),
      2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((i - i₀) * (k ^ 19 : ℕ) : ℤ) : ℝ) →
      2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((i₁ - i) * (k ^ 19 : ℕ) : ℤ) : ℝ) →
      (∀ J, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) →
      IsEncounter μ t (k ^ 19) i₀ i₁ f g (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
        (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) i h ω →
      IsRegularRadius F μ t (k ^ 19) i₀ i₁ f g (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
        (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) T₀ D₀ α Creg D CD (2 ^ j) i h ω →
      (1 / 2 : ℝ≥0∞) ≤ condOutside (fun _ : Edge 1 => F)
        (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D (gridCut (2 ^ j) i)
          (gridHeight μ t (k ^ 19) (2 ^ j) i h))
        (approachEvent μ t (k ^ 19) i₀ i₁ f g ((T₀ + 2) * 2 ^ j) C₀ (gridCut (2 ^ j) i)
            (gridHeight μ t (k ^ 19) (2 ^ j) i h) ∩
          G k t ((T₀ + 2) * 2 ^ j) (gridCut (2 ^ j) i) (gridHeight μ t (k ^ 19) (2 ^ j) i h)) ω :=
          by
  obtain ⟨_, _, C₀s, _, _, hC₀s, kR, hR⟩ :=
    renew_of_regularRadius_of_inputs h_scaleR_growth F hU P hP μ hμ lam₁ lam₂ υ A₀
      hlam₁ hlam₁₂ hlam₂ hυ hυ' hA₀ T₀ hT₀ D₀ α Creg D CD hD₀ hα hCreg hD hDC hCD
  obtain ⟨c, hc, hg⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  refine ⟨C₀s, hC₀s, ?_⟩
  intro C₀ hC₀ G hG hPprob
  obtain ⟨k₁, ρ₁, hPprob⟩ := hPprob
  obtain ⟨kS, hS⟩ := renew_eventually_scale_separation μ c A₀ lam₁ lam₂ υ hc hlam₂ hυ T₀ ρ₁ hg
  refine ⟨max k₁ (max kS kR), ?_⟩
  intro k hk t ht i₀ i₁ hi₀₁ hspan f g j hr₀ hr₁ i h ω hdist₀ hdist₁ hfin hEnc hReg
  simp only [max_le_iff] at hk
  let L : ℕ := k ^ 19
  let ρ : ℕ := 2 ^ j
  let T : ℕ := T₀ + 2
  let κ := gridCut ρ i
  let y := gridHeight μ t L ρ i h
  let S := resampleCylinderEdges μ t L ρ T D κ y
  let B := G k t (T * ρ) κ y
  let A : Set (Config 1) := {η | CylinderConnections μ t L ρ T D Creg CD κ y η ∧
    CylinderLowerBounds μ t L ρ T D Creg CD κ y η}
  let ν := fun _ : Edge 1 => F
  have ⟨_, hρ, hρ₁, hW, _, _, hWs, _⟩ := hS k hk.2.1 t ht ρ hr₀ hr₁
  have hBox : approachBoxEdges μ t L (T * ρ) κ y ⊆ S :=
    approachBoxEdges_subset_resampleCylinderEdges μ t L ρ T₀ hρ D hD
      (by simpa only [Nat.cast_mul] using hW)
      (by simpa only [T, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hWs) κ y
  have hT : 1 ≤ T := by dsimp only [T]; omega
  have hρ' : ρ₁ ≤ T * ρ := hρ₁.trans (Nat.le_mul_of_pos_left ρ (by omega))
  have hB : MeasurableSet B := (hG k t (T * ρ) κ y).1
  have hP' : ENNReal.ofReal (9 / 10) ≤ P B := hPprob k hk.1 t ht (T * ρ) hρ' κ y
  have hP_eq : P = Measure.infinitePi ν := IsIIDWeights.eq_infinitePi hP
  rw [hP_eq] at hP'
  have hB' : ENNReal.ofReal (9 / 10) ≤ condOutside ν S B ω :=
    (renew_condOutside_eq_measure ν hBox (hG k t (T * ρ) κ y).2 ω).ge.trans' hP'
  have hA : ENNReal.ofReal (9 / 10) ≤ condOutside ν S A ω := hReg.2.2.2
  apply renew_half_le_condOutside_of_two_tests ν S hB ω hA hB'
  intro ξ hξ
  change refill S ω ξ ∈ A ∩ B at hξ
  obtain ⟨⟨hcyl, hlow⟩, htest⟩ := hξ
  have hr := hR k hk.2.2 t ht i₀ i₁ hi₀₁ hspan f g j hr₀ hr₁ i h ω ξ
    hdist₀ hdist₁ hfin hEnc hReg hcyl hlow
  exact ⟨hr.2.1 C₀ hC₀, htest⟩

end FPPCurvature
