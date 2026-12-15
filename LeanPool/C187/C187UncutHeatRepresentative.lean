/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187UncutHeatPair
public import LeanPool.C187.C187LabeledHeatRepresentative
public import LeanPool.C187.C187BrownianPathL2
public import LeanPool.C187.C187PathJointMeasurable
public import LeanPool.C187.C187PhysicalKatoAdapter
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Identification of the literal uncut path representative in physical coordinates. -/

@[expose] public section

open Filter MeasureTheory
open scoped ContDiff InnerProductSpace NNReal Topology

namespace C187.PassB

variable {N M : ℕ} {ωx ωy : ℝ}

local notation "X" => Configuration N M
local notation "Z" => KatoConfiguration (N + M)
local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy
local notation "State" => ConfigurationL2 N M
local notation "Op" => State →L[ℝ] State

private theorem memLp_two_of_bounded_integrable {F : Z → ℝ} (hF : Continuous F)
    (hF₁ : Integrable F) {a : ℝ} (hBound : ∀ x, |F x| ≤ a) : MemLp F 2 volume := by
  refine (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2 ?_
  refine (hF₁.norm.const_mul a).mono'
    (hF.measurable.pow_const (2 : ℕ)).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, pow_two, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hBound x) (abs_nonneg _)

attribute [local irreducible] continuousConfigBrownianFeynmanKacValue
    compactResolventHeat oscillatorHilbertState in
/-- The literal signed Brownian expectation represents the actual trapped
heat for each admissible continuous terminal on the physical L² sector. -/
theorem exists_physical_uncut_heat_ae {w : KatoPlane → ℝ}
    (hw : Measurable w) (heven : ∀ᵐ z ∂volume, w (-z) = w z)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hx : 0 < ωx) (hy : 0 < ωy) (g : ℝ) :
    ∃ s > (0 : ℝ), ∃ (A : G →L[ℝ] G →L[ℝ] ℝ) (T : State →L[ℝ] G) (R : Op)
      (hPos : R.IsPositive) (hCompact : IsCompactOperator R),
      R = (J).comp T ∧ @trappedGraphPair N M ωx ωy g w s A ∧
      (∀ f y, A (T f) y = ⟪f, J y⟫_ℝ) ∧
      ∀ {F : Z → ℝ}, Continuous F → (∃ a : ℝ, ∀ x, |F x| ≤ a) → Integrable F →
        SeparatelyAntisymmetric (fun x : X => F (labeledPositions x)) →
        ∀ f : State, ((f : X → ℝ) =ᵐ[volume] fun x => F (labeledPositions x)) →
        ∀ t : ℝ≥0, 0 < (t : ℝ) →
          (fun x : X => continuousConfigBrownianFeynmanKacValue (labeledPositions x) t
            (fun a => boundedCutoffPathTrap (N + M) ωx ωy a + g * pairPotential w a) F)
            =ᵐ[volume] (@physicalCompactHeat N M R hPos hCompact s t f : X → ℝ) := by
  have hrel := physicalRelativePairBound_of_kato (N := N) (M := M) hw hKato
  have hExists := @exists_physical_uncut_heat_pair N M ωx ωy w hw heven hKato hrel hx hy g
  rcases hExists with ⟨s, hs, A, T, R, hPos, hCompact, hR, hA, hT, hpair⟩
  refine ⟨s, hs, A, T, R, hPos, hCompact, hR, hA, hT, ?_⟩
  intro F hF hBound hF₁ hSign f hf t ht
  let U := boundedCutoffPathTrap (N + M) ωx ωy
  let W (a : Z) := U a + g * pairPotential w a
  let P (a : Z) := continuousConfigBrownianFeynmanKacValue a t W F
  have hU : Continuous U := continuous_boundedCutoffPathTrap _ _ _
  have hW : Measurable W := hU.measurable.add ((measurable_pairPotential hw).const_mul g)
  have hP : Measurable P :=
    (measurable_brownianFeynmanKacValue_start_time hW hF.measurable).comp
      (measurable_id.prodMk measurable_const)
  obtain ⟨a, ha⟩ := hBound
  have hF₂ := memLp_two_of_bounded_integrable hF hF₁ ha
  obtain ⟨r, _, hK⟩ := memLp_continuousConfigBrownianFeynmanKacValue
    hw hKato hU (boundedCutoffPathTrap_nonneg (N + M) ωx ωy) g
  obtain ⟨hp, _⟩ := hK t ht F hF.measurable hF₂ hP
  apply ae_eq_of_labeledPosition_pairings (P := P) hp
  intro ψ hψ k hk
  exact hpair hF ⟨a, ha⟩ hF₁ hψ hSign f k hf hk t ht

end C187.PassB
