/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalCompactCoefficient
public import LeanPool.C187.C187PhysicalGroundFormVariation

/-! Bind the compact reduced-form derivative and its normalized gapped ground state in the same
    branch. -/

@[expose] public section

open Filter MeasureTheory C187.Occupation
open scoped Topology InnerProductSpace NNReal

namespace C187.PassB

variable {N M : ℕ} {ωx ωy : ℝ}
local notation "X" => Configuration N M
local notation "State" => ConfigurationL2 N M
local notation "Graph" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy

attribute [local irreducible] oscillatorHilbertState in
/-- The pointwise first variation of the physical branch has the literal projected
pair forcing in its weak equation on the form graph. -/
def IsContinuousPhysicalGroundBranch (ωx ωy : ℝ) (w : KatoPlane → ℝ)
    (rep : ℝ → X → ℝ) : Prop :=
  ∀ᶠ g : ℝ in 𝓝 0, ∃ (E : ℝ) (ψ : State), Continuous (rep g) ∧
    rep g =ᵐ[volume] (ψ : X → ℝ) ∧ IsGappedPhysicalGroundState ωx ωy g w E ψ

attribute [local irreducible] oscillatorHilbertState in
/-- Keep the continuous ground branch with the weak variation through the same construction. -/
theorem exists_physical_compact_reduced_derivative_with_ground_and_branch {w : KatoPlane → ℝ}
    (hw : AEMeasurable w volume) (heven : ∀ᵐ z ∂volume, w (-z) = w z)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hN : 2 ≤ N) (hM : 2 ≤ M) (hx : 0 < ωx)
    (hy : ((max N M - 1 : ℕ) : ℝ) * ωx < ωy) (t : ℝ≥0) (ht : 0 < (t : ℝ)) :
    let E := sectorFillingEnergy ωx ωy (groundFilling N) (groundFilling M)
    ∃ (x₀ x₁ : Graph) (rep : ℝ → X → ℝ) (drep : X → ℝ),
      rep 0 = zeroCouplingWavefunction ωx ωy ∧
      (J x₀ : X → ℝ) =ᵐ[volume] rep 0 ∧
      IsGappedPhysicalGroundState ωx ωy 0 w E (J x₀) ∧
      drep =ᵐ[volume] (J x₁ : X → ℝ) ∧ Continuous drep ∧ ⟪J x₀, J x₁⟫_ℝ = 0 ∧
      (∀ (K : Set X) (hK : IsCompact K),
        let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
        ∃ (repK : ℝ → C(K, ℝ)) (dK : C(K, ℝ)),
          (∀ g k, repK g k = rep g k.val) ∧ (∀ k, dK k = drep k.val) ∧
          C187.HasQuadraticExpansion repK (repK 0) dK) ∧
      (∃ f : StrongDual ℝ Graph, (∀ y : Graph, f y = physicalPairFormValue w (J x₀) (J y)) ∧
        ∀ y : Graph, physicalForm ωx ωy 0 w (J x₁) (J y) - E * ⟪J x₁, J y⟫_ℝ =
          -(f y - f x₀ * ⟪J x₀, J y⟫_ℝ)) ∧
      IsContinuousPhysicalGroundBranch ωx ωy w rep := by
  have hCompact := @exists_physical_compact_ground_coefficient N M ωx ωy w hw heven hKato hN hM
      hx hy t ht
  obtain ⟨u, d, φ, energy, E₁, rep, drep, hφ, hE, hRep₀, hdAE, hdCont, hCont, hNear,
      hComp⟩ := hCompact
  have hGround : ∀ᶠ g in 𝓝 (0 : ℝ), IsGappedPhysicalGroundState ωx ωy g w (energy g) (φ g) :=
    hNear.mono fun _ hg => hg.2.1
  have hVariation := @physical_ground_form_variation N M ωx ωy w hw hKato φ u d energy
    (sectorFillingEnergy ωx ωy (groundFilling N) (groundFilling M)) E₁ hφ hE hGround
  obtain ⟨x₀, x₁, hx₀, hx₁, hOrth, _, f, hf, hWeak⟩ := hVariation
  have hAE₀ : rep 0 =ᵐ[volume] (u : X → ℝ) :=
    hφ.at_zero ▸ (hNear.mono fun _ hg => hg.2.2).self_of_nhds
  have hGround₀ : IsGappedPhysicalGroundState ωx ωy 0 w
      (sectorFillingEnergy ωx ωy (groundFilling N) (groundFilling M)) (J x₀) := by
    rw [hx₀, ← hφ.at_zero, ← hE.at_zero]
    exact hGround.self_of_nhds
  refine ⟨x₀, x₁, rep, drep, hRep₀, hx₀.symm ▸ hAE₀.symm, hGround₀, hx₁.symm ▸ hdAE, hdCont,
    (congrArg₂ (fun z k : State => ⟪z, k⟫_ℝ = 0) hx₀ hx₁).mpr hOrth, hComp, ⟨f, ?_, ?_⟩, ?_⟩
  · exact fun y => hx₀.symm ▸ hf y
  · intro y
    let Eqn (z k : State) : Prop :=
      physicalForm ωx ωy 0 w k (J y) -
        sectorFillingEnergy ωx ωy (groundFilling N) (groundFilling M) * ⟪k, J y⟫_ℝ =
          -(f y - f x₀ * ⟪z, J y⟫_ℝ)
    exact (congrArg₂ Eqn hx₀ hx₁).mpr (hWeak y)
  · exact hNear.mono fun g hg => ⟨energy g, φ g, hCont g, hg.2.2, hg.2.1⟩

end C187.PassB
