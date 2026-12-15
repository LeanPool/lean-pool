/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187CompactFirstVariation
public import LeanPool.C187.C187PhysicalCompactGroundTaylor
public import LeanPool.C187.C187ProtectedPhysicalPath

/-! The quadratic expansion uses the exact printed zero ray and the physical L² derivative. -/

@[expose] public section

open Filter MeasureTheory C187.Occupation
open scoped Topology InnerProductSpace NNReal

namespace C187.PassB

variable {N M : ℕ} {ωx ωy : ℝ}
local notation "X" => Configuration N M
local notation "State" => ConfigurationL2 N M

/-- The exact Eq. (8) has the printed pointwise initial wavefunction, and one shared
continuous coefficient on compacts representing the actual L² first variation. -/
theorem exists_physical_compact_ground_coefficient {w : KatoPlane → ℝ}
    (hw : AEMeasurable w volume) (heven : ∀ᵐ z ∂volume, w (-z) = w z)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hN : 2 ≤ N) (hM : 2 ≤ M) (hx : 0 < ωx)
    (hy : ((max N M - 1 : ℕ) : ℝ) * ωx < ωy) (t : ℝ≥0) (ht : 0 < (t : ℝ)) :
    ∃ (u d : State) (φ : ℝ → State) (energy : ℝ → ℝ) (E₁ : ℝ)
      (rep : ℝ → X → ℝ) (drep : X → ℝ),
      C187.HasQuadraticExpansion φ u d ∧
      C187.HasQuadraticExpansion energy (sectorFillingEnergy ωx ωy (groundFilling N)
          (groundFilling M)) E₁ ∧
      rep 0 = zeroCouplingWavefunction ωx ωy ∧ drep =ᵐ[volume] (d : X → ℝ) ∧ Continuous drep ∧
      (∀ g, Continuous (rep g)) ∧
      (∀ᶠ g : ℝ in 𝓝 0, 0 < ⟪u, φ g⟫_ℝ ∧
        IsGappedPhysicalGroundState ωx ωy g w (energy g) (φ g) ∧
        rep g =ᵐ[volume] (φ g : X → ℝ)) ∧
      ∀ (K : Set X) (hK : IsCompact K),
        let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
        ∃ (repK : ℝ → C(K, ℝ)) (dK : C(K, ℝ)),
          (∀ g k, repK g k = rep g k.val) ∧ (∀ k, dK k = drep k.val) ∧
          C187.HasQuadraticExpansion repK (repK 0) dK := by
  obtain ⟨u, d, φ, energy, E₁, rep, drep, hu, hφ, hE, hCont, hNear, hComp⟩ :=
    exists_physical_compact_ground_taylor hw heven hKato hN hM hx hy t ht
  have hAE : ∀ᶠ g in 𝓝 (0 : ℝ), rep g =ᵐ[volume] (φ g : X → ℝ) :=
    hNear.mono fun _ hg => hg.2.2
  have h₀ : rep 0 =ᵐ[volume] (u : X → ℝ) := hφ.at_zero ▸ hAE.self_of_nhds
  have hdCont : Continuous drep := by
    apply continuous_iff_continuousAt.mpr
    intro x
    let K := Metric.closedBall x 1
    have hK : IsCompact K := isCompact_closedBall x 1
    obtain ⟨_, dK, _, hdK, _⟩ := hComp K hK
    have hdOn : ContinuousOn drep K := continuousOn_iff_continuous_domRestrict.mpr
      (dK.continuous.congr hdK)
    exact hdOn.continuousAt (Metric.closedBall_mem_nhds x zero_lt_one)
  exact ⟨u, d, φ, energy, E₁, rep, drep, hφ, hE,
    Measure.eq_of_ae_eq (h₀.trans hu) (hCont 0) (continuous_zeroCouplingWavefunction N M ωx ωy),
    C187.ae_eq_compact_first_variation hφ hAE hComp, hdCont, hCont, hNear, hComp⟩

end C187.PassB
