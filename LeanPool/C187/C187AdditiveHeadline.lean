/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187AdditiveLiteralInput
public import LeanPool.C187.C187AdditiveFormProjection
public import LeanPool.C187.C187AdditiveWalls
public import LeanPool.C187.C187PhysicalWallCount
public import LeanPool.C187.C187GroundProjection
public import LeanPool.C187.C187Eq11GroundCompactDerivative

/-! # Additive headline -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace C187.PassB

noncomputable section

variable {N M : ℕ}
local notation "X" => Configuration N M
local notation "State" => ConfigurationL2 N M
local notation "G" => SpeciesPermutations N M

private theorem longitudinalProjector_fixes_zero_ground {ωx ωy : ℝ} {u : State}
    (hu : ⇑u =ᵐ[volume] zeroCouplingWavefunction ωx ωy) :
    longitudinalProjector u = u := by
  apply longitudinalProjector_fixes_ae
  intro p
  have hp := (relabelLongitudinal p).measurePreserving.quasiMeasurePreserving.ae_eq_comp hu
  filter_upwards [hp, hu] with x hpx hx
  change u (relabelLongitudinal p x) = _ at hpx
  change u (relabelLongitudinal p x) = permutationSign p * u x
  rw [hpx, hx, Function.comp_apply, zeroCouplingWavefunction_longitudinal_sign]

private theorem continuous_longitudinalProjectorRep {f : X → ℝ} (hf : Continuous f) :
    Continuous (longitudinalProjectorRep f) := by
  unfold longitudinalProjectorRep
  apply continuous_const.mul
  exact continuous_finsetSum _ fun p _ ↦
    continuous_const.mul (hf.comp (relabelLongitudinal p).continuous)

private theorem longitudinal_sign_of_fixed_projector {ψ : State} {f : X → ℝ}
    (hf : Continuous f) (hae : f =ᵐ[volume] (⇑ψ))
    (hfix : longitudinalProjector ψ = ψ) :
    ∀ (p : G) x, f (relabelLongitudinal p x) = permutationSign p * f x := by
  have hproj := longitudinalProjector_ae hae.symm
  rw [hfix] at hproj
  have he := volume.eq_of_ae_eq (hae.trans hproj) hf (continuous_longitudinalProjectorRep hf)
  rw [he]
  exact longitudinalProjectorRep_sign f

/-- The additive branch on the literal physical form. The projection forces
longitudinal collision walls to vanish and nodal tiling counts the domains. -/
theorem additive_headline_with_zeroCoupling {ωx ωy : ℝ}
    (hN : 2 ≤ N) (hM : 2 ≤ M) (hx : 0 < ωx)
    (hy : ((max N M - 1 : ℕ) : ℝ) * ωx < ωy)
    {w : KatoPlane → ℝ} (hw : AEMeasurable w volume) (heven : ∀ᵐ z ∂volume, w (-z) = w z)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hAdd : ∃ F H : ℝ → ℝ, LocallyIntegrable F volume ∧ LocallyIntegrable H volume ∧
      ∀ᵐ z ∂volume, w z = F z.1 + H z.2) :
    ∃ rep : ℝ → X → ℝ,
      rep 0 = zeroCouplingWavefunction ωx ωy ∧
      Nat.card (NodalDomains (rep 0)) = N.factorial * M.factorial ∧
      IsContinuousPhysicalGroundBranch ωx ωy w rep ∧
      ∀ᶠ g in 𝓝 (0 : ℝ), Nat.card (NodalDomains (rep g)) = N.factorial * M.factorial := by
  obtain ⟨F,H,hFm,hHm,hF,_,_,_,hrep,_⟩ := exists_even_additive_physical_axisForms_ae hw heven
      hKato hAdd
  let W : KatoPlane → ℝ := fun z ↦ F z.1 + H z.2
  have hDom := @physicalFormDomain_congr_ae N M w W hrep ωx ωy
  have hForm (g : ℝ) : @physicalForm N M ωx ωy g w = physicalForm ωx ωy g W := by
    funext u v
    exact physicalForm_congr_ae hrep ωx ωy g u v
  obtain ⟨u,d,φ,E,E₁,rep,drep,hφ,_,h₀,_,_,hCont,hNear,_⟩ :=
    exists_physical_compact_ground_coefficient hw heven hKato hN hM hx hy 1 (by norm_num)
  have hu : (⇑u) =ᵐ[volume] zeroCouplingWavefunction ωx ωy := by
    have hs := (hNear.mono fun _ h ↦ h.2.2).self_of_nhds
    rw [h₀, hφ.at_zero] at hs
    exact hs.symm
  have huFix := longitudinalProjector_fixes_zero_ground hu
  have hy₀ : 0 < ωy := lt_of_le_of_lt (mul_nonneg (by positivity) hx.le) hy
  refine ⟨rep, h₀, h₀.symm ▸ zeroCouplingWavefunction_nodalCount hx hy₀, ?_, ?_⟩
  · exact hNear.mono fun g hg ↦ ⟨E g,φ g,hCont g,hg.2.2,hg.2.1⟩
  · filter_upwards [hNear] with g hg
    let ψ := φ g
    have hG : IsGappedPhysicalGroundState ωx ωy g W (E g) ψ := by
      have h := hg.2.1
      unfold IsGappedPhysicalGroundState at h ⊢
      rwa [hDom, hForm g] at h
    have hNZ : longitudinalProjector ψ ≠ 0 := by
      intro hzero
      have h := longitudinalProjector_adjoint u ψ
      rw [huFix, hzero, inner_zero_right] at h
      exact (ne_of_gt hg.1) h
    have hfix := ground_fixed_of_form_projection hG longitudinalProjector
      (fun _ hv ↦ longitudinalProjector_mem_physicalFormDomain hFm hHm hF hv)
      longitudinalProjector_idempotent longitudinalProjector_adjoint
      (fun _ hv _ hz ↦ longitudinalProjector_commutes_physicalForm g hFm hHm hF hv hz) hNZ
    have hsign := longitudinal_sign_of_fixed_projector (hCont g) hg.2.2 hfix
    exact physical_groundState_nodalCount_of_longitudinal_walls hg.2.1 (hCont g) hg.2.2
      (fun z hz ↦ eq_zero_on_longitudinal_walls_of_longitudinal_sign hsign hz)

end
end C187.PassB
