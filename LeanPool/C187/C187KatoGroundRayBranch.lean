/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalKatoBranch
public import LeanPool.C187.C187PhysicalGroundRay
public import LeanPool.C187.C187ExpansionTendsto
public import LeanPool.C187.C187CompactComplementBound

/-! The actual near-zero variational ground-state ray and its expansion. -/

@[expose] public section

open Filter MeasureTheory C187.Occupation
open scoped Topology InnerProductSpace

namespace C187.PassB

/-- A normalized physical form ground state, with a unique minimizing ray
and a positive Rayleigh gap on its orthogonal complement. -/
def IsGappedPhysicalGroundState {N M : ℕ} (ωx ωy g : ℝ) (w : KatoPlane → ℝ)
    (E : ℝ) (ψ : ConfigurationL2 N M) : Prop :=
  ψ ∈ physicalFormDomain ωx ωy w ∧ ‖ψ‖ = 1 ∧
  (∀ v : ConfigurationL2 N M, v ∈ physicalFormDomain ωx ωy w →
    physicalForm ωx ωy g w ψ v = E * ⟪ψ, v⟫_ℝ) ∧
  (∀ v : ConfigurationL2 N M, v ∈ physicalFormDomain ωx ωy w →
    E * ‖v‖ ^ 2 ≤ physicalForm ωx ωy g w v v) ∧
  (∀ v : ConfigurationL2 N M, v ∈ physicalFormDomain ωx ωy w →
    (physicalForm ωx ωy g w v v = E * ‖v‖ ^ 2 ↔ ∃ c : ℝ, v = c • ψ)) ∧
  ∃ Δ : ℝ, 0 < Δ ∧ ∀ v : ConfigurationL2 N M, v ∈ physicalFormDomain ωx ωy w →
    ⟪ψ, v⟫_ℝ = 0 → (E + Δ) * ‖v‖ ^ 2 ≤ physicalForm ωx ωy g w v v

/-- Under the printed Kato and trapping hypotheses, the physical quadratic form
has a unique ground-state ray for both signs near zero. The oriented normalized
ground state and ground energy have their printed zero-coupling values and
first-order expansions with quadratic remainders in L² and ℝ, respectively. -/
theorem exists_physicalKatoGroundRayBranch {N M : ℕ} {w : KatoPlane → ℝ}
    (hw : AEMeasurable w volume) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {ωx ωy : ℝ} (hN : 2 ≤ N) (hM : 2 ≤ M) (hx : 0 < ωx)
    (hy : ((max N M - 1 : ℕ) : ℝ) * ωx < ωy) :
    ∃ (u φ₁ : ConfigurationL2 N M) (φ : ℝ → ConfigurationL2 N M)
      (E : ℝ → ℝ) (E₁ : ℝ),
      (⇑u) =ᵐ[volume] zeroCouplingWavefunction ωx ωy ∧
      C187.HasQuadraticExpansion φ u φ₁ ∧
      C187.HasQuadraticExpansion E (sectorFillingEnergy ωx ωy (groundFilling N) (groundFilling
          M)) E₁ ∧
      ∀ᶠ g : ℝ in 𝓝 0, 0 < ⟪u, φ g⟫_ℝ ∧ IsGappedPhysicalGroundState ωx ωy g w (E g) (φ g) := by
  let wₘ := hw.mk w
  have hKatoₘ : Tendsto (planarKato wₘ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    change Tendsto (planarKato (hw.mk w)) (𝓝[>] (0 : ℝ)) (𝓝 0)
    rwa [← planarKato_congr_ae hw.ae_eq_mk]
  have hRel : PhysicalRelativePairBound N M wₘ :=
    physicalRelativePairBound_of_kato hw.measurable_mk hKatoₘ
  obtain ⟨s, _, R, _, u, φ₁, φ, E₁, hR, hPos, hu, hφ, hE, hNear⟩ :=
    exists_physicalKatoSimpleBranch hw.measurable_mk.aemeasurable hKatoₘ hN hM hx hy
  have hNorm : Tendsto (fun g ↦ ‖R g‖) (𝓝 0) (𝓝 ‖R 0‖) :=
    continuous_norm.continuousAt.tendsto.comp hR.tendsto_at_zero
  have hMem : ‖R 0‖ ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr hPos
  have hNormPos : ∀ᶠ g in 𝓝 0, 0 < ‖R g‖ :=
    hNorm (isOpen_Ioi.mem_nhds hMem)
  have hDom := physicalFormDomain_congr_ae (N := N) (M := M) hw.ae_eq_mk ωx ωy
  have hForm (g : ℝ) : physicalForm (N := N) (M := M) ωx ωy g w =
      physicalForm ωx ωy g wₘ := funext fun v₁ ↦ funext fun v₂ ↦
    physicalForm_congr_ae hw.ae_eq_mk ωx ωy g v₁ v₂
  refine ⟨u, φ₁, φ, (fun g ↦ ‖R g‖⁻¹ - s), E₁, hu, hφ, hE, ?_⟩
  filter_upwards [hNear, hNormPos] with g hNearG hPosG
  rcases hNearG with ⟨hUnit, hOrient, hEig, hSimple, hCompact, hSymm, hPositive, hCoerc, hWeak⟩
  have hEquation : PhysicalWeakResolventEquation ωx ωy g wₘ s (R g) :=
    fun f ↦ ⟨(hWeak f).1, (hWeak f).2.1⟩
  obtain ⟨hMembership, hNormOne, hMode, hBound, hRay⟩ :=
    physicalGroundRay_of_topInverseEigenpair hw.measurable_mk hRel hEquation hCoerc
      hUnit hPosG hEig hSimple
  obtain ⟨b, hb, hbR, hComplement⟩ := SimpleTop.exists_complement_norm_bound
    hCompact hSymm hPositive hPosG hUnit hEig hSimple
  have hInv : ‖R g‖⁻¹ < b⁻¹ := (inv_lt_inv₀ hPosG hb).mpr hbR
  rw [IsGappedPhysicalGroundState, hDom, hForm g]
  refine ⟨hOrient, hMembership, hNormOne, hMode, hBound, hRay,
    b⁻¹ - ‖R g‖⁻¹, sub_pos.mpr hInv, ?_⟩
  intro v hv hOrtho
  have hBoundV := physicalRayleighBound_of_inverseBound
    hw.measurable_mk hRel hEquation hCoerc hv (inv_pos.mpr hb)
    (by simpa only [inv_inv] using hComplement v hOrtho)
  have hEshift : ‖R g‖⁻¹ - s + (b⁻¹ - ‖R g‖⁻¹) = b⁻¹ - s := by ring
  rw [hEshift]
  exact hBoundV.1

end C187.PassB
