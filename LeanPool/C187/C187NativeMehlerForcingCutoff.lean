/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187NativeHarmonicMehler
public import LeanPool.C187.C187MehlerForcingSector
public import LeanPool.C187.C187ResolventHeatFactor

/-! Exact harmonic heat on the bounded L² approximations of the physical forcing. -/

@[expose] public section

open Filter MeasureTheory InnerProductSpace
open scoped Topology NNReal InnerProductSpace

namespace C187.PassB

variable {N M : ℕ} {ωx ωy s : ℝ}
local notation "X" => Configuration N M
local notation "State" => ConfigurationL2 N M
local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy
local notation "Op" => State →L[ℝ] State

attribute [local irreducible] oscillatorHilbertState compactResolventHeat in
/-- The exact unshifted native heat on every bounded physical forcing approximant
has the literal oscillator Mehler pairing, with convergence of the inputs in the
actual form dual. The representative convention is the same as in Eq. (11). -/
theorem exists_native_harmonic_forcing_cutoff {w : KatoPlane → ℝ} (hw : Measurable w)
    (heven : ∀ᵐ z ∂volume, w (-z) = w z) (hrel : PhysicalRelativePairBound N M w)
    (hx : 0 < ωx) (hy : 0 < ωy) (hs : 0 < s)
    (A : G →L[ℝ] G →L[ℝ] ℝ) (T : State →L[ℝ] G) (R : Op)
    (hR : R = (J).comp T) (hA : @trappedGraphPair N M ωx ωy 0 w s A)
    (hT : ∀ f y, A (T f) y = ⟪f, J y⟫_ℝ)
    (hPos : R.IsPositive) (hCompact : IsCompactOperator R)
    (x₀ : G) (f : StrongDual ℝ G)
    (hf : ∀ y : G, f y = physicalPairFormValue w (J x₀) (J y)) :
    ∃ F : ℕ → State,
      (∀ n, (F n : X → ℝ) =ᵐ[volume] fun q => if |configurationPairWeight w q| ≤ (n : ℝ)
        then configurationPairWeight w q * J x₀ q else 0) ∧
      (∀ n, F n ∈ antisymmetricConfigurationSubmodule N M) ∧
      Tendsto (fun n => (toDual ℝ State (F n)).comp J) atTop (𝓝 f) ∧
      ∀ (t : ℝ≥0), 0 < (t : ℝ) → ∀ n (g : State),
        ⟪@compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s t (F n), g⟫_ℝ =
          ∫ x : X, (∫ y : X, configurationHarmonicMehler ωx ωy t x y * F n y) * g x := by
  obtain ⟨F, hF, hLimit⟩ := @exists_physical_forcing_cutoff N M ωx ωy w hw hrel x₀ f hf
  have hSector (n : ℕ) : F n ∈ antisymmetricConfigurationSubmodule N M :=
    @physical_forcing_cutoff_mem_sector N M ωx ωy w hw heven hrel x₀ n (F n) (hF n)
  refine ⟨F, hF, hSector, hLimit, fun t ht n g => ?_⟩
  exact @native_zero_coupling_heat_eq_harmonicMehler N M ωx ωy s w hrel hx hy hs A T R
    hR hA hT hPos hCompact t ht (F n) (hSector n) g

attribute [local irreducible] oscillatorHilbertState compactResolventHeat in
/-- Every positive-time native spectral heat image remains in the physical
sector, because the heat factors through the actual oscillator graph. -/
theorem native_positive_heat_mem_sector {w : KatoPlane → ℝ} (hrel : PhysicalRelativePairBound N M w)
    (T : State →L[ℝ] G) (R : Op) (hR : R = (J).comp T) (hPos : R.IsPositive)
    (hCompact : IsCompactOperator R) (t : ℝ≥0) (ht : 0 < (t : ℝ)) (f : State) :
    @compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s t f ∈
      antisymmetricConfigurationSubmodule N M := by
  obtain ⟨D, hD⟩ := @exists_compactResolventHeat_factor State _ _ _ R hCompact hPos.isSymmetric
      s t ht
  have hEq : @compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s t f = J (T (D f)) :=
    (congrArg (fun P : Op => P f) hD).symm.trans (congrArg (fun P : Op => P (D f)) hR)
  have hMem : J (T (D f)) ∈ antisymmetricConfigurationSubmodule N M :=
    (mem_antisymmetricConfigurationSubmodule _).2 (oscillatorHilbertState_mem_formDomain hrel
        (T (D f))).2.2.2
  exact hEq ▸ hMem

end C187.PassB
