/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187HarmonicMehlerMass
public import LeanPool.C187.C187HarmonicConfigurationKernel
public import LeanPool.C187.C187SignedOccupationNativeInverse
public import LeanPool.C187.C187SignedOccupationResolventHeat
public import LeanPool.C187.C187PhysicalHeatPairTypes

/-! Kernel identification for the same oscillator heat that occurs in Eq. (9). -/

@[expose] public section

open MeasureTheory
open scoped NNReal InnerProductSpace

namespace C187.PassB

variable {N M : ℕ} {ωx ωy s : ℝ}
local notation "X" => Configuration N M
local notation "State" => ConfigurationL2 N M
local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy
local notation "Op" => State →L[ℝ] State
local notation "I" => (Fin (N + M) → C187.Occupation.Orbital)

attribute [local irreducible] oscillatorHilbertState physicalCompactHeat in
/-- On the separate antisymmetric sector, the exact trapped zero-coupling
spectral heat has the literal all-coordinate harmonic Mehler pairing. -/
theorem native_zero_coupling_heat_eq_harmonicMehler {w : KatoPlane → ℝ}
    (hrel : PhysicalRelativePairBound N M w) (hx : 0 < ωx) (hy : 0 < ωy) (hs : 0 < s)
    (A : G →L[ℝ] G →L[ℝ] ℝ) (T : State →L[ℝ] G) (R : Op)
    (hR : R = (J).comp T) (hA : @trappedGraphPair N M ωx ωy 0 w s A)
    (hT : ∀ f y, A (T f) y = ⟪f, J y⟫_ℝ)
    (hPos : R.IsPositive) (hCompact : IsCompactOperator R) (t : ℝ≥0) (ht : 0 < (t : ℝ)) :
    ∀ f : State, f ∈ antisymmetricConfigurationSubmodule N M → ∀ g : State,
      ⟪@compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s t f, g⟫_ℝ =
        ∫ x : X, (∫ y : X, configurationHarmonicMehler ωx ωy t x y * f y) * g x := by
  have hω (j : Fin 2) : 0 < hermiteAxisFrequency ωx ωy j := by
    unfold hermiteAxisFrequency
    split_ifs <;> assumption
  obtain ⟨K, hPair⟩ := exists_configurationHarmonicMehler_operator (N := N) (M := M) ωx ωy t
    (fun j x y => harmonicMehlerAxis_symm (hω j) ht x y)
    (fun j x => harmonicMehlerAxis_rowMass_le_two (hω j) ht x)
  let φ := fun j n => normalizedHermiteOrbital (hermiteAxisFrequency ωx ωy j) n
  have hc (j : Fin 2) (n : ℕ) : Continuous (φ j n) :=
    (normalizedHermiteOrbital_contDiff (hermiteAxisFrequency ωx ωy j) n).continuous
  have hf (j : Fin 2) (n : ℕ) : MemLp (φ j n) 2 volume :=
    (memLp_congr_ae (normalizedHermiteLp_ae _ (hω j) n)).mp (Lp.memLp (normalizedHermiteLp _
        (hω j) n))
  have hInv (a : I) : R (signedOccupationSum hc hf a) =
      (labeledOccupationEnergy ωx ωy a + s)⁻¹ • signedOccupationSum hc hf a :=
    nativeZeroCouplingInverse_apply_signedHermite (N := N) (M := M) hrel hx hy hs hR hA hT hc hf a
  have hEigen (a : I) : K (signedOccupationSum hc hf a) =
      Real.exp (-((t : ℝ) * labeledOccupationEnergy ωx ωy a)) • signedOccupationSum hc hf a := by
    simpa only [neg_mul] using
      configuration_kernel_signed_mode_apply (N := N) (M := M) (ωx := ωx) (ωy := ωy) (t := t)
        (fun ω => harmonicMehlerAxis ω t) (fun j n x => harmonicMehlerAxis_normalizedHermite
            (hω j) ht n x)
        K hPair hc hf a
  have hMatch := compactResolventHeat_eqOn_sector_of_signedHermite (N := N) (M := M)
    hx hy hs hc hf R hCompact hPos.isSymmetric t K hInv hEigen
  intro f hSector g
  exact (congrArg (fun u : State => ⟪u, g⟫_ℝ) (hMatch hSector)).trans (hPair f g)

end C187.PassB
