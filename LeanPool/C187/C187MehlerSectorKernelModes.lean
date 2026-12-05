/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187MehlerTensorEigenfunction

/-! The literal configuration kernel pairing determines its action on signed modes. -/

@[expose] public section

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

namespace C187.PassB

variable {N M : ℕ} {ωx ωy t : ℝ}
local notation "X" => Configuration N M
local notation "State" => ConfigurationL2 N M
local notation "Cfg" => (Fin (N + M) → C187.Occupation.Orbital)

/-- The bounded integral operator inherits the exact signed-mode eigenvalues
from the scalar kernel action, with the same L² classes as the native spectrum. -/
theorem configuration_kernel_signed_mode_apply
    (K : ℝ → ℝ → ℝ → ℝ)
    (hScalar : ∀ (axis : Fin 2) (n : ℕ) (x : ℝ),
      let ω := hermiteAxisFrequency ωx ωy axis
      Integrable (fun y => K ω x y * normalizedHermiteOrbital ω n y) volume ∧
        (∫ y, K ω x y * normalizedHermiteOrbital ω n y) =
          Real.exp (-t * (((n : ℝ) + 1 / 2) * ω)) * normalizedHermiteOrbital ω n x)
    (S : State →L[ℝ] State)
    (hPair : ∀ f g : State, ⟪S f, g⟫_ℝ =
      ∫ x : X, (∫ y : X, configurationAxisProductKernel ωx ωy K x y * f y) * g x) :
    let φ := fun j n => normalizedHermiteOrbital (hermiteAxisFrequency ωx ωy j) n
    ∀ (hc : ∀ j n, Continuous (φ j n)) (hf : ∀ j n, MemLp (φ j n) 2 volume) (a : Cfg),
      S (signedOccupationSum hc hf a) =
        Real.exp (-t * labeledOccupationEnergy ωx ωy a) • signedOccupationSum hc hf a := by
  intro φ hc hf a
  let u : State := signedOccupationSum hc hf a
  let E := labeledOccupationEnergy ωx ωy a
  let wave : X → ℝ := signedOccupationWavefunction φ a
  let c := Real.exp (-t * E)
  have hu : (u : X → ℝ) =ᵐ[volume] wave := signedOccupationSum_ae hc hf a
  have hKernel (x : X) : (∫ y : X, configurationAxisProductKernel ωx ωy K x y * u y) = c * wave
      x := by
    have hExact := (configurationAxisProductKernel_signedHermiteOccupation ωx ωy t K hScalar a x).2
    exact (integral_congr_ae (hu.mono fun y hy => congrArg (configurationAxisProductKernel ωx
        ωy K x y * ·) hy)).trans hExact
  apply ext_inner_right (𝕜 := ℝ)
  intro g
  refine (hPair u g).trans ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c u, hu] with x hx hw
  change (∫ y : X, configurationAxisProductKernel ωx ωy K x y * u y) * g x =
    inner ℝ ((c • u : State) x) (g x)
  rw [hKernel, Real.inner_apply]
  exact congrArg (· * g x) (hx.trans (congrArg (c * ·) hw)).symm

end C187.PassB
