/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149NoisyProfileIndexTransport
public import LeanPool.C149.C149LiteralHPhysicalLower
public import LeanPool.C149.C149AnchorPhysicalUpper
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! Matched actual physical anchor limit, fixed native controls only.
The ordered helper-coordinate transport joins NEW35's literal-H lower with
NEW37's same-physical-rank upper. The same SourceNoise families and arbitrary
real-time x(T)/T→1 are retained. No profile equality or convergence is assumed.
This is the supported full-coherent exact/budget physical profile at xi=1;
no general-xi equality, faithful-only profile equality, finite-noise maximizer,
repeated-helper all-input theorem or convergence rate is claimed. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
namespace C149.DRE44.AnchorPhysicalLimit
open C149.DRE44.PhysicalProfileSupremum
open C149.DRE44.NoisyProfileIndexTransport
open C149.DRE41.FixedOutputUmegaki
open C149.TwoEigenvalueGeometricWrapper
open C149DRE43AnchorScalar

/-- SourceNoise is eventual: it provides exactly the preparation PSD tail
needed for actual finite-time value-set equality, without all-time PSD. -/
theorem sourceNoise_qubit_values_eventually_eq
    (p q c alpha beta kappa K : ℝ)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (mode : InputMode) (x : ℝ → ℝ) :
    ∀ᶠ T : ℝ in atTop,
      noisyOutputValues (sigma0 T) (sigma1 T) (repeatedHelper 1 p q) mode (x T) =
      noisyOutputValues (sigma0 T) (sigma1 T) (C149.DRE44OnePlane.tau p q) mode (x T) := by
  filter_upwards [hnoise] with T hT
  exact qubit_noisyOutputValues_eq p q (sigma0 T) (sigma1 T) hT.1 hT.2.1 mode (x T)

theorem sourceNoise_qubit_profile_eventually_eq
    (p q c alpha beta kappa K : ℝ)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (mode : InputMode) (x : ℝ → ℝ) :
    (fun T => noisyProfile (sigma0 T) (sigma1 T) (repeatedHelper 1 p q) mode (x T)) =ᶠ[atTop]
    (fun T => noisyProfile (sigma0 T) (sigma1 T) (C149.DRE44OnePlane.tau p q) mode (x T)) := by
  filter_upwards [sourceNoise_qubit_values_eventually_eq p q c alpha beta kappa K
    sigma0 sigma1 hnoise mode x] with T hT
  exact congrArg sSup hT

/-- Actual qubit normalized profile lower at the literal H(1)=V anchor. -/
theorem physical_profile_anchor_liminf
    (mode : InputMode)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 1)) :
    (anchorValue:EReal) ≤ Filter.liminf
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T:EReal)) atTop := by
  have h := C149.DRE44.LiteralHPhysicalLower.literalH_physical_profile_liminf
    (4/5) (1/5) (1/2) 1 2 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) sigma0 sigma1 hkappa hK hnoise x hx mode
  have he : max ((1-(1/2:ℝ)^2)*min 1 2)
      (C149.DRE44.QubitPhysicalProfileLower.angleMaximum (4/5) (1/5) (1/2) 1 2 1) =
      anchorValue := by
    convert C149.DRE44.FixedAnchorSupport.H_at_anchor using 1
    norm_num [C149.DRE44.FixedAnchorSupport.H]
  rwa [he] at h

/-- The accepted upper is expressed in the identical Fin2 helper coordinates
as the actual literal-H lower, on precisely the same valid noise tail. -/
theorem physical_profile_anchor_limsup
    (mode : InputMode)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 1)) :
    Filter.limsup
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T:EReal)) atTop ≤ (anchorValue:EReal) := by
  have he : (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (repeatedHelper 1 (4/5) (1/5)) mode (x T)/T:EReal)) =ᶠ[atTop]
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T:EReal)) := by
    filter_upwards [sourceNoise_qubit_profile_eventually_eq
      (4/5) (1/5) (1/2) 1 2 kappa K sigma0 sigma1 hnoise mode x] with T hT
    rw [hT]
  rw [← limsup_congr he]
  exact C149.DRE44.AnchorPhysicalUpper.physical_profile_anchor_limsup
    mode sigma0 sigma1 hkappa hK hnoise x hx

/-- Matched EReal bounds prove convergence to the finite exact anchor. -/
theorem physical_profile_anchor_tendsto_ereal
    (mode : InputMode)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 1)) :
    Tendsto
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T:EReal)) atTop (𝓝 (anchorValue:EReal)) :=
  tendsto_of_le_liminf_of_limsup_le
    (physical_profile_anchor_liminf mode sigma0 sigma1 hkappa hK hnoise x hx)
    (physical_profile_anchor_limsup mode sigma0 sigma1 hkappa hK hnoise x hx)

/-- Ordinary real convergence of the actual finite-time physical sSup/T. -/
theorem physical_profile_anchor_tendsto
    (mode : InputMode)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 1)) :
    Tendsto
      (fun T => noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T) atTop (𝓝 anchorValue) :=
  EReal.tendsto_coe.mp
    (physical_profile_anchor_tendsto_ereal mode sigma0 sigma1 hkappa hK hnoise x hx)

/-- The exact same convergence in the accepted upper's repeatedHelper1 coordinates. -/
theorem repeatedHelper_profile_anchor_tendsto
    (mode : InputMode)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 1)) :
    Tendsto
      (fun T => noisyProfile (sigma0 T) (sigma1 T)
        (repeatedHelper 1 (4/5) (1/5)) mode (x T)/T) atTop (𝓝 anchorValue) := by
  apply (physical_profile_anchor_tendsto mode sigma0 sigma1 hkappa hK hnoise x hx).congr'
  filter_upwards [sourceNoise_qubit_profile_eventually_eq
    (4/5) (1/5) (1/2) 1 2 kappa K sigma0 sigma1 hnoise mode x] with T hT
  rw [hT]

end C149.DRE44.AnchorPhysicalLimit
