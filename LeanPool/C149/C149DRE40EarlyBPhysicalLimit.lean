/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE40EarlyBProfileSupremum
public import LeanPool.C149.C149DRE40EarlyBScalarLower
public import LeanPool.C149.C149AnchorPhysicalLimit

/-! C149/C003-B DRE39 (39.1), (39.4) and DRE40 (40.20)--(40.21):
matched actual full-coherent physical profile on the closed initial branch.
At p=4/5,q=1/5,c=1/2,alpha=1,beta=2, helper-coordinate transport joins
the Fin2 lower to the repeatedHelper1 upper for the SAME SourceNoise family,
input mode and real-time input path. This proves convergence to the existing
literal H(xi)=75 xi/91 for 0<=xi<=16/25, including xi=0 under eventual x(T)>=0.
No profile equality at finite time, all-N lower, curved-input branch,
faithful-only-profile equality, or manuscript all-input theorem is asserted. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE40EarlyB.PhysicalLimit
open C149.DRE44.PhysicalProfileSupremum
open C149.DRE44.AnchorPhysicalLimit
open C149.DRE41.FixedOutputUmegaki
open C149.TwoEigenvalueGeometricWrapper
open C149.DRE44.FixedAnchorSupport

/-- The repeatedHelper1 upper is transported to the actual Fin2 physical
profile, preserving the full supported exact/budget domain on the noise tail. -/
theorem physical_profile_initial_limsup
    (xi : ℝ) (hxi0 : 0 ≤ xi)
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Filter.limsup
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T:EReal)) atTop ≤
      (((75/91:ℝ)*xi):EReal) := by
  have he : (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (repeatedHelper 1 (4/5) (1/5)) mode (x T)/T:EReal)) =ᶠ[atTop]
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T:EReal)) := by
    filter_upwards [sourceNoise_qubit_profile_eventually_eq
      (4/5) (1/5) (1/2) 1 2 kappa K sigma0 sigma1 hnoise mode x] with T hT
    rw [hT]
  rw [← limsup_congr he]
  exact C149.DRE40EarlyB.ProfileSupremum.physical_profile_early_b_limsup
    1 (by norm_num) mode sigma0 sigma1 hkappa hK hnoise x xi hxi0 hx

/-- Matched EReal lower and upper prove the finite initial-branch limit.
Eventual nonnegative x(T) retains the genuine zero-input endpoint. -/
theorem physical_profile_initial_tendsto_ereal
    (xi : ℝ) (hxi0 : 0 ≤ xi) (hxi : xi ≤ (16 / 25 : ℝ))
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx0 : ∀ᶠ T : ℝ in atTop, 0 ≤ x T)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Tendsto
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T:EReal)) atTop
      (𝓝 (((75/91:ℝ)*xi):EReal)) :=
  tendsto_of_le_liminf_of_limsup_le
    (C149.DRE40EarlyB.ScalarLower.physical_profile_initial_liminf
      xi hxi0 hxi mode sigma0 sigma1 hkappa hK hnoise x hx0 hx)
    (physical_profile_initial_limsup xi hxi0 mode sigma0 sigma1 hkappa hK hnoise x hx)

/-- Ordinary real convergence of the actual finite-time physical supremum/T. -/
theorem physical_profile_initial_tendsto
    (xi : ℝ) (hxi0 : 0 ≤ xi) (hxi : xi ≤ (16 / 25 : ℝ))
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx0 : ∀ᶠ T : ℝ in atTop, 0 ≤ x T)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Tendsto
      (fun T => noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T) atTop
      (𝓝 ((75/91:ℝ)*xi)) :=
  EReal.tendsto_coe.mp
    (physical_profile_initial_tendsto_ereal xi hxi0 hxi mode sigma0 sigma1
      hkappa hK hnoise x hx0 hx)

/-- The limit is the EXISTING compact-angle/product literal H, whose initial
branch identity is proved in ScalarLower rather than assumed here. -/
theorem physical_profile_initial_literalH_tendsto
    (xi : ℝ) (hxi0 : 0 ≤ xi) (hxi : xi ≤ (16 / 25 : ℝ))
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx0 : ∀ᶠ T : ℝ in atTop, 0 ≤ x T)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Tendsto
      (fun T => noisyProfile (sigma0 T) (sigma1 T)
        (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T) atTop (𝓝 (H xi)) := by
  rw [C149.DRE40EarlyB.ScalarLower.literalH_initial xi hxi0 hxi]
  exact physical_profile_initial_tendsto xi hxi0 hxi mode sigma0 sigma1
    hkappa hK hnoise x hx0 hx

/-- The identical actual limit in repeatedHelper1 coordinates. Both source
input modes, support costs and preparations are unchanged by the transport. -/
theorem repeatedHelper_profile_initial_literalH_tendsto
    (xi : ℝ) (hxi0 : 0 ≤ xi) (hxi : xi ≤ (16 / 25 : ℝ))
    (mode : InputMode) (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx0 : ∀ᶠ T : ℝ in atTop, 0 ≤ x T)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Tendsto
      (fun T => noisyProfile (sigma0 T) (sigma1 T)
        (repeatedHelper 1 (4/5) (1/5)) mode (x T)/T) atTop (𝓝 (H xi)) := by
  apply (physical_profile_initial_literalH_tendsto xi hxi0 hxi mode sigma0 sigma1
    hkappa hK hnoise x hx0 hx).congr'
  filter_upwards [sourceNoise_qubit_profile_eventually_eq
    (4/5) (1/5) (1/2) 1 2 kappa K sigma0 sigma1 hnoise mode x] with T hT
  rw [hT]

end C149.DRE40EarlyB.PhysicalLimit
