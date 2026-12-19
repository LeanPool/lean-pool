/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMaxwellDerivation. -/
module

public import LeanPool.C19Maxwell.CenteredMomentum
public import LeanPool.C19Maxwell.Radiation

/-! # What energy and centered momentum can distinguish -/

@[expose] public section

namespace LeanEinstein.Wave
noncomputable section
open Stage1Native.SharedAction

/-- Signed projected area of two electric samples a quarter phase apart. -/
def signedReadout {k : V} (x y : V) (m : Mode k) (θ : ℝ) :=
  inner3 x (electric m θ) * inner3 y (electric m (θ+Real.pi/2)) -
  inner3 y (electric m θ) * inner3 x (electric m (θ+Real.pi/2))

/-- A fixed wavevector and the full set of site energies and centered
momentum densities do not select one handedness. These are two initial
preparations. Their signed field readings distinguish them. -/
theorem hands_unselected (k : V) (hk : k ≠ 0) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (bound : a ^ 2 + b ^ 2 ≤ 361) :
    ∃ (p q : Mode k) (x y : V),
      Radiation p ∧ Radiation q ∧ p.bias = q.bias ∧ p ≠ q ∧
      (∀ θ, 0 < signedReadout x y p θ ∧
        signedReadout x y q θ = -signedReadout x y p θ) ∧
      (∀ e n i, siteKinetic p e n i = siteKinetic q e n i ∧
        sitePotential p e n i = sitePotential q e n i ∧
        ∀ j, nativeMomentum p e n i j = nativeMomentum q e n i j) := by
  obtain ⟨d,r,hr,hd,rfl⟩ := unit_direction k hk
  obtain ⟨f⟩ := frame_exists d hd
  have neg : a^2 + (-b)^2 ≤ 361 := by simpa using bound
  let p := polarized f r a b bound
  let q := polarized f r a (-b) neg
  have same : strength p = strength q := by
    simp only [strength,p,q,polarized,inner_scale]
    ring
  have signs (θ : ℝ) : 0 < signedReadout f.x f.y p θ ∧
      signedReadout f.x f.y q θ = -signedReadout f.x f.y p θ := by
    have hp : signedReadout f.x f.y p θ = freq (scale r d)^2*a*b :=
      handedness f r a b bound θ
    have hq : signedReadout f.x f.y q θ = freq (scale r d)^2*a*(-b) :=
      handedness f r a (-b) neg θ
    rw [hp,hq,radial_frequency hd hr]
    constructor
    · positivity
    · ring
  refine ⟨p,q,f.x,f.y,radiation p,radiation q,?_,?_,signs,?_⟩
  · simp [p,q,polarized]
  · intro h
    have t := signs 0
    rw [h] at t
    linarith [t.1,t.2]
  · intro e n i
    simp only [site_kinetic_eq,site_potential_eq,native_momentum_eq,same]
    exact ⟨trivial,trivial,fun _ => trivial⟩
end
end LeanEinstein.Wave
