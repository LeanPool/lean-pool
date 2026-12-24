/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Downstream LeanPool port of gpartin/C19Core at commit
08d4e14fc0b26857a08f631224cb58794a5abeae. The upstream C19Core source is
MIT-licensed; its attribution is retained in the repository notices.
-/
module

public import LeanPool.C19Core.SubstrateAction


/-!
# Canonical occupied-background contract

The constant `chi0 = 19` is the reference vacuum value in the action.  It is
not a claim that every physical site is at that value.  Canonical cosmological
runs carry an explicit occupied-background certificate: the matter-wave
density is positive at every modeled site.  Historical vacuum controls may
omit that certificate, but they must be labeled as controls.

The action-level theorem below proves the relevant consequence.  At positive
matter density, the uniform chi configuration at `chi0` is not stationary.
This records the CMB/occupied-background interpretation without inserting a
new force, changing the action, or asserting that chi can never momentarily
equal `chi0`.
-/

@[expose] public section

namespace LeanDirac

variable {Site : Type}

noncomputable section

open BigOperators

/-- The local potential of a site with matter density `rho` and chi amplitude `r`. -/
def canonicalUniformSitePotential (rho r : ℝ) : ℝ :=
  substrateRadialWell chi0 (r^2) + rho * r^2 / 2 + rho^2 / 4

/-- Exported C19Core declaration: canonicalUniformSitePotential_deriv. -/
theorem canonicalUniformSitePotential_deriv (rho r : ℝ) :
    deriv (canonicalUniformSitePotential rho) r =
      3 * r * (r^2 - 361)^5 / 19^8 + rho * r := by
  have h := ((((hasDerivAt_id' r).pow 2).sub_const 361).pow 6).div_const
    (4*19^8)
  have q := (((hasDerivAt_id' r).pow 2).const_mul rho).div_const 2
  unfold canonicalUniformSitePotential substrateRadialWell chi0
  apply HasDerivAt.deriv
  convert h.add (q.const_add (rho^2/4)) using 1
  · funext x
    simp [Pi.pow_apply]
    ring
  · simp [Pi.pow_apply]
    ring

/-- Exported C19Core declaration: occupied_vacuum_is_not_stationary. -/
theorem occupied_vacuum_is_not_stationary (rho : ℝ) (hrho : 0 < rho) :
    deriv (canonicalUniformSitePotential rho) 19 > 0 := by
  rw [canonicalUniformSitePotential_deriv]
  norm_num
  positivity

/-- Exported C19Core declaration: occupied_background_site_is_not_stationary. -/
theorem occupied_background_site_is_not_stationary
    (state : State Site) (site : Site)
    (hbg : OccupiedMatterBackground state) :
    deriv (canonicalUniformSitePotential (matterBackgroundDensity state site)) 19 > 0 := by
  exact occupied_vacuum_is_not_stationary _ (hbg.positive site)

/-- Exported C19Core declaration: canonical_occupied_state_site_is_not_stationary. -/
theorem canonical_occupied_state_site_is_not_stationary
    (run : CanonicalOccupiedState Site) (site : Site) :
    deriv (canonicalUniformSitePotential
      (matterBackgroundDensity run.state site)) 19 > 0 := by
  exact occupied_background_site_is_not_stationary run.state site run.background

/-- Exported C19Core declaration: chi0_remains_reference_vacuum. -/
theorem chi0_remains_reference_vacuum : chi0 = 19 := by
  rfl

end
end LeanDirac
