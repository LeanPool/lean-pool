/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.DensityGradient.Imports

namespace LeanPool.DensityGradient

challenge_pair

theorem sectorA_lab_challenge : sectorA 1 = 511/1000 := sectorA_lab

theorem no_constant_mass_challenge (r:Field)(i j:Nat)(h:r i ≠ r j) :
    ∀ c:Rat, ¬ (r i = c ∧ r j = c) := no_constant_mass r i j h

theorem gradTerm_const_challenge (c:Rat)(psi:Spinor) :
    gradTerm (constField c) psi = (constField 0, constField 0) := gradTerm_const c psi

theorem D_stiffness_challenge (rho:Field) :
    D (fun n => stiffness (rho n)) = fun n => (12/361) * D rho n := D_stiffness rho

theorem compensation_nonneg_iff_challenge {S0 rho : Rat} :
    0 ≤ compensation S0 rho ↔ rho ≤ S0 := compensation_nonneg_iff

theorem compFpp_pos_low_challenge {y : Rat} (h : y ≤ 177) :
    0 < compFpp y := compFpp_pos_low h

theorem splitting_stable_challenge {S0 y d : Rat} (h : 0 ≤ compFpp y) :
    2 * compF S0 y ≤ compF S0 (y+d) + compF S0 (y-d) := splitting_stable h

theorem no_common_freq_step_challenge {y1 y2 : Rat} (h1 : 0 < y1) (h2 : y1 ≤ 361) (h3 : 0 < y2) (h4 : y2 ≤ 361) :
    c19w y1 ≠ y1 ∧ c19w y2 ≠ y2 := no_common_freq_step h1 h2 h3 h4

theorem two_boundaries_challenge {S0 rho : Rat} (hS : rho ≤ S0) (hstab : rho ≤ 177) :
    0 ≤ compensation S0 rho ∧ 0 < compFpp rho := two_boundaries hS hstab

end LeanPool.DensityGradient
