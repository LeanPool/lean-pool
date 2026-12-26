/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.DensityGradient.Imports

namespace LeanPool.DensityGradient

challenge_pair

theorem sectorA_lab_challenge : sectorA 1 = 511/1000 := sorry

theorem no_constant_mass_challenge (r:Field)(i j:Nat)(h:r i ≠ r j) :
    ∀ c:Rat, ¬ (r i = c ∧ r j = c) := sorry

theorem gradTerm_const_challenge (c:Rat)(psi:Spinor) :
    gradTerm (constField c) psi = (constField 0, constField 0) := sorry

theorem D_stiffness_challenge (rho:Field) :
    D (fun n => stiffness (rho n)) = fun n => (12/361) * D rho n := sorry

theorem compensation_nonneg_iff_challenge {S0 rho : Rat} :
    0 ≤ compensation S0 rho ↔ rho ≤ S0 := sorry

theorem compFpp_pos_low_challenge {y : Rat} (h : y ≤ 177) :
    0 < compFpp y := sorry

theorem splitting_stable_challenge {S0 y d : Rat} (h : 0 ≤ compFpp y) :
    2 * compF S0 y ≤ compF S0 (y+d) + compF S0 (y-d) := sorry

theorem no_common_freq_step_challenge {y1 y2 : Rat} (h1 : 0 < y1) (h2 : y1 ≤ 361) (h3 : 0 < y2) (h4 : y2 ≤ 361) :
    c19w y1 ≠ y1 ∧ c19w y2 ≠ y2 := sorry

theorem two_boundaries_challenge {S0 rho : Rat} (hS : rho ≤ S0) (hstab : rho ≤ 177) :
    0 ≤ compensation S0 rho ∧ 0 < compFpp rho := sorry

end LeanPool.DensityGradient
