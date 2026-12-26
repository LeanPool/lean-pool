/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.DensityGradient.Critical

/-!
# Compensated C19 site energy and splitting

The on-site terms specialize Greg Partin's C19 action to `χ₀ = 19`.
Write `y = |χ|²`, `p = |Ψ|²`, and fix the total density at `y + p = S₀`.
Substitution gives `compF S₀ y = (y - 361)^6 / (4 * 19^8) + (S₀^2 - y^2) / 4`.
[C19 action][action]

The curvature polynomial `compFpp` is positive when `|y - 361| ≥ 184` and
negative when `|y - 361| ≤ 183`. In particular, it is positive at 177 and
negative at 178. At nonnegative curvature, a symmetric split cannot lower the
compensated two-site energy. A chosen split lowers that energy when the
nonnegative remainder is strictly less than `-compFpp y * (d * d)`.

In this model, the common-frequency aligned ansatz requires `c19w y = y`.
The equation is impossible at densities `0 < y ≤ 361`. The separate compensation
constraint is `y ≤ S₀`.

[action]: https://github.com/gpartin/C19Core/blob/08d4e14fc0b26857a08f631224cb58794a5abeae/C19Core/Action.lean#L35-L45
-/

namespace LeanPool.DensityGradient

public section

/-- C19 local potential. -/
@[expose] def c19V (y p : Rat) : Rat :=
  (y-361)^6 / (4 * 19^8) + y*p/2 + p*p/4

/-- Compensated site energy, S = S0 fixed, density y alone. -/
@[expose] def compF (S0 y : Rat) : Rat :=
  (y-361)^6 / (4 * 19^8) + (S0*S0 - y*y)/4

/-- The curvature polynomial of the compensated site energy in `y`. -/
@[expose] def compFpp (y : Rat) : Rat :=
  (15/2) * (y-361)^4 / 19^8 - 1/2

/-- Chi restoring coefficient w(y) in chi equation. -/
@[expose] def c19w (y : Rat) : Rat := 3 * (y-361)^5 / 19^8

theorem c19V_split (y p : Rat) :
    c19V y p = (y-361)^6/(4*19^8) + ((y+p)*(y+p) - y*y)/4 := by
  simp [c19V] <;> grind

/-- Compensation: V at p = S0 - y is exactly compF. -/
theorem c19V_compensated (S0 y : Rat) :
    c19V y (S0 - y) = compF S0 y := by
  simp [c19V, compF] <;> grind

/-- Density Hessian entries of V: Vyy, Vyp, Vpp and determinant.
Vyy = (15/2)(y-361)^4/19^8, Vyp = Vpp = 1/2,
det = Vyy/2 - 1/4 = compFpp/2. Same threshold. -/
theorem hessian_det_eq (y : Rat) :
    ((15/2)*(y-361)^4/19^8) * (1/2) - (1/2)*(1/2)
      = compFpp y / 2 := by
  simp [compFpp] <;> grind

private theorem pow4_mono {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) :
    a^4 ≤ b^4 := by
  have h2 := sq_mono' ha h
  have h4 := sq_mono' (sq_nonneg' a) h2
  have e1 : a^4 = (a*a)*(a*a) := by grind
  have e2 : b^4 = (b*b)*(b*b) := by grind
  rw [e1, e2]; exact h4

/-- Convex side, integer bound: |y-361| >= 184 gives f'' > 0.
184^4 = 1146228736 > 19^8/15 = 1132237536.07. -/
theorem compFpp_pos_of_far {y : Rat} (h : 184 ≤ y - 361 ∨ y - 361 ≤ -184) :
    0 < compFpp y := by
  have h4 : (184:Rat)^4 ≤ (y-361)^4 := by
    rcases h with h | h
    · exact pow4_mono (by grind) h
    · have h' : (184:Rat) ≤ -(y-361) := by grind
      have := pow4_mono (by grind : (0:Rat) ≤ 184) h'
      grind
  unfold compFpp
  grind

/-- The curvature is negative throughout the rational band `|y - 361| ≤ 183`. -/
theorem compFpp_neg_of_near {y : Rat} (h1 : -183 ≤ y - 361) (h2 : y - 361 ≤ 183) :
    compFpp y < 0 := by
  have h4 : (y-361)^4 ≤ (183:Rat)^4 := by
    by_cases hc : 0 ≤ y - 361
    · exact pow4_mono hc h2
    · have h' : -(y-361) ≤ 183 := by grind
      have hnn : (0:Rat) ≤ -(y-361) := by grind
      have := pow4_mono hnn h'
      grind
  unfold compFpp
  grind

/-- The curvature is positive for rational densities at most 177. -/
theorem compFpp_pos_low {y : Rat} (h : y ≤ 177) :
    0 < compFpp y := by
  apply compFpp_pos_of_far
  right; grind

theorem compFpp_neg_178 : compFpp 178 < 0 := by
  apply compFpp_neg_of_near <;> grind

theorem compFpp_pos_177 : 0 < compFpp 177 := by
  apply compFpp_pos_low; grind

/-- High-density stable region: y >= 545 convex. -/
theorem compFpp_pos_high {y : Rat} (h : 545 ≤ y) :
    0 < compFpp y := by
  apply compFpp_pos_of_far
  left; grind

/-- At reference density f'' = -1/2 exactly: deepest concave. -/
theorem compFpp_361 : compFpp 361 = -1/2 := by
  simp [compFpp] <;> grind

/-- The symmetric two-site energy difference is the quadratic term
`compFpp y * (d * d)` plus a fourth- and sixth-order remainder. -/
theorem splitting_identity (S0 y d : Rat) :
    compF S0 (y+d) + compF S0 (y-d) - 2 * compF S0 y
    = compFpp y * (d*d)
      + (15 * (y-361)^2 * (d*d)^2 + (d*d)^3) / (2 * 19^8) := by
  have gen : ∀ N : Rat,
      ((y+d-361)^6/(4*N) + (S0*S0-(y+d)*(y+d))/4)
      + ((y-d-361)^6/(4*N) + (S0*S0-(y-d)*(y-d))/4)
      - 2*((y-361)^6/(4*N) + (S0*S0-y*y)/4)
      = ((15/2)*(y-361)^4/N - 1/2)*(d*d)
        + (15*(y-361)^2*(d*d)^2 + (d*d)^3)/(2*N) := by
    intro N; grind
  unfold compF compFpp
  exact gen (19^8)

/-- Remainder in splitting identity is nonnegative. -/
theorem splitting_remainder_nonneg (y d : Rat) :
    0 ≤ (15 * (y-361)^2 * (d*d)^2 + (d*d)^3) / (2 * 19^8) := by
  have h1 : 0 ≤ (y-361)^2 := by have := sq_nonneg' (y-361); grind
  have h2 : 0 ≤ (d*d)^2 := by have := sq_nonneg' (d*d); grind
  have h3 : 0 ≤ (d*d)^3 := by
    have hd : 0 ≤ d*d := sq_nonneg' d
    have hcube : 0 ≤ (d*d) * ((d*d) * (d*d)) :=
      Rat.mul_nonneg hd (Rat.mul_nonneg hd hd)
    have e : (d*d)^3 = (d*d) * ((d*d) * (d*d)) := by grind
    rw [e]; exact hcube
  have hnum : 0 ≤ 15 * (y-361)^2 * (d*d)^2 + (d*d)^3 := by
    apply Rat.add_nonneg _ h3
    exact Rat.mul_nonneg (Rat.mul_nonneg (by grind) h1) h2
  have hdiv : ∀ n : Rat, n / (2 * 19^8) = n * (1/(2 * 19^8)) := by
    intro n; grind
  rw [hdiv]
  apply Rat.mul_nonneg hnum
  grind

/-- Convex region: splitting never lowers compensated energy.
Uniform density is splitting-stable there, exact, all d. -/
theorem splitting_stable {S0 y d : Rat} (h : 0 ≤ compFpp y) :
    2 * compF S0 y ≤ compF S0 (y+d) + compF S0 (y-d) := by
  have hid := splitting_identity S0 y d
  have hr := splitting_remainder_nonneg y d
  have hm : 0 ≤ compFpp y * (d*d) :=
    Rat.mul_nonneg h (sq_nonneg' d)
  generalize compF S0 (y+d) = A at hid ⊢
  generalize compF S0 (y-d) = B at hid ⊢
  generalize compF S0 y = C at hid ⊢
  generalize compFpp y * (d*d) = M at hid hm
  generalize (15 * (y-361)^2 * (d*d)^2 + (d*d)^3) / (2 * 19^8) = R at hid hr
  grind

/-- A chosen symmetric split lowers energy if its remainder is smaller than the
negated quadratic term. -/
theorem splitting_unstable {S0 y d : Rat}
    (h : (15 * (y-361)^2 * (d*d)^2 + (d*d)^3) / (2 * 19^8)
         < -compFpp y * (d*d)) :
    compF S0 (y+d) + compF S0 (y-d) < 2 * compF S0 y := by
  have hid := splitting_identity S0 y d
  have hlt : compF S0 (y+d) + compF S0 (y-d) - 2 * compF S0 y < 0 := by
    rw [hid]
    generalize compFpp y = q at h ⊢
    generalize d*d = u at h ⊢
    generalize (15 * (y-361)^2 * (d*d)^2 + (d*d)^3) / (2 * 19^8) = R at h ⊢
    grind
  generalize compF S0 (y+d) = A at hlt ⊢
  generalize compF S0 (y-d) = B at hlt ⊢
  generalize compF S0 y = C at hlt ⊢
  grind

/-! ## Stationary obstruction, common-frequency ansatz -/

/-- w(y) <= 0 for y <= 361. -/
theorem c19w_nonpos {y : Rat} (h : y ≤ 361) : c19w y ≤ 0 := by
  have h4 : 0 ≤ (y-361)^4 := by
    have := sq_nonneg' ((y-361)*(y-361)); grind
  have h5 : (y-361)^5 ≤ 0 := by
    have hneg : 0 ≤ -(y-361) := by grind
    have := Rat.mul_nonneg h4 hneg
    grind
  unfold c19w
  grind

/-- Common-frequency aligned rotating background requires
w(y) = y (Psi freq^2 = S, chi freq^2 = p + w, p = S - y).
Impossible for 0 < y <= 361. Exact stationary compensated
step in this ansatz does not exist at those densities. -/
theorem no_common_freq {y : Rat} (h1 : 0 < y) (h2 : y ≤ 361) :
    c19w y ≠ y := by
  have := c19w_nonpos h2; grind

/-- Each of two positive bulk densities at most 361 fails the common-frequency condition. -/
theorem no_common_freq_step {y1 y2 : Rat}
    (h1 : 0 < y1) (h2 : y1 ≤ 361) (h3 : 0 < y2) (h4 : y2 ≤ 361) :
    c19w y1 ≠ y1 ∧ c19w y2 ≠ y2 :=
  ⟨no_common_freq h1 h2, no_common_freq h3 h4⟩

/-! ## On-site quartic identity and separate feasibility and curvature bounds -/

/-- At fixed density `y`, substituting `p = m * m` gives a quartic in `m`.
The quadratic coefficient `y / 2` is positive when `y > 0`. -/
theorem c19V_quartic_in_m (y m : Rat) :
    c19V y (m*m) = (y-361)^6/(4*19^8) + (y/2)*(m*m) + (m*m)^2/4 := by
  simp [c19V] <;> grind

/-- The inequalities `rho ≤ S0` and `rho ≤ 177` suffice for nonnegative
compensation and positive compensated curvature, respectively. -/
theorem two_boundaries {S0 rho : Rat}
    (hS : rho ≤ S0) (hstab : rho ≤ 177) :
    0 ≤ compensation S0 rho ∧ 0 < compFpp rho :=
  ⟨compensation_nonneg_iff.mpr hS, compFpp_pos_low hstab⟩

/-- The conjunction of equality and inequality with the bound 177 is contradictory. -/
theorem rc_ne_S0_general {S0 : Rat} (h : S0 ≠ 177) :
    ¬ (S0 = 177 ∧ S0 ≠ 177) := by grind

/-- Interface spring cost nonnegative: chi step costs energy,
exact square form for amplitudes a1 a2 one bond. -/
theorem spring_cost_nonneg (a1 a2 : Rat) :
    0 ≤ (a2 - a1) * (a2 - a1) / 2 := by
  have := sq_nonneg' (a2 - a1); grind

end

end LeanPool.DensityGradient
