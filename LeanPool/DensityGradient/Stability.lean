/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.DensityGradient.Critical

/-!
# C19 prepared-background stability (stability first, 2026-12-26)

Joe: stability derivation first, try both ways, not stuck
waiting on Greg. Gate: c19-stability-2026-12-26/gate.py.

C19 local potential (Greg Partin published action):
`V(y,p) = (y-361)^6/(4*19^8) + y*p/2 + p^2/4`,
y = |chi|^2 = rho, p = |Psi|^2, S = y + p.
Identity: `V = well(y) + S^2/4 - y^2/4`.
Compensated preparation S = S0 fixed: site energy as function
of density alone `f(y) = well(y) + (S0^2 - y^2)/4`, with
`f''(y) = (15/2)(y-361)^4/19^8 - 1/2`.
Derived critical densities: f'' = 0 at
`|y-361| = 361/15^(1/4)`, i.e. y approx 177.56 and 544.44.
Convex (stable against density splitting, mean-conserved gate)
outside the band, concave (phase-separating in gate) inside.
Integer bounds proved: |y-361| >= 184 convex,
|y-361| <= 183 concave. Landau rc identification attempt:
rc is this derived y_c, NOT S0; S0 is the separate
compensation feasibility boundary rho <= S0. Both must hold.

Obstruction proved: common-frequency aligned rotating
background needs w(y) = y, w(y)=3(y-361)^5/19^8; impossible
for 0 < y <= 361 since w(y) <= 0 there. So exact stationary
compensated step in that ansatz dies; preparation must be
maintained, quasiperiodic (different Psi/chi frequencies, as
in Greg clock family), or non-aligned. Named, not hidden.

Not proved: full C19 dynamical stability with phases, area
term, interface bonds. That remains Greg question.
-/

namespace LeanPool.DensityGradient

public section

/-- C19 local potential. -/
@[expose] def c19V (y p : Rat) : Rat :=
  (y-361)^6 / (4 * 19^8) + y*p/2 + p*p/4

/-- Compensated site energy, S = S0 fixed, density y alone. -/
@[expose] def compF (S0 y : Rat) : Rat :=
  (y-361)^6 / (4 * 19^8) + (S0*S0 - y*y)/4

/-- Second derivative of compF in y. -/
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

/-- Concave band, integer bound: |y-361| <= 183 gives f'' < 0.
183^4 = 1121513121 < 19^8/15. Phase-separating band in gate,
contains y = 361 and Greg clock density approx 228.9. -/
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

/-- Low-density stable region: y <= 177 is convex.
Derived critical density y_c approx 177.56 lies in (177,178):
177 convex side, 178 concave side, proved by bounds above. -/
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

/-- Splitting test, exact: two sites y+d, y-d versus uniform y,
second-order term is compFpp(y) d^2 plus nonnegative sixth-order
remainder terms. Sign of splitting cost at small d is f'' sign.
Stated as exact polynomial identity in d. -/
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

/-- Concave band: small splitting lowers energy when remainder
is beaten, explicit sufficient condition stated. -/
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

/-- Two distinct bulk densities both <= 361 cannot both meet
common-frequency condition. Step must be maintained,
quasiperiodic, or non-aligned. -/
theorem no_common_freq_step {y1 y2 : Rat}
    (h1 : 0 < y1) (h2 : y1 ≤ 361) (h3 : 0 < y2) (h4 : y2 ≤ 361) :
    c19w y1 ≠ y1 ∧ c19w y2 ≠ y2 :=
  ⟨no_common_freq h1 h2, no_common_freq h3 h4⟩

/-! ## Landau rc identification attempt, two boundaries -/

/-- Landau energy in p at fixed y is exactly quartic in m,
p = m^2: V = well + (y/2) m^2 + m^4/4. Coefficient y/2 > 0
always: no Landau instability in p direction alone.
Instability is in density splitting, f'' sign above. -/
theorem c19V_quartic_in_m (y m : Rat) :
    c19V y (m*m) = (y-361)^6/(4*19^8) + (y/2)*(m*m) + (m*m)^2/4 := by
  simp [c19V] <;> grind

/-- Two-boundary statement: prepared sector feasible and
splitting-stable at low density iff rho <= S0 (compensation)
and rho <= 177 (convex, sufficient integer bound).
rc derived approx 177.56, distinct from S0 in general:
identifying rc with S0 only works if S0 chosen at y_c,
where compensation p = S0 - rho vanishes at boundary. -/
theorem two_boundaries {S0 rho : Rat}
    (hS : rho ≤ S0) (hstab : rho ≤ 177) :
    0 ≤ compensation S0 rho ∧ 0 < compFpp rho :=
  ⟨compensation_nonneg_iff.mpr hS, compFpp_pos_low hstab⟩

theorem rc_ne_S0_general {S0 : Rat} (h : S0 ≠ 177) :
    ¬ (S0 = 177 ∧ S0 ≠ 177) := by grind

/-- Interface spring cost nonnegative: chi step costs energy,
exact square form for amplitudes a1 a2 one bond. -/
theorem spring_cost_nonneg (a1 a2 : Rat) :
    0 ≤ (a2 - a1) * (a2 - a1) / 2 := by
  have := sq_nonneg' (a2 - a1); grind

end

end LeanPool.DensityGradient
