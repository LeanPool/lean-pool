/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# C19 prepared-background stability — potential and splitting

Candidate only. Claims only what is proved below.
This module gives the on-site energy used by the chain, interface,
relaxation, Hessian, and phase-separation modules. The potential and
two-site splitting algebra are shared mathematical foundations with
[DensityGradient][density-gradient].
PreparedStability extends this foundation with finite-chain minimizers under
a supporting-line hypothesis, exact ramp costs, and transfer dynamics.

The rational model specializes [Greg D. Partin's on-site C19 potential][action]
at `chi0 = 19`, giving `V(y,p) = (y-361)^6/(4*19^8) + y*p/2 + p^2/4`,
`y = |chi|^2 = rho`, `p = |Psi|^2`, `S = y + p`.
Compensated preparation fixes `S = S0`, giving site energy
`f(y) = well(y) + (S0^2 - y^2)/4` with
`f''(y) = (15/2)(y-361)^4/19^8 - 1/2`.

Proved: `f'' > 0` for rational `y ≤ 177` or `y ≥ 545`,
and `f'' < 0` for `178 ≤ y ≤ 544`. The approximate root
locations 177.56 and 544.44 are model numerics. The module also proves the
exact two-site splitting identity with nonnegative remainder,
splitting never lowers energy where `f'' >= 0`, explicit
sufficient condition for splitting to lower it in the band,
Hessian determinant `= f''/2` (same threshold), compensation
feasibility `rho <= S0` as a second, distinct boundary, and
the obstruction that a common-frequency aligned rotating
background needs `w(y) = y`, impossible for `0 < y <= 361`.

Not proved: full C19 dynamical stability with phases, area
term, or interface bonds; existence of a prepared background;
that preparation survives on any timescale.

[action]: https://github.com/gpartin/C19Core/blob/08d4e14fc0b26857a08f631224cb58794a5abeae/C19Core/Action.lean#L35-L45
[density-gradient]: https://github.com/LeanPool/lean-pool/blob/f717ebbe69276d699750e652fbe1a0227409b696/LeanPool/DensityGradient/Stability.lean
-/

namespace LeanPool.PreparedStability

public section

/-- Square of a rational is nonnegative (core helper). -/
theorem sq_nonneg' (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have h2 : 0 ≤ -x := by grind
    have := Rat.mul_nonneg h2 h2
    grind

/-- The square of a nonzero rational is positive. -/
theorem sq_pos' {d : Rat} (hd : d ≠ 0) : 0 < d * d := by
  by_cases h : 0 < d
  · exact Rat.mul_pos h h
  · have h2 : 0 < -d := by grind
    have := Rat.mul_pos h2 h2
    grind

theorem sq_mono' {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) :
    a * a ≤ b * b := by
  have h1 := Rat.mul_le_mul_of_nonneg_right h ha
  have h3 := Rat.mul_le_mul_of_nonneg_left h (by grind : 0 ≤ b)
  grind

/-- C19 local potential. -/
@[expose] def c19V (y p : Rat) : Rat :=
  (y - 361) ^ 6 / (4 * 19 ^ 8) + y * p / 2 + p * p / 4

/-- Compensated site energy, `S = S0` fixed, density `y` alone. -/
@[expose] def compF (S0 y : Rat) : Rat :=
  (y - 361) ^ 6 / (4 * 19 ^ 8) + (S0 * S0 - y * y) / 4

/-- Second derivative of `compF` in `y`. -/
@[expose] def compFpp (y : Rat) : Rat :=
  (15 / 2) * (y - 361) ^ 4 / 19 ^ 8 - 1 / 2

/-- Chi restoring coefficient `w(y)` in the chi equation. -/
@[expose] def c19w (y : Rat) : Rat := 3 * (y - 361) ^ 5 / 19 ^ 8

/-- Compensating population `p = S0 - rho`. -/
@[expose] def compensation (S0 rho : Rat) : Rat := S0 - rho

theorem c19V_split (y p : Rat) :
    c19V y p = (y - 361) ^ 6 / (4 * 19 ^ 8)
      + ((y + p) * (y + p) - y * y) / 4 := by
  simp [c19V] <;> grind

/-- Compensation: `V` at `p = S0 - y` is exactly `compF`. -/
theorem c19V_compensated (S0 y : Rat) :
    c19V y (S0 - y) = compF S0 y := by
  simp [c19V, compF] <;> grind

/-- Density Hessian determinant of `V` is `compFpp / 2`:
entries `Vyy = (15/2)(y-361)^4/19^8`, `Vyp = Vpp = 1/2`.
Same threshold as compensated convexity. -/
theorem hessian_det_eq (y : Rat) :
    ((15 / 2) * (y - 361) ^ 4 / 19 ^ 8) * (1 / 2) - (1 / 2) * (1 / 2)
      = compFpp y / 2 := by
  simp [compFpp] <;> grind

private theorem pow4_mono {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) :
    a ^ 4 ≤ b ^ 4 := by
  have h2 := sq_mono' ha h
  have h4 := sq_mono' (sq_nonneg' a) h2
  have e1 : a ^ 4 = (a * a) * (a * a) := by grind
  have e2 : b ^ 4 = (b * b) * (b * b) := by grind
  rw [e1, e2]; exact h4

/-- Convex side, integer bound: `|y-361| >= 184` gives `f'' > 0`.
`184^4 = 1146228736 > 19^8/15`. -/
theorem compFpp_pos_of_far {y : Rat}
    (h : 184 ≤ y - 361 ∨ y - 361 ≤ -184) : 0 < compFpp y := by
  have h4 : (184 : Rat) ^ 4 ≤ (y - 361) ^ 4 := by
    rcases h with h | h
    · exact pow4_mono (by grind) h
    · have h' : (184 : Rat) ≤ -(y - 361) := by grind
      have := pow4_mono (by grind : (0 : Rat) ≤ 184) h'
      grind
  unfold compFpp
  grind

/-- Concave band, integer bound: `|y-361| <= 183` gives
`f'' < 0`. `183^4 = 1121513121 < 19^8/15`. -/
theorem compFpp_neg_of_near {y : Rat}
    (h1 : -183 ≤ y - 361) (h2 : y - 361 ≤ 183) :
    compFpp y < 0 := by
  have h4 : (y - 361) ^ 4 ≤ (183 : Rat) ^ 4 := by
    by_cases hc : 0 ≤ y - 361
    · exact pow4_mono hc h2
    · have h' : -(y - 361) ≤ 183 := by grind
      have hnn : (0 : Rat) ≤ -(y - 361) := by grind
      have := pow4_mono hnn h'
      grind
  unfold compFpp
  grind

/-- Low-density stable region: `y <= 177` is convex. -/
theorem compFpp_pos_low {y : Rat} (h : y ≤ 177) :
    0 < compFpp y := by
  apply compFpp_pos_of_far
  right; grind

/-- High-density stable region: `y >= 545` is convex. -/
theorem compFpp_pos_high {y : Rat} (h : 545 ≤ y) :
    0 < compFpp y := by
  apply compFpp_pos_of_far
  left; grind

/-- The band between the integer bounds is concave. -/
theorem compFpp_neg_band {y : Rat} (h1 : 178 ≤ y) (h2 : y ≤ 544) :
    compFpp y < 0 :=
  compFpp_neg_of_near (by grind) (by grind)

theorem compFpp_pos_177 : 0 < compFpp 177 :=
  compFpp_pos_low (by grind)

theorem compFpp_neg_178 : compFpp 178 < 0 :=
  compFpp_neg_band (by grind) (by grind)

/-- Greg clock density near 228.9 lies inside the concave
band in this reduced model. Whether phase dynamics stabilize
splitting there in full C19 is a named open question. -/
theorem compFpp_neg_clock : compFpp (2289 / 10) < 0 :=
  compFpp_neg_band (by grind) (by grind)

/-- At reference density `f'' = -1/2` exactly. -/
theorem compFpp_361 : compFpp 361 = -1 / 2 := by
  simp [compFpp] <;> grind

/-- Hessian determinant sign follows `f''` sign, low side. -/
theorem hessian_det_pos_low {y : Rat} (h : y ≤ 177) :
    0 < ((15 / 2) * (y - 361) ^ 4 / 19 ^ 8) * (1 / 2)
      - (1 / 2) * (1 / 2) := by
  rw [hessian_det_eq]
  have := compFpp_pos_low h
  grind

/-- Hessian determinant is negative inside the band. -/
theorem hessian_det_neg_band {y : Rat} (h1 : 178 ≤ y) (h2 : y ≤ 544) :
    ((15 / 2) * (y - 361) ^ 4 / 19 ^ 8) * (1 / 2)
      - (1 / 2) * (1 / 2) < 0 := by
  rw [hessian_det_eq]
  have := compFpp_neg_band h1 h2
  grind

/-! ## Two-site splitting, exact -/

/-- Sixth-order remainder at midpoint `y` and half-difference `d`. -/
@[expose] def splitRem (y d : Rat) : Rat :=
  (15 * (y - 361) ^ 2 * (d * d) ^ 2 + (d * d) ^ 3) / (2 * 19 ^ 8)

/-- Splitting identity: two sites `y+d`, `y-d` versus uniform
`y`. Second-order term is `compFpp y * d^2` plus a
nonnegative sixth-order remainder (next theorem). -/
theorem splitting_identity (S0 y d : Rat) :
    compF S0 (y + d) + compF S0 (y - d) - 2 * compF S0 y
    = compFpp y * (d * d)
      + (15 * (y - 361) ^ 2 * (d * d) ^ 2 + (d * d) ^ 3)
        / (2 * 19 ^ 8) := by
  have gen : ∀ N : Rat,
      ((y + d - 361) ^ 6 / (4 * N) + (S0 * S0 - (y + d) * (y + d)) / 4)
      + ((y - d - 361) ^ 6 / (4 * N) + (S0 * S0 - (y - d) * (y - d)) / 4)
      - 2 * ((y - 361) ^ 6 / (4 * N) + (S0 * S0 - y * y) / 4)
      = ((15 / 2) * (y - 361) ^ 4 / N - 1 / 2) * (d * d)
        + (15 * (y - 361) ^ 2 * (d * d) ^ 2 + (d * d) ^ 3) / (2 * N) := by
    intro N; grind
  unfold compF compFpp
  exact gen (19 ^ 8)

/-- Remainder in the splitting identity is nonnegative. -/
theorem splitting_remainder_nonneg (y d : Rat) :
    0 ≤ (15 * (y - 361) ^ 2 * (d * d) ^ 2 + (d * d) ^ 3)
      / (2 * 19 ^ 8) := by
  have h1 : 0 ≤ (y - 361) ^ 2 := by
    have := sq_nonneg' (y - 361); grind
  have h2 : 0 ≤ (d * d) ^ 2 := by
    have := sq_nonneg' (d * d); grind
  have h3 : 0 ≤ (d * d) ^ 3 := by
    have hd : 0 ≤ d * d := sq_nonneg' d
    have hcube : 0 ≤ (d * d) * ((d * d) * (d * d)) :=
      Rat.mul_nonneg hd (Rat.mul_nonneg hd hd)
    have e : (d * d) ^ 3 = (d * d) * ((d * d) * (d * d)) := by grind
    rw [e]; exact hcube
  have hnum : 0 ≤ 15 * (y - 361) ^ 2 * (d * d) ^ 2 + (d * d) ^ 3 := by
    apply Rat.add_nonneg _ h3
    exact Rat.mul_nonneg (Rat.mul_nonneg (by grind) h1) h2
  have hdiv : ∀ n : Rat, n / (2 * 19 ^ 8) = n * (1 / (2 * 19 ^ 8)) := by
    intro n; grind
  rw [hdiv]
  apply Rat.mul_nonneg hnum
  grind

/-- Convex region: splitting never lowers compensated energy,
exact, all `d`. Uniform density is splitting-stable there. -/
theorem splitting_stable {S0 y d : Rat} (h : 0 ≤ compFpp y) :
    2 * compF S0 y ≤ compF S0 (y + d) + compF S0 (y - d) := by
  have hid := splitting_identity S0 y d
  have hr := splitting_remainder_nonneg y d
  have hm : 0 ≤ compFpp y * (d * d) :=
    Rat.mul_nonneg h (sq_nonneg' d)
  generalize compF S0 (y + d) = A at hid ⊢
  generalize compF S0 (y - d) = B at hid ⊢
  generalize compF S0 y = C at hid ⊢
  generalize compFpp y * (d * d) = M at hid hm
  generalize (15 * (y - 361) ^ 2 * (d * d) ^ 2 + (d * d) ^ 3)
    / (2 * 19 ^ 8) = R at hid hr
  grind

/-- Splitting-stable at every low density `y <= 177`, all `d`. -/
theorem splitting_stable_low {S0 y d : Rat} (h : y ≤ 177) :
    2 * compF S0 y ≤ compF S0 (y + d) + compF S0 (y - d) :=
  splitting_stable (by have := compFpp_pos_low h; grind)

/-- Splitting-stable at every high density `y >= 545`, all `d`. -/
theorem splitting_stable_high {S0 y d : Rat} (h : 545 ≤ y) :
    2 * compF S0 y ≤ compF S0 (y + d) + compF S0 (y - d) :=
  splitting_stable (by have := compFpp_pos_high h; grind)

/-- Concave band: splitting lowers energy when the remainder
is beaten, explicit sufficient condition stated. -/
theorem splitting_unstable {S0 y d : Rat}
    (h : (15 * (y - 361) ^ 2 * (d * d) ^ 2 + (d * d) ^ 3) / (2 * 19 ^ 8)
         < -compFpp y * (d * d)) :
    compF S0 (y + d) + compF S0 (y - d) < 2 * compF S0 y := by
  have hid := splitting_identity S0 y d
  have hlt : compF S0 (y + d) + compF S0 (y - d) - 2 * compF S0 y < 0 := by
    rw [hid]
    generalize compFpp y = q at h ⊢
    generalize d * d = u at h ⊢
    generalize (15 * (y - 361) ^ 2 * (d * d) ^ 2 + (d * d) ^ 3)
      / (2 * 19 ^ 8) = R at h ⊢
    grind
  generalize compF S0 (y + d) = A at hlt ⊢
  generalize compF S0 (y - d) = B at hlt ⊢
  generalize compF S0 y = C at hlt ⊢
  grind

/-! ## Stationary obstruction, common-frequency ansatz -/

/-- `w(y) <= 0` for `y <= 361`. -/
theorem c19w_nonpos {y : Rat} (h : y ≤ 361) : c19w y ≤ 0 := by
  have h4 : 0 ≤ (y - 361) ^ 4 := by
    have := sq_nonneg' ((y - 361) * (y - 361)); grind
  have h5 : (y - 361) ^ 5 ≤ 0 := by
    have hneg : 0 ≤ -(y - 361) := by grind
    have := Rat.mul_nonneg h4 hneg
    grind
  unfold c19w
  grind

/-- Common-frequency aligned rotating background requires
`w(y) = y`. Impossible for `0 < y <= 361`: exact stationary
compensated step in this ansatz does not exist there. -/
theorem no_common_freq {y : Rat} (h1 : 0 < y) (h2 : y ≤ 361) :
    c19w y ≠ y := by
  have := c19w_nonpos h2; grind

theorem no_common_freq_step {y1 y2 : Rat}
    (h1 : 0 < y1) (h2 : y1 ≤ 361) (h3 : 0 < y2) (h4 : y2 ≤ 361) :
    c19w y1 ≠ y1 ∧ c19w y2 ≠ y2 :=
  ⟨no_common_freq h1 h2, no_common_freq h3 h4⟩

/-! ## Two boundaries, kept distinct -/

/-- Landau form in `p` at fixed `y`, `p = m^2`: coefficient
`y/2` is positive for `y > 0`, so no instability in the `p`
direction alone. Instability here is density splitting. -/
theorem c19V_quartic_in_m (y m : Rat) :
    c19V y (m * m)
      = (y - 361) ^ 6 / (4 * 19 ^ 8) + (y / 2) * (m * m)
        + (m * m) ^ 2 / 4 := by
  simp [c19V] <;> grind

theorem compensation_nonneg_iff {S0 rho : Rat} :
    0 ≤ compensation S0 rho ↔ rho ≤ S0 := by
  simp [compensation] <;> grind

/-- Above `S0` no nonnegative compensation exists: the
prepared sector cannot exist in this form; `S` must step. -/
theorem above_critical_no_compensation {S0 rho p : Rat}
    (h : S0 < rho) (hp : 0 ≤ p) : rho + p ≠ S0 := by grind

/-- Two-boundary statement: low-density preparation is both
feasible (`rho <= S0`) and splitting-stable (`rho <= 177`,
sufficient integer bound). The derived stability boundary
near 177.56 and the compensation boundary `S0` are distinct
in general; identifying them is not proved and not claimed. -/
theorem two_boundaries {S0 rho : Rat}
    (hS : rho ≤ S0) (hstab : rho ≤ 177) :
    0 ≤ compensation S0 rho ∧ 0 < compFpp rho :=
  ⟨compensation_nonneg_iff.mpr hS, compFpp_pos_low hstab⟩

/-- Interface spring cost is nonnegative: a chi amplitude
step costs energy, exact square form for one bond. -/
theorem spring_cost_nonneg (a1 a2 : Rat) :
    0 ≤ (a2 - a1) * (a2 - a1) / 2 := by
  have := sq_nonneg' (a2 - a1); grind

end

end LeanPool.PreparedStability
