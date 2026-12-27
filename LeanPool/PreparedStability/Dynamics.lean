/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedStability.Potential

/-!
# C19 prepared-background stability — two-site transfer dynamics

Candidate only. Claims only what is proved below.
Lean core only, no Mathlib. Builds on `Potential`.

Two compensated sites `x, y` exchange density by a transfer
`eps`: `(x, y) -> (x - eps, y + eps)`. The sum, hence the
midpoint `m = (x + y) / 2`, is conserved exactly. Writing
`d = (x - y) / 2`, the transferred pair has half-difference
`d - eps`, and the exact energy change is the splitting
identity applied at deviations `d - eps` and `d`: a quadratic
term with coefficient `compFpp m` plus the difference of the
nonnegative sixth-order remainders.

Proved: exact transfer energy polynomial; dissipation (energy
does not increase) for transfers that do not increase the
squared half-difference, in particular `eps = t * d` with
`(1 - t)^2 <= 1`, i.e. `0 <= t <= 2`, whenever
`compFpp m >= 0` (so at every midpoint `m <= 177` or
`m >= 545`); strict dissipation when `compFpp m > 0`,
`d != 0`, and `(1 - t)^2 < 1`; contraction of the site
difference by the exact factor `1 - t`; equal sites are a
fixed point for every `t`; in the concave band a transfer
away from equality lowers energy under the explicit
remainder condition stated, with a concrete instance at
`m = 361`, `eps = 1`; and the iterated relaxation step has
difference exactly `(1 - t)^n` times the initial difference
(own recursive `geomPow`), squared-difference and energy
bounds along the iteration, and the energy sandwich
`2 * compF S0 m <= E_n <= E_0` in the convex region.

Not proved: any continuous-time flow, phase dynamics, area
term, or interface bonds; that preparation survives in full
C19. This is the exact two-site compensated slice only.
-/

namespace LeanPool.PreparedStability

public section

/-- Total compensated energy of two sites. -/
@[expose] def twoSiteEnergy (S0 x y : Rat) : Rat :=
  compF S0 x + compF S0 y

theorem splitRem_nonneg (m d : Rat) : 0 ≤ splitRem m d :=
  splitting_remainder_nonneg m d

theorem splitRem_zero_dev (m : Rat) : splitRem m 0 = 0 := by
  unfold splitRem LeanPool.DensityGradient.splittingRemainder; grind

theorem splitRem_neg_dev (m d : Rat) :
    splitRem m (-d) = splitRem m d := by
  unfold splitRem LeanPool.DensityGradient.splittingRemainder; grind

/-- Remainder numerator is monotone in `u = d * d` on
`u >= 0`: both `15 * a * u^2` (for `a >= 0`) and `u^3`
grow with `u`. -/
private theorem rem_num_mono {a u v : Rat}
    (ha : 0 ≤ a) (hu : 0 ≤ u) (huv : u ≤ v) :
    15 * a * (u * u) + (u * u) * u
      ≤ 15 * a * (v * v) + (v * v) * v := by
  have hv : 0 ≤ v := by grind
  have h1 : u * u ≤ v * v := by
    have h1a := Rat.mul_le_mul_of_nonneg_right huv hu
    have h1b := Rat.mul_le_mul_of_nonneg_left huv hv
    grind
  have h2 : (u * u) * u ≤ (v * v) * v := by
    have huu : 0 ≤ u * u := Rat.mul_nonneg hu hu
    have h2a := Rat.mul_le_mul_of_nonneg_right huv huu
    have h2b := Rat.mul_le_mul_of_nonneg_left h1 hv
    grind
  have h3 : 15 * a * (u * u) ≤ 15 * a * (v * v) :=
    Rat.mul_le_mul_of_nonneg_left h1
      (Rat.mul_nonneg (by grind) ha)
  generalize u * u = U at h1 h2 h3 ⊢
  generalize v * v = V at h1 h2 h3 ⊢
  generalize (u * u) * u = U3 at h2 ⊢
  generalize (v * v) * v = V3 at h2 ⊢
  grind

/-- The remainder grows with the squared half-difference. -/
theorem splitRem_mono_of_sq_le {m e d : Rat}
    (h : e * e ≤ d * d) : splitRem m e ≤ splitRem m d := by
  have ha : 0 ≤ (m - 361) ^ 2 := by
    have := sq_nonneg' (m - 361); grind
  have hnum := rem_num_mono ha (sq_nonneg' e) h
  unfold splitRem LeanPool.DensityGradient.splittingRemainder
  have e1 : (e * e) ^ 2 = (e * e) * (e * e) := by grind
  have e2 : (d * d) ^ 2 = (d * d) * (d * d) := by grind
  have e3 : (e * e) ^ 3 = ((e * e) * (e * e)) * (e * e) := by grind
  have e4 : (d * d) ^ 3 = ((d * d) * (d * d)) * (d * d) := by grind
  rw [e1, e2, e3, e4]
  generalize (m - 361) ^ 2 = A at hnum ⊢
  generalize e * e = U at hnum ⊢
  generalize d * d = V at hnum ⊢
  grind

/-- Energy in midpoint / half-difference coordinates: the
splitting identity, restated for the two-site energy. -/
theorem twoSiteEnergy_eq_midpoint (S0 x y : Rat) :
    twoSiteEnergy S0 x y
      = 2 * compF S0 ((x + y) / 2)
        + compFpp ((x + y) / 2) * (((x - y) / 2) * ((x - y) / 2))
        + splitRem ((x + y) / 2) ((x - y) / 2) := by
  have hid := splitting_identity S0 ((x + y) / 2) ((x - y) / 2)
  have hx : (x + y) / 2 + (x - y) / 2 = x := by grind
  have hy : (x + y) / 2 - (x - y) / 2 = y := by grind
  rw [hx, hy] at hid
  unfold twoSiteEnergy splitRem LeanPool.DensityGradient.splittingRemainder
  generalize compF S0 x = A at hid ⊢
  generalize compF S0 y = B at hid ⊢
  generalize compF S0 ((x + y) / 2) = C at hid ⊢
  grind

theorem twoSiteEnergy_symm (S0 x y : Rat) :
    twoSiteEnergy S0 x y = twoSiteEnergy S0 y x := by
  unfold twoSiteEnergy; grind

theorem twoSiteEnergy_self (S0 x : Rat) :
    twoSiteEnergy S0 x x = 2 * compF S0 x := by
  unfold twoSiteEnergy; grind

/-! ## Mean-conserved transfer, exact energy -/

theorem transfer_sum (x y eps : Rat) :
    (x - eps) + (y + eps) = x + y := by grind

theorem transfer_mean (x y eps : Rat) :
    ((x - eps) + (y + eps)) / 2 = (x + y) / 2 := by grind

theorem transfer_diff (x y eps : Rat) :
    (x - eps) - (y + eps) = (x - y) - 2 * eps := by grind

theorem transfer_half_diff (x y eps : Rat) :
    ((x - eps) - (y + eps)) / 2 = (x - y) / 2 - eps := by grind

/-- Exact energy change under a mean-conserved transfer:
quadratic term in the half-difference plus remainder
difference. No approximation anywhere. -/
theorem transfer_energy_exact (S0 x y eps : Rat) :
    twoSiteEnergy S0 (x - eps) (y + eps) - twoSiteEnergy S0 x y
      = compFpp ((x + y) / 2)
          * (((x - y) / 2 - eps) * ((x - y) / 2 - eps)
            - ((x - y) / 2) * ((x - y) / 2))
        + (splitRem ((x + y) / 2) ((x - y) / 2 - eps)
          - splitRem ((x + y) / 2) ((x - y) / 2)) := by
  have hnew := twoSiteEnergy_eq_midpoint S0 (x - eps) (y + eps)
  have hold := twoSiteEnergy_eq_midpoint S0 x y
  rw [transfer_mean, transfer_half_diff] at hnew
  generalize twoSiteEnergy S0 (x - eps) (y + eps) = E1 at hnew ⊢
  generalize twoSiteEnergy S0 x y = E0 at hold ⊢
  generalize compF S0 ((x + y) / 2) = C at hnew hold
  generalize compFpp ((x + y) / 2) = q at hnew hold ⊢
  generalize splitRem ((x + y) / 2) ((x - y) / 2 - eps) = R1
    at hnew ⊢
  generalize splitRem ((x + y) / 2) ((x - y) / 2) = R0 at hold ⊢
  grind

/-- Same identity with the quadratic part expanded as a
polynomial in `eps`: linear term `-2 * compFpp m * d * eps`
(the discrete gradient) plus `compFpp m * eps^2`. -/
theorem transfer_energy_poly (S0 x y eps : Rat) :
    twoSiteEnergy S0 (x - eps) (y + eps) - twoSiteEnergy S0 x y
      = compFpp ((x + y) / 2)
          * (eps * eps - 2 * ((x - y) / 2) * eps)
        + (splitRem ((x + y) / 2) ((x - y) / 2 - eps)
          - splitRem ((x + y) / 2) ((x - y) / 2)) := by
  have h := transfer_energy_exact S0 x y eps
  generalize twoSiteEnergy S0 (x - eps) (y + eps) = E1 at h ⊢
  generalize twoSiteEnergy S0 x y = E0 at h ⊢
  generalize compFpp ((x + y) / 2) = q at h ⊢
  generalize splitRem ((x + y) / 2) ((x - y) / 2 - eps) = R1 at h ⊢
  generalize splitRem ((x + y) / 2) ((x - y) / 2) = R0 at h ⊢
  grind

theorem transfer_zero (S0 x y : Rat) :
    twoSiteEnergy S0 (x - 0) (y + 0) = twoSiteEnergy S0 x y := by
  grind

/-- Transferring the full half-difference equalizes the
sites at the midpoint. -/
theorem transfer_equalizes (x y : Rat) :
    x - (x - y) / 2 = (x + y) / 2
      ∧ y + (x - y) / 2 = (x + y) / 2 := by
  constructor <;> grind

theorem transfer_equalized_energy (S0 x y : Rat) :
    twoSiteEnergy S0 (x - (x - y) / 2) (y + (x - y) / 2)
      = 2 * compF S0 ((x + y) / 2) := by
  have h := transfer_equalizes x y
  rw [h.1, h.2, twoSiteEnergy_self]

/-! ## Dissipation toward equality in the convex region -/

/-- Dissipation, general form: if `compFpp` at the midpoint
is nonnegative and the transfer does not increase the
squared half-difference, energy does not increase. Both
terms of the exact identity move the right way: the
quadratic term by `compFpp m >= 0`, the remainder by
monotonicity in the squared deviation. -/
theorem transfer_dissipates {S0 x y eps : Rat}
    (hq : 0 ≤ compFpp ((x + y) / 2))
    (hdev : ((x - y) / 2 - eps) * ((x - y) / 2 - eps)
      ≤ ((x - y) / 2) * ((x - y) / 2)) :
    twoSiteEnergy S0 (x - eps) (y + eps)
      ≤ twoSiteEnergy S0 x y := by
  have hex := transfer_energy_exact S0 x y eps
  have hrem := splitRem_mono_of_sq_le (m := (x + y) / 2) hdev
  have hquad : compFpp ((x + y) / 2)
        * (((x - y) / 2 - eps) * ((x - y) / 2 - eps))
      ≤ compFpp ((x + y) / 2)
        * (((x - y) / 2) * ((x - y) / 2)) :=
    Rat.mul_le_mul_of_nonneg_left hdev hq
  generalize twoSiteEnergy S0 (x - eps) (y + eps) = E1 at hex ⊢
  generalize twoSiteEnergy S0 x y = E0 at hex ⊢
  generalize compFpp ((x + y) / 2) = q at hex hquad
  generalize splitRem ((x + y) / 2) ((x - y) / 2 - eps) = R1
    at hex hrem
  generalize splitRem ((x + y) / 2) ((x - y) / 2) = R0 at hex hrem
  generalize ((x - y) / 2 - eps) * ((x - y) / 2 - eps) = U
    at hex hquad
  generalize ((x - y) / 2) * ((x - y) / 2) = V at hex hquad
  grind

/-- A factor with square at most `1` does not increase a
square. -/
theorem sq_le_of_factor_sq_le_one {r d : Rat}
    (hr : r * r ≤ 1) : (r * d) * (r * d) ≤ d * d := by
  have h1 : (r * r) * (d * d) ≤ 1 * (d * d) :=
    Rat.mul_le_mul_of_nonneg_right hr (sq_nonneg' d)
  have he : (r * d) * (r * d) = (r * r) * (d * d) := by grind
  rw [he]
  generalize r * r = R at h1
  generalize d * d = V at h1 ⊢
  grind

/-- Dissipation for the proportional transfer
`eps = t * d`: exact condition `(1 - t)^2 <= 1`. The new
half-difference is `(1 - t) * d`. -/
theorem transfer_dissipates_t {S0 x y t : Rat}
    (hq : 0 ≤ compFpp ((x + y) / 2))
    (ht : (1 - t) * (1 - t) ≤ 1) :
    twoSiteEnergy S0 (x - t * ((x - y) / 2))
        (y + t * ((x - y) / 2))
      ≤ twoSiteEnergy S0 x y := by
  apply transfer_dissipates hq
  have he : (x - y) / 2 - t * ((x - y) / 2)
      = (1 - t) * ((x - y) / 2) := by grind
  rw [he]
  exact sq_le_of_factor_sq_le_one ht

theorem factor_sq_le_one_of_mem {t : Rat}
    (h0 : 0 ≤ t) (h2 : t ≤ 2) : (1 - t) * (1 - t) ≤ 1 := by
  have h : 0 ≤ t * (2 - t) :=
    Rat.mul_nonneg h0 (by grind)
  grind

/-- Dissipation for `0 <= t <= 2`: `t = 1` equalizes,
`t = 2` swaps the sites, intermediate `t` relaxes toward
equality, `1 < t < 2` overshoots without energy increase. -/
theorem transfer_dissipates_t_mem {S0 x y t : Rat}
    (hq : 0 ≤ compFpp ((x + y) / 2))
    (h0 : 0 ≤ t) (h2 : t ≤ 2) :
    twoSiteEnergy S0 (x - t * ((x - y) / 2))
        (y + t * ((x - y) / 2))
      ≤ twoSiteEnergy S0 x y :=
  transfer_dissipates_t hq (factor_sq_le_one_of_mem h0 h2)

/-- Dissipation at every low midpoint `m <= 177`. -/
theorem transfer_dissipates_low {S0 x y t : Rat}
    (hm : (x + y) / 2 ≤ 177) (h0 : 0 ≤ t) (h2 : t ≤ 2) :
    twoSiteEnergy S0 (x - t * ((x - y) / 2))
        (y + t * ((x - y) / 2))
      ≤ twoSiteEnergy S0 x y :=
  transfer_dissipates_t_mem
    (by have := compFpp_pos_low hm; grind) h0 h2

/-- Dissipation at every high midpoint `m >= 545`. -/
theorem transfer_dissipates_high {S0 x y t : Rat}
    (hm : 545 ≤ (x + y) / 2) (h0 : 0 ≤ t) (h2 : t ≤ 2) :
    twoSiteEnergy S0 (x - t * ((x - y) / 2))
        (y + t * ((x - y) / 2))
      ≤ twoSiteEnergy S0 x y :=
  transfer_dissipates_t_mem
    (by have := compFpp_pos_high hm; grind) h0 h2

/-- Strict dissipation: positive curvature at the midpoint,
unequal sites, and a strict contraction factor give a
strict energy drop. -/
theorem transfer_dissipates_strict {S0 x y t : Rat}
    (hq : 0 < compFpp ((x + y) / 2))
    (hd : (x - y) / 2 ≠ 0)
    (ht : (1 - t) * (1 - t) < 1) :
    twoSiteEnergy S0 (x - t * ((x - y) / 2))
        (y + t * ((x - y) / 2))
      < twoSiteEnergy S0 x y := by
  have hex := transfer_energy_exact S0 x y (t * ((x - y) / 2))
  have he : (x - y) / 2 - t * ((x - y) / 2)
      = (1 - t) * ((x - y) / 2) := by grind
  rw [he] at hex
  have hdev : ((1 - t) * ((x - y) / 2))
        * ((1 - t) * ((x - y) / 2))
      ≤ ((x - y) / 2) * ((x - y) / 2) :=
    sq_le_of_factor_sq_le_one (by grind)
  have hrem := splitRem_mono_of_sq_le (m := (x + y) / 2) hdev
  have hdsq : 0 < ((x - y) / 2) * ((x - y) / 2) := by
    by_cases hpos : 0 < (x - y) / 2
    · exact Rat.mul_pos hpos hpos
    · have hneg : 0 < -((x - y) / 2) := by grind
      have h4 := Rat.mul_pos hneg hneg
      have heq : (-((x - y) / 2)) * (-((x - y) / 2))
          = ((x - y) / 2) * ((x - y) / 2) := by grind
      rw [heq] at h4
      exact h4
  have hstrict : ((1 - t) * ((x - y) / 2))
        * ((1 - t) * ((x - y) / 2))
      < ((x - y) / 2) * ((x - y) / 2) := by
    have hmul := Rat.mul_lt_mul_of_pos_right ht hdsq
    have he2 : ((1 - t) * ((x - y) / 2))
          * ((1 - t) * ((x - y) / 2))
        = ((1 - t) * (1 - t))
          * (((x - y) / 2) * ((x - y) / 2)) := by grind
    rw [he2]
    generalize (1 - t) * (1 - t) = R at hmul
    generalize ((x - y) / 2) * ((x - y) / 2) = V at hmul ⊢
    grind
  have hquad : compFpp ((x + y) / 2)
        * (((1 - t) * ((x - y) / 2)) * ((1 - t) * ((x - y) / 2)))
      < compFpp ((x + y) / 2)
        * (((x - y) / 2) * ((x - y) / 2)) :=
    Rat.mul_lt_mul_of_pos_left hstrict hq
  generalize twoSiteEnergy S0 (x - t * ((x - y) / 2))
      (y + t * ((x - y) / 2)) = E1 at hex ⊢
  generalize twoSiteEnergy S0 x y = E0 at hex ⊢
  generalize compFpp ((x + y) / 2) = q at hex hquad
  generalize splitRem ((x + y) / 2) ((1 - t) * ((x - y) / 2)) = R1
    at hex hrem
  generalize splitRem ((x + y) / 2) ((x - y) / 2) = R0 at hex hrem
  generalize ((1 - t) * ((x - y) / 2))
      * ((1 - t) * ((x - y) / 2)) = U at hex hquad
  generalize ((x - y) / 2) * ((x - y) / 2) = V at hex hquad
  grind

/-! ## Contraction and fixed points -/

/-- The site difference contracts by exactly `1 - t` under
the proportional transfer. -/
theorem transfer_t_diff (x y t : Rat) :
    (x - t * ((x - y) / 2)) - (y + t * ((x - y) / 2))
      = (1 - t) * (x - y) := by grind

theorem transfer_t_diff_sq_le {x y t : Rat}
    (ht : (1 - t) * (1 - t) ≤ 1) :
    ((x - t * ((x - y) / 2)) - (y + t * ((x - y) / 2)))
        * ((x - t * ((x - y) / 2)) - (y + t * ((x - y) / 2)))
      ≤ (x - y) * (x - y) := by
  rw [transfer_t_diff]
  exact sq_le_of_factor_sq_le_one ht

theorem transfer_t_half_diff (x y t : Rat) :
    ((x - t * ((x - y) / 2)) - (y + t * ((x - y) / 2))) / 2
      = (1 - t) * ((x - y) / 2) := by grind

/-- Equal sites are a fixed point of every proportional
transfer: the half-difference, hence the transfer, is
zero. -/
theorem transfer_t_fixed_of_equal {x y t : Rat} (h : x = y) :
    x - t * ((x - y) / 2) = x
      ∧ y + t * ((x - y) / 2) = y := by
  subst h; constructor <;> grind

theorem transfer_t_energy_fixed_of_equal {S0 x y t : Rat}
    (h : x = y) :
    twoSiteEnergy S0 (x - t * ((x - y) / 2))
        (y + t * ((x - y) / 2))
      = twoSiteEnergy S0 x y := by
  have hf := transfer_t_fixed_of_equal (t := t) h
  rw [hf.1, hf.2]

theorem transfer_t_zero (x y : Rat) :
    x - 0 * ((x - y) / 2) = x
      ∧ y + 0 * ((x - y) / 2) = y := by
  constructor <;> grind

theorem transfer_t_one_equalizes (x y : Rat) :
    x - 1 * ((x - y) / 2) = (x + y) / 2
      ∧ y + 1 * ((x - y) / 2) = (x + y) / 2 := by
  constructor <;> grind

theorem transfer_t_two_swaps (x y : Rat) :
    x - 2 * ((x - y) / 2) = y
      ∧ y + 2 * ((x - y) / 2) = x := by
  constructor <;> grind

theorem transfer_t_two_energy (S0 x y : Rat) :
    twoSiteEnergy S0 (x - 2 * ((x - y) / 2))
        (y + 2 * ((x - y) / 2))
      = twoSiteEnergy S0 x y := by
  have h := transfer_t_two_swaps x y
  rw [h.1, h.2, twoSiteEnergy_symm]

/-! ## Band instability: transfer away lowers energy -/

/-- Transfer away from equality (`eps = -t * d`, new
half-difference `(1 + t) * d`) lowers energy exactly when
the remainder increase is beaten by the quadratic term.
In the concave band `compFpp m < 0` makes the right side
positive for `t > 0`, `d != 0`; the stated inequality is
the explicit sufficient condition, no smallness hidden. -/
theorem transfer_away_lowers {S0 x y t : Rat}
    (h : splitRem ((x + y) / 2) ((1 + t) * ((x - y) / 2))
          - splitRem ((x + y) / 2) ((x - y) / 2)
        < -compFpp ((x + y) / 2)
          * (((1 + t) * ((x - y) / 2))
              * ((1 + t) * ((x - y) / 2))
            - ((x - y) / 2) * ((x - y) / 2))) :
    twoSiteEnergy S0 (x - (-t) * ((x - y) / 2))
        (y + (-t) * ((x - y) / 2))
      < twoSiteEnergy S0 x y := by
  have hex := transfer_energy_exact S0 x y
    ((-t) * ((x - y) / 2))
  have he : (x - y) / 2 - (-t) * ((x - y) / 2)
      = (1 + t) * ((x - y) / 2) := by grind
  rw [he] at hex
  generalize twoSiteEnergy S0 (x - (-t) * ((x - y) / 2))
      (y + (-t) * ((x - y) / 2)) = E1 at hex ⊢
  generalize twoSiteEnergy S0 x y = E0 at hex ⊢
  generalize compFpp ((x + y) / 2) = q at hex h
  generalize splitRem ((x + y) / 2) ((1 + t) * ((x - y) / 2)) = R1
    at hex h
  generalize splitRem ((x + y) / 2) ((x - y) / 2) = R0 at hex h
  generalize ((1 + t) * ((x - y) / 2))
      * ((1 + t) * ((x - y) / 2)) = U at hex h
  generalize ((x - y) / 2) * ((x - y) / 2) = V at hex h
  grind

/-- Splitting away from equal sites in the band lowers
energy under the explicit remainder condition of
`Potential.splitting_unstable`, restated as a transfer. -/
theorem band_splitting_lowers {S0 m eps : Rat}
    (h : splitRem m eps < -compFpp m * (eps * eps)) :
    twoSiteEnergy S0 (m + eps) (m - eps)
      < twoSiteEnergy S0 m m := by
  have hlt := splitting_unstable (S0 := S0) (y := m) (d := eps) h
  unfold twoSiteEnergy
  generalize compF S0 (m + eps) = A at hlt ⊢
  generalize compF S0 (m - eps) = B at hlt ⊢
  generalize compF S0 m = C at hlt ⊢
  grind

/-- Concrete band instance: at the reference density
`m = 361`, where `compFpp = -1/2` exactly, splitting by
`eps = 1` strictly lowers energy for every `S0`. Equal
sites at `361` are not a two-site minimizer. -/
theorem band_splitting_361 (S0 : Rat) :
    twoSiteEnergy S0 362 360 < twoSiteEnergy S0 361 361 := by
  have hid := splitting_identity S0 361 1
  rw [compFpp_361] at hid
  have hr : splitRem 361 1 < 1 / 2 := by
    unfold splitRem LeanPool.DensityGradient.splittingRemainder; grind
  have hrem : (15 * (361 - 361) ^ 2 * ((1 : Rat) * 1) ^ 2
        + ((1 : Rat) * 1) ^ 3) / (2 * 19 ^ 8) < 1 / 2 := hr
  unfold twoSiteEnergy
  have hA : (362 : Rat) = 361 + 1 := by grind
  have hB : (360 : Rat) = 361 - 1 := by grind
  rw [hA, hB]
  generalize compF S0 (361 + 1) = A at hid ⊢
  generalize compF S0 (361 - 1) = B at hid ⊢
  generalize compF S0 361 = C at hid ⊢
  grind

/-- Hence in the band there exists a mean-conserved
transfer from equal sites that strictly lowers energy:
the equal state at `361` is dynamically unstable in this
two-site slice, with witness `eps = 1`. -/
theorem band_equal_not_minimizer (S0 : Rat) :
    ∃ eps : Rat, eps ≠ 0
      ∧ twoSiteEnergy S0 (361 + eps) (361 - eps)
        < twoSiteEnergy S0 361 361 :=
  ⟨1, by grind, by
    have h := band_splitting_361 S0
    have hA : (361 : Rat) + 1 = 362 := by grind
    have hB : (361 : Rat) - 1 = 360 := by grind
    rw [hA, hB]; exact h⟩

/-! ## Discrete relaxation iteration -/

/-- Geometric power, own recursion (core only):
`geomPow r n = r^n`. -/
@[expose] def geomPow (r : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => r * geomPow r n

theorem geomPow_zero (r : Rat) : geomPow r 0 = 1 := rfl

theorem geomPow_succ (r : Rat) (n : Nat) :
    geomPow r (n + 1) = r * geomPow r n := rfl

theorem geomPow_one (r : Rat) : geomPow r 1 = r := by
  show geomPow r (0 + 1) = r
  rw [geomPow_succ, geomPow_zero]; grind

theorem geomPow_zero_base_succ (n : Nat) :
    geomPow 0 (n + 1) = 0 := by
  rw [geomPow_succ]; grind

theorem geomPow_nonneg {r : Rat} (hr : 0 ≤ r) :
    ∀ n : Nat, 0 ≤ geomPow r n
  | 0 => by rw [geomPow_zero]; grind
  | n + 1 => by
      rw [geomPow_succ]
      exact Rat.mul_nonneg hr (geomPow_nonneg hr n)

theorem geomPow_le_one {r : Rat} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ∀ n : Nat, geomPow r n ≤ 1
  | 0 => by rw [geomPow_zero]; grind
  | n + 1 => by
      rw [geomPow_succ]
      have hnn := geomPow_nonneg h0 n
      have hle := geomPow_le_one h0 h1 n
      have hmul := Rat.mul_le_mul_of_nonneg_right hle h0
      grind

/-- Squaring a geometric power squares the base. -/
theorem geomPow_mul_self (r : Rat) :
    ∀ n : Nat, geomPow r n * geomPow r n = geomPow (r * r) n
  | 0 => by rw [geomPow_zero, geomPow_zero]; grind
  | n + 1 => by
      rw [geomPow_succ, geomPow_succ, ← geomPow_mul_self r n]
      grind

theorem geomPow_sq_le_one {r : Rat} (hr : r * r ≤ 1) (n : Nat) :
    geomPow r n * geomPow r n ≤ 1 := by
  rw [geomPow_mul_self]
  exact geomPow_le_one (sq_nonneg' r) hr n

/-- One relaxation step on a pair: proportional transfer
with factor `t`. -/
@[expose] def relaxStep (t x y : Rat) : Rat × Rat :=
  (x - t * ((x - y) / 2), y + t * ((x - y) / 2))

/-- Iterated relaxation, `n` steps. -/
@[expose] def relaxIter (t : Rat) : Nat → Rat × Rat → Rat × Rat
  | 0, p => p
  | n + 1, p =>
      relaxStep t (relaxIter t n p).1 (relaxIter t n p).2

theorem relaxStep_fst (t x y : Rat) :
    (relaxStep t x y).1 = x - t * ((x - y) / 2) := rfl

theorem relaxStep_snd (t x y : Rat) :
    (relaxStep t x y).2 = y + t * ((x - y) / 2) := rfl

theorem relaxStep_sum (t x y : Rat) :
    (relaxStep t x y).1 + (relaxStep t x y).2 = x + y := by
  unfold relaxStep; grind

theorem relaxStep_diff (t x y : Rat) :
    (relaxStep t x y).1 - (relaxStep t x y).2
      = (1 - t) * (x - y) := by
  unfold relaxStep; grind

theorem relaxIter_zero (t : Rat) (p : Rat × Rat) :
    relaxIter t 0 p = p := rfl

theorem relaxIter_succ (t : Rat) (n : Nat) (p : Rat × Rat) :
    relaxIter t (n + 1) p
      = relaxStep t (relaxIter t n p).1 (relaxIter t n p).2 :=
  rfl

/-- The sum, hence the midpoint, is conserved by every
iterate. -/
theorem relaxIter_sum (t x y : Rat) :
    ∀ n : Nat,
      (relaxIter t n (x, y)).1 + (relaxIter t n (x, y)).2
        = x + y
  | 0 => rfl
  | n + 1 => by
      rw [relaxIter_succ, relaxStep_sum]
      exact relaxIter_sum t x y n

theorem relaxIter_mean (t x y : Rat) (n : Nat) :
    ((relaxIter t n (x, y)).1 + (relaxIter t n (x, y)).2) / 2
      = (x + y) / 2 := by
  have h := relaxIter_sum t x y n
  grind

/-- Exact geometric decay of the difference: after `n`
steps it is `(1 - t)^n` times the initial difference. -/
theorem relaxIter_diff (t x y : Rat) :
    ∀ n : Nat,
      (relaxIter t n (x, y)).1 - (relaxIter t n (x, y)).2
        = geomPow (1 - t) n * (x - y)
  | 0 => by
      show x - y = geomPow (1 - t) 0 * (x - y)
      rw [geomPow_zero]; grind
  | n + 1 => by
      rw [relaxIter_succ, relaxStep_diff,
        relaxIter_diff t x y n, geomPow_succ]
      grind

theorem relaxIter_fst (t x y : Rat) (n : Nat) :
    (relaxIter t n (x, y)).1
      = (x + y) / 2 + geomPow (1 - t) n * ((x - y) / 2) := by
  have hsum := relaxIter_sum t x y n
  have hdiff := relaxIter_diff t x y n
  generalize (relaxIter t n (x, y)).1 = A at hsum hdiff ⊢
  generalize (relaxIter t n (x, y)).2 = B at hsum hdiff
  generalize geomPow (1 - t) n = g at hdiff ⊢
  grind

theorem relaxIter_snd (t x y : Rat) (n : Nat) :
    (relaxIter t n (x, y)).2
      = (x + y) / 2 - geomPow (1 - t) n * ((x - y) / 2) := by
  have hsum := relaxIter_sum t x y n
  have hdiff := relaxIter_diff t x y n
  generalize (relaxIter t n (x, y)).1 = A at hsum hdiff
  generalize (relaxIter t n (x, y)).2 = B at hsum hdiff ⊢
  generalize geomPow (1 - t) n = g at hdiff ⊢
  grind

/-- Squared difference never exceeds its initial value
when `(1 - t)^2 <= 1`, at every step count. -/
theorem relaxIter_diff_sq_le {t x y : Rat}
    (ht : (1 - t) * (1 - t) ≤ 1) (n : Nat) :
    ((relaxIter t n (x, y)).1 - (relaxIter t n (x, y)).2)
        * ((relaxIter t n (x, y)).1 - (relaxIter t n (x, y)).2)
      ≤ (x - y) * (x - y) := by
  rw [relaxIter_diff]
  have hg := geomPow_sq_le_one ht n
  have hmul := Rat.mul_le_mul_of_nonneg_right hg
    (sq_nonneg' (x - y))
  generalize geomPow (1 - t) n = g at hg hmul ⊢
  have he : (g * (x - y)) * (g * (x - y))
      = (g * g) * ((x - y) * (x - y)) := by grind
  rw [he]
  generalize (x - y) * (x - y) = V at hmul ⊢
  grind

/-- Half-step relaxation: difference is multiplied by
`(1/2)^n` exactly. -/
theorem relaxIter_half_diff (x y : Rat) (n : Nat) :
    (relaxIter (1 / 2) n (x, y)).1
        - (relaxIter (1 / 2) n (x, y)).2
      = geomPow (1 / 2) n * (x - y) := by
  have h := relaxIter_diff (1 / 2) x y n
  have he : (1 : Rat) - 1 / 2 = 1 / 2 := by grind
  rw [he] at h
  exact h

/-- Full step `t = 1` equalizes after one step and stays
equal: difference zero at every `n + 1`. -/
theorem relaxIter_one_diff_zero (x y : Rat) (n : Nat) :
    (relaxIter 1 (n + 1) (x, y)).1
        - (relaxIter 1 (n + 1) (x, y)).2 = 0 := by
  rw [relaxIter_diff]
  have he : (1 : Rat) - 1 = 0 := by grind
  rw [he, geomPow_zero_base_succ]; grind

theorem relaxIter_fixed_of_equal {t x : Rat} :
    ∀ n : Nat, relaxIter t n (x, x) = (x, x)
  | 0 => rfl
  | n + 1 => by
      rw [relaxIter_succ, relaxIter_fixed_of_equal n]
      show (x - t * ((x - x) / 2), x + t * ((x - x) / 2))
          = (x, x)
      grind

/-- Energy is nonincreasing along the iteration in the
convex region: each step is a dissipating transfer at the
conserved midpoint. -/
theorem relaxIter_energy_step_le {S0 t x y : Rat}
    (hq : 0 ≤ compFpp ((x + y) / 2))
    (ht : (1 - t) * (1 - t) ≤ 1) (n : Nat) :
    twoSiteEnergy S0 (relaxIter t (n + 1) (x, y)).1
        (relaxIter t (n + 1) (x, y)).2
      ≤ twoSiteEnergy S0 (relaxIter t n (x, y)).1
        (relaxIter t n (x, y)).2 := by
  rw [relaxIter_succ]
  unfold relaxStep
  have hmean := relaxIter_mean t x y n
  have hq' : 0 ≤ compFpp
      (((relaxIter t n (x, y)).1
        + (relaxIter t n (x, y)).2) / 2) := by
    rw [hmean]; exact hq
  exact transfer_dissipates_t hq' ht

theorem relaxIter_energy_le_initial {S0 t x y : Rat}
    (hq : 0 ≤ compFpp ((x + y) / 2))
    (ht : (1 - t) * (1 - t) ≤ 1) :
    ∀ n : Nat,
      twoSiteEnergy S0 (relaxIter t n (x, y)).1
          (relaxIter t n (x, y)).2
        ≤ twoSiteEnergy S0 x y
  | 0 => by
      show twoSiteEnergy S0 x y ≤ twoSiteEnergy S0 x y
      grind
  | n + 1 => by
      have hstep := relaxIter_energy_step_le (S0 := S0) hq ht n
      have hle := relaxIter_energy_le_initial (S0 := S0) hq ht n
      grind

/-- No iterate beats the uniform energy at the conserved
midpoint in the convex region. -/
theorem relaxIter_energy_ge_uniform {S0 t x y : Rat}
    (hq : 0 ≤ compFpp ((x + y) / 2)) (n : Nat) :
    2 * compF S0 ((x + y) / 2)
      ≤ twoSiteEnergy S0 (relaxIter t n (x, y)).1
        (relaxIter t n (x, y)).2 := by
  have hmid := twoSiteEnergy_eq_midpoint S0
    (relaxIter t n (x, y)).1 (relaxIter t n (x, y)).2
  rw [relaxIter_mean] at hmid
  have hrem := splitRem_nonneg ((x + y) / 2)
    (((relaxIter t n (x, y)).1
      - (relaxIter t n (x, y)).2) / 2)
  have hquad : 0 ≤ compFpp ((x + y) / 2)
      * ((((relaxIter t n (x, y)).1
          - (relaxIter t n (x, y)).2) / 2)
        * (((relaxIter t n (x, y)).1
          - (relaxIter t n (x, y)).2) / 2)) :=
    Rat.mul_nonneg hq (sq_nonneg' _)
  generalize twoSiteEnergy S0 (relaxIter t n (x, y)).1
      (relaxIter t n (x, y)).2 = E at hmid ⊢
  generalize compF S0 ((x + y) / 2) = C at hmid ⊢
  generalize compFpp ((x + y) / 2) = q at hmid hquad
  generalize splitRem ((x + y) / 2)
      (((relaxIter t n (x, y)).1
        - (relaxIter t n (x, y)).2) / 2) = R at hmid hrem
  grind

/-- Energy sandwich along the whole iteration in the
convex region, for `0 <= t <= 2`. -/
theorem relaxIter_energy_sandwich {S0 t x y : Rat}
    (hq : 0 ≤ compFpp ((x + y) / 2))
    (h0 : 0 ≤ t) (h2 : t ≤ 2) (n : Nat) :
    2 * compF S0 ((x + y) / 2)
        ≤ twoSiteEnergy S0 (relaxIter t n (x, y)).1
          (relaxIter t n (x, y)).2
      ∧ twoSiteEnergy S0 (relaxIter t n (x, y)).1
          (relaxIter t n (x, y)).2
        ≤ twoSiteEnergy S0 x y :=
  ⟨relaxIter_energy_ge_uniform hq n,
    relaxIter_energy_le_initial hq
      (factor_sq_le_one_of_mem h0 h2) n⟩

/-- Low-midpoint corollary: the sandwich holds at every
midpoint `m <= 177`, all step counts, `0 <= t <= 2`. -/
theorem relaxIter_energy_sandwich_low {S0 t x y : Rat}
    (hm : (x + y) / 2 ≤ 177)
    (h0 : 0 ≤ t) (h2 : t ≤ 2) (n : Nat) :
    2 * compF S0 ((x + y) / 2)
        ≤ twoSiteEnergy S0 (relaxIter t n (x, y)).1
          (relaxIter t n (x, y)).2
      ∧ twoSiteEnergy S0 (relaxIter t n (x, y)).1
          (relaxIter t n (x, y)).2
        ≤ twoSiteEnergy S0 x y :=
  relaxIter_energy_sandwich
    (by have := compFpp_pos_low hm; grind) h0 h2 n

end

end LeanPool.PreparedStability
