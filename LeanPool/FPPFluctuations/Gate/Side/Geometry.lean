/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Gate.Coords

/-! # Distance estimates on the transverse segment and the initial tail -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric

namespace FPPFluctuations.Gate

open Strip

theorem gate_side_dist_le {p z : Pt 1} {θ P ℓ w : ℝ} (hP : 20 ≤ P) (hℓ : 0 < ℓ)
    (hw : w ≤ ℓ) (hξ : xi p θ z = (P - 2) * ℓ) (hη : |eta p θ z| ≤ 3 * w / 2) :
    dist z p ≤ P * ℓ := by
  have hPℓ : 0 < P * ℓ := mul_pos (by linarith only [hP]) hℓ
  have hη' := sq_le_sq.mpr (show |eta p θ z| ≤ |3 * ℓ / 2| by
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 3 * ℓ / 2 by positivity)]
    linarith only [hη, hw])
  have hg := mul_nonneg (show 0 ≤ 4 * P - 25 / 4 by linarith only [hP]) (sq_nonneg ℓ)
  apply (pow_le_pow_iff_left₀ dist_nonneg hPℓ.le two_ne_zero).mp
  rw [dist_sq_eq_xi_eta p θ, xi_self, eta_self, sub_zero, sub_zero, hξ]
  nlinarith only [hη', hg]

theorem gate_side_dist_lower {p z : Pt 1} {θ P ℓ w : ℝ} (hP : 20 ≤ P) (hℓ : 0 < ℓ)
    (hw₀ : 0 ≤ w) (hξ : xi p θ z = (P - 2) * ℓ) (hη : w / 2 ≤ |eta p θ z|)
    (hd : dist z p ≤ P * ℓ) :
    (P - 2) * ℓ + w ^ 2 / (8 * (P * ℓ)) ≤ dist z p := by
  let d := dist z p
  let u := (P - 2) * ℓ
  have hu : 0 ≤ u := mul_nonneg (by linarith only [hP]) hℓ.le
  have hPℓ : 0 < P * ℓ := mul_pos (by linarith only [hP]) hℓ
  have hdu : u ≤ d := by
    have hh := gate_abs_xi_le_dist p θ z
    rwa [hξ, abs_of_nonneg hu] at hh
  have hs : d ^ 2 = u ^ 2 + eta p θ z ^ 2 := by
    rw [dist_sq_eq_xi_eta p θ, xi_self, eta_self, sub_zero, sub_zero, hξ]
  have hη' : (w / 2) ^ 2 ≤ eta p θ z ^ 2 := by
    apply sq_le_sq.mpr
    rwa [abs_of_nonneg (by positivity)]
  have huP : u ≤ P * ℓ := hdu.trans hd
  have hmul := mul_le_mul_of_nonneg_left (show d + u ≤ 2 * (P * ℓ) by linarith only [hd, huP])
    (sub_nonneg.mpr hdu)
  change u + w ^ 2 / (8 * (P * ℓ)) ≤ d
  rw [add_comm u, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
  nlinarith only [hs, hη', hmul]

/-- Reflection of the second chord gives an elementary bound on the transverse coordinate. -/
theorem gate_side_transverse_sq {p z : Pt 1} {θ E τ : ℝ}
    (hE : 0 < E) (hτ : 0 ≤ τ) (hτE : τ ≤ E)
    (hpath : dist z p + dist z (gatePt p θ E 0) ≤ E + τ) :
    4 * eta p θ z ^ 2 ≤ 3 * E * τ := by
  let x := xi p θ z
  let y := eta p θ z
  let a := pt x y
  let q := pt E (2 * y)
  have ha : dist a 0 = dist z p := by
    apply (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp
    rw [gate_dist_sq_lon_trv, dist_sq_eq_xi_eta p θ z p]
    simp only [a, x, y, gate_lon_pt, gate_trv_pt, xi_self, eta_self]
    rfl
  have hb : dist q a = dist z (gatePt p θ E 0) := by
    apply (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp
    rw [gate_dist_sq_lon_trv, dist_sq_eq_xi_eta p θ z (gatePt p θ E 0)]
    simp only [q, a, x, y, gate_lon_pt, gate_trv_pt, xi_gatePt, eta_gatePt]
    ring
  have hq : dist q 0 ^ 2 = E ^ 2 + 4 * y ^ 2 := by
    rw [gate_dist_sq_lon_trv]
    change (E - 0) ^ 2 + (2 * y - 0) ^ 2 = _
    ring
  have hd := (dist_triangle q a 0).trans (show dist q a + dist a 0 ≤ E + τ by
    rw [hb, ha, add_comm]
    exact hpath)
  have hds := (pow_le_pow_iff_left₀ dist_nonneg (add_nonneg hE.le hτ) two_ne_zero).mpr hd
  have hh := mul_le_mul_of_nonneg_right hτE hτ
  change 4 * y ^ 2 ≤ _
  nlinarith only [hq, hds, hh]

theorem gate_side_abs_xi_sub_le (p : Pt 1) (θ : ℝ) (x y : Pt 1) :
    |xi p θ x - xi p θ y| ≤ dist x y := by
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) dist_nonneg two_ne_zero).mp
  rw [sq_abs, dist_sq_eq_xi_eta p θ]
  exact le_add_of_nonneg_right (sq_nonneg _)

end FPPFluctuations.Gate
