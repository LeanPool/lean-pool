/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Angular
import LeanPool.FPPFluctuations.Lattice.Convex.Strict
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The angular gap and dyadic iteration used for the endpoint estimate (pl:3721–3725). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- A nonnegative tangent remainder and strict convexity give a uniform positive angular gap. -/
theorem compact_profileK_angular_gap (μ : PtNorm 1)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (hK : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ w : ℝ, 0 ≤ profileK μ t 1 w)
    {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ l w : ℝ, 0 < l → u * l ≤ |w| →
      c * l ≤ profileK μ t l w := by
  obtain ⟨c, hc, hgap⟩ :=
    exists_le_secondDiff_of_strictConvex μ hS (7 / 4) (u / 2) (by positivity)
  have hn (t : ℝ) (ht : |t| ≤ 5 / 4) (w : ℝ) :
      0 ≤ regTangent μ t (deriv (slopeCost μ) t) w := by
    simpa only [profileK, one_mul, div_one] using hK t ht w
  refine ⟨c, hc, ?_⟩
  intro t ht l w hl hw
  let v := w / l
  let f := regTangent μ t (deriv (slopeCost μ) t)
  have hv : u ≤ |v| := by
    dsimp [v]
    rw [abs_div, abs_of_pos hl]
    exact (le_div_iff₀ hl).mpr hw
  have ha : 0 < |v| := hu.trans_le hv
  have hp : 0 < u / |v| := div_pos hu ha
  have hp' : u / |v| ≤ 1 := (div_le_one ha).mpr hv
  have hcontract : f (u / |v| * v) ≤ (u / |v|) * f v :=
    profileCost_regTangent_contract μ t _ v hp.le hp'
  have hNon : 0 ≤ f v := hn t ht v
  have hcenter (s : ℝ) (hs : |s| = u) :
      c ≤ f s := by
    have hts : |t + s / 2| ≤ 7 / 4 := by
      have hh := abs_add_le t (s / 2)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), hs] at hh
      linarith only [hh, ht, hu']
    have hsym : secondDiff μ (t + s / 2) (u / 2) * 2 =
        f s - 2 * f (s / 2) := by
      rcases le_or_gt 0 s with h | h
      · rw [abs_of_nonneg h] at hs
        subst u
        unfold secondDiff f regTangent
        rw [show t + s / 2 + s / 2 = t + s by ring,
          show t + s / 2 - s / 2 = t by ring]
        ring
      · rw [abs_of_neg h] at hs
        subst u
        unfold secondDiff f regTangent
        rw [show t + s / 2 + -s / 2 = t by ring,
          show t + s / 2 - -s / 2 = t + s by ring]
        ring
    linarith only [hgap (t + s / 2) hts, hsym, hn t ht (s / 2), hc]
  have he : |u / |v| * v| = u := by
    rw [abs_mul, abs_of_pos hp, div_mul_cancel₀ _ ha.ne']
  have hh := (hcenter _ he).trans (hcontract.trans (mul_le_of_le_one_left hNon hp'))
  rw [mul_comm c l]
  exact mul_le_mul_of_nonneg_left hh hl.le

/-- Iteration of the displacement inequality on the integer cut spacings. -/
theorem compact_dyadic_speed {X : ℕ → ℝ} {a L r γ ρ E H : ℝ} {N : ℕ}
    (hL : 0 < L) (hr : 0 < r) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hE : 0 ≤ E) (hH : 0 ≤ H) (ha : H + E / (1 - ρ) ≤ a)
    (hbase : ∀ m : ℕ, 0 < m → m ≤ N → N < 2 * m → X m ≤ H)
    (hstep : ∀ m : ℕ, 0 < m → 2 * m ≤ N →
      X m ≤ ρ * X (2 * m) + E * (1 + r / ((m : ℝ) * L)) ^ γ) :
    ∀ m : ℕ, 0 < m → m ≤ N → X m ≤ a * (1 + r / ((m : ℝ) * L)) ^ γ := by
  have hap : 0 ≤ a := (add_nonneg hH (div_nonneg hE (by linarith))).trans ha
  have haE : ρ * a + E ≤ a := by
    have hh : E / (1 - ρ) ≤ a := by linarith only [hH, ha]
    have hm := (div_le_iff₀ (show 0 < 1 - ρ by linarith)).mp hh
    linarith only [hm]
  intro m hm hmN
  let d := N - m
  have hd : N - m ≤ d := le_rfl
  clear_value d
  induction d using Nat.strong_induction_on generalizing m with
  | ind d ih =>
    let W := fun n : ℕ => (1 + r / ((n : ℝ) * L)) ^ γ
    have hWm : 1 ≤ W m := Real.one_le_rpow (by exact le_add_of_nonneg_right (by positivity)) hγ
    change X m ≤ a * W m
    by_cases h : 2 * m ≤ N
    · have hWM : W (2 * m) ≤ W m := by
        dsimp [W]
        apply Real.rpow_le_rpow (by positivity) _ hγ
        apply add_le_add (show (1 : ℝ) ≤ 1 from le_rfl)
        apply div_le_div_of_nonneg_left hr.le (by positivity)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show m ≤ 2 * m by omega)) hL.le
      have hnext := ih (N - 2 * m) (by omega) (2 * m) (by omega) h le_rfl
      calc
        X m ≤ ρ * X (2 * m) + E * W m := hstep m hm h
        _ ≤ ρ * (a * W m) + E * W m :=
          add_le_add (mul_le_mul_of_nonneg_left
            (hnext.trans (mul_le_mul_of_nonneg_left hWM hap)) hρ) le_rfl
        _ = (ρ * a + E) * W m := by ring
        _ ≤ a * W m := mul_le_mul_of_nonneg_right haE (zero_le_one.trans hWm)
    · exact (hbase m hm hmN (lt_of_not_ge h)).trans
        ((by linarith only [ha, div_nonneg hE (show 0 ≤ 1 - ρ by linarith)] : H ≤ a).trans
          (le_mul_of_one_le_right hap hWm))

end FPPCurvature
