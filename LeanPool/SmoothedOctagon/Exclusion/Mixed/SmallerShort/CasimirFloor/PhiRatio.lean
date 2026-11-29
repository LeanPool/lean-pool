/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.CasimirFloor.PhiRatio.CasimirSlope
public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.CasimirFloor.PhiRatio.NormMotion

/-!
# Smaller-short window, Casimir floor: `Φ` decreases in `x` on the boundary `d = 1/19`

At fixed `e`, `a = 1 + e/19`, write `Φ = Γ(x, U) - [r₀(x, a, v) + (U - v)ρ]/7`
(`casW4_R0_affine`). Its derivative is
`[Γ_x + Γ_u U'] - [f + (U' - 9/1000)ρ + (U - v)C/(361aK³)]/7`
with `Γ_x + Γ_u U' < -7/1000` (`casW4_Gamma_slope`), `f > -9/200` (from `N > 0`),
`U' > 9/1000`, `U > v`, `ρ > 0`, `C > 0` (`PhiRatio/NormMotion`). Hence `Φ_x < -1/1750 < 0`.

## Main API

* `cas_W4`.
-/

@[expose] public section

namespace SmoothedOctagon

open Set

/-- **W4**: at `d = 1/19`, `Φ` decreases in `x`. -/
theorem cas_W4 {e x₁ x₂ : ℝ} (he : 13 / 5 ≤ e) (he' : e ≤ 3) (h1 : 2 ≤ x₁) (h12 : x₁ ≤ x₂)
    (h2 : x₂ ≤ 13 / 6) : casPhiC x₂ (1 / 19) e ≤ casPhiC x₁ (1 / 19) e := by
  set a := 1 + e * (1 / 19) with ha_def
  have ha : 108 / 95 ≤ a := by rw [ha_def]; linarith
  have ha' : a ≤ 22 / 19 := by rw [ha_def]; linarith
  have ha0 : 0 < a := by linarith
  -- `Φ = Γ(x, U) - (r₀(x, a, v) + (U - v)ρ)/7` on the boundary
  have hfun : ∀ x, casPhiC x (1 / 19) e = casClosedG x (ssUbar x (x * (1 + 1 / 19))) -
      (casW4R0 x a (casW4v x) +
        (ssUbar x (x * (1 + 1 / 19)) - casW4v x) * casW4rho x a) / 7 := by
    intro x
    rw [← casW4_R0_affine]
    rfl
  have hd : ∀ x ∈ Icc (2 : ℝ) (13 / 6), HasDerivAt (fun x => casPhiC x (1 / 19) e)
      ((casW4Gx x (ssUbar x (x * (1 + 1 / 19))) +
          casW4Gu x (ssUbar x (x * (1 + 1 / 19))) * casW4U1 x) -
        (casW4f x a + ((casW4U1 x - 9 / 1000) * casW4rho x a +
          (ssUbar x (x * (1 + 1 / 19)) - casW4v x) *
            (casW4C (a - 1) (x - 2) / (361 * a * casW4K x a ^ 3)))) / 7) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hU := casW4_U_deriv hx.1
    have := (casW4_G_deriv hx0 hU).fun_sub (((casW4_ell_deriv hx0 ha0).fun_add
      ((hU.fun_sub (casW4_v_deriv x)).fun_mul (casW4_rho_deriv hx0 ha0))).div_const 7)
    refine (this.congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => hfun y)
  refine jet_anti_of hd (fun x hx => ?_) h1 h12 h2
  obtain ⟨hx, hx'⟩ := hx
  have hx0 : 0 < x := by linarith
  obtain ⟨hUv, hU19, hUs⟩ := casW4_U_bounds hx hx'
  obtain ⟨hp, hp'⟩ := casW4_U1_bounds hx hx'
  have hv : casW4v x = 757 / 1000 + 9 / 1000 * (x - 2) := rfl
  -- the Casimir slope
  have hG := casW4_Gamma_slope (u := ssUbar x (x * (1 + 1 / 19))) (p := casW4U1 x) hx hx'
    (by linarith) hU19.le (fun h => (hUs h).le) (by linarith) hp'.le
  -- `f > -9/200`
  have hf : -9 / 200 < casW4f x a := by
    have e := casW4_f_eq hx0 ha0
    have hN := casW4_N_pos hx hx' ha ha'
    have hCs : 0 < casW4Cs x a := by unfold casW4Cs; positivity
    have hK := casW4_K_pos x a hx0
    have : 0 < casW4N x a / (45125 * a * casW4Cs x a ^ 2 * casW4K x a ^ 3) := by positivity
    linarith
  -- the two positive coefficients
  have hr := casW4_rho_pos hx (by linarith) ha'
  have hC : 0 < casW4C (a - 1) (x - 2) / (361 * a * casW4K x a ^ 3) := by
    have := casW4_C_pos (c := a - 1) (h := x - 2) (by linarith) (by linarith) (by linarith)
    have hK := casW4_K_pos x a hx0
    positivity
  have t1 : 0 ≤ (casW4U1 x - 9 / 1000) * casW4rho x a :=
    mul_nonneg (by linarith) hr.le
  have t2 : 0 ≤ (ssUbar x (x * (1 + 1 / 19)) - casW4v x) *
      (casW4C (a - 1) (x - 2) / (361 * a * casW4K x a ^ 3)) :=
    mul_nonneg (by rw [hv]; linarith) hC.le
  linarith

end SmoothedOctagon
