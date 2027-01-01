/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19KortewegDeVries.StationaryPhaseAction
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Second-order radial closure and projected phase curvature -/

@[expose] public section

namespace C19KdV.Packet

open C19KdV.ActionJet C19Jeans C19Bogoliubov Complex
noncomputable section

/-- Quadratic density data on a ray, with the ordinary derivative as the
third parameter. -/
def densityRay (v dv ddv l : ℝ) : ℝ := v+dv*l+ddv*l^2/2

/-- Second derivative of the exact matter carrier symbol minus its area term. -/
def matterRadialRhs (s : ℝ) : ℝ :=
  2*(velocity s)^2*carrierCos seed - 24*density*(1+direction s)^2/361

/-- Second derivative of the regulator kinetic symbol minus both gradient terms. -/
def regulatorRadialRhs (s : ℝ) : ℝ :=
  2*(velocity s)^2*(direction s)^2 - 24*(direction s)^2 -
    24*population*(1+direction s)^2/361

/-- Solve the second-order regulator density row with the actual well curvature. -/
def regulatorSecond (s : ℝ) : ℝ :=
  (regulatorRadialRhs s - matterRadialRhs s - curvature*(regulatorResponse s)^2) /
    (slope-1)

/-- The second matter density coefficient from its own radial row. -/
def matterSecond (s : ℝ) : ℝ := matterRadialRhs s - regulatorSecond s

theorem second_radial_rows (s : ℝ) :
    matterSecond s + regulatorSecond s = matterRadialRhs s ∧
    matterSecond s + slope*regulatorSecond s + curvature*(regulatorResponse s)^2 =
      regulatorRadialRhs s := by
  have h : slope-1 ≠ 0 := sub_ne_zero.mpr seed_well_slope.ne'
  constructor
  · unfold matterSecond
    ring
  · unfold matterSecond regulatorSecond
    field_simp [h]
    ring

/-- Native plane phase current contracted with the chosen comoving phase
direction. Temporal and spatial terms use the centered tick and the
combined axis face and edge weights. -/
def rayCurrent (a b : ℝ → ℝ) (s l : ℝ) : ℝ :=
  let c := velocity s
  let y := direction s
  let q := Complex.arg (carrier seed)
  show ℝ from -(c/timeStep) *
    (a l * Real.sin (q+(-c*timeStep)*l)+y*b l * Real.sin ((-c*timeStep*y)*l)) -
    12 * (y*b l*Real.sin (y*l) +
      (1+y)*(a l*b l)*Real.sin ((1+y)*l)/361)

/-- The second derivative from the time-link and bond terms on the
density-corrected ray. -/
def currentCurvature (s : ℝ) : ℝ :=
  let c := velocity s
  let y := direction s
  let b' := regulatorResponse s
  let a' := -slope*b'
  show ℝ from -(c*temporalFirst*matterSecond s)/2 + 2*a'*c^2*carrierCos seed +
    population*timeStep^2*temporalFirst*c^3/2 + 2*b'*c^2*y^2 -
    24*b'*y^2 - 24*(a'*density+population*b')*(1+y)^2/361

/-- Multiplying the two second-order radial rows by the tangent populations
eliminates the regulator corrector from the projected phase curvature. -/
theorem weighted_second_radial (s : ℝ) :
    (-velocity s * temporalFirst)*matterSecond s =
      (-slope*regulatorResponse s)*matterRadialRhs s +
        regulatorResponse s*regulatorRadialRhs s -
          curvature*(regulatorResponse s)^3 := by
  obtain ⟨h1,h2⟩ := second_radial_rows s
  have ht := stationary_density_linear s
  linear_combination (-slope*regulatorResponse s)*h1 + regulatorResponse s*h2 +
    matterSecond s*ht

theorem current_curvature_is_stationary_jet {s : ℝ} (hs : 0 ≤ s) :
    2*currentCurvature s = regulatorResponse s * normalizedThird s := by
  have ht := weighted_second_radial s
  have hstat := stationary_density_linear s
  have hv : velocity s^2 = 6*s := Real.sq_sqrt (by positivity)
  unfold currentCurvature normalizedThird matterRadialRhs regulatorRadialRhs at *
  dsimp only
  linear_combination ht - (population*timeStep^2*(velocity s)^2)*hstat +
    (regulatorResponse s*(population*timeStep^2*(slope-1) +
      6*((direction s)^2-slope*carrierCos seed)))*hv

theorem current_curvature_pos {s : ℝ} (hs : s ∈ slowBand) :
    0 < currentCurvature s := by
  have hpos : 0 < s := lt_trans (by norm_num : (0:ℝ) < 64/1000) hs.1
  have h := current_curvature_is_stationary_jet hpos.le
  linarith [mul_pos (regulator_response_pos hpos) (normalized_third_pos hs)]

private theorem density_ray_hasDeriv (v dv ddv l : ℝ) :
    HasDerivAt (densityRay v dv ddv) (dv+ddv*l) l := by
  have hx := hasDerivAt_id l
  convert (((hx.const_mul dv).const_add v).add
    (((hx.pow 2).const_mul ddv).div_const 2)) using 1
  · funext x
    unfold densityRay
    simp only [Pi.add_apply, Pi.pow_apply, id_eq]
  · simp only [id_eq]
    ring

private theorem sine_current_second {f df : ℝ → ℝ} {ddf : ℝ}
    (hf : ∀ l, HasDerivAt f (df l) l) (hdd : HasDerivAt df ddf 0) (q k : ℝ) :
    HasDerivAt (deriv (fun l => f l * Real.sin (q+k*l)))
      (ddf*Real.sin q+2*df 0*k*Real.cos q-f 0*k^2*Real.sin q) 0 := by
  have hsin (l : ℝ) : HasDerivAt (fun x => Real.sin (q+k*x))
      (Real.cos (q+k*l)*k) l := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (q+k*l)).comp l
      (((hasDerivAt_id l).const_mul k).const_add q)
  have hcos (l : ℝ) : HasDerivAt (fun x => Real.cos (q+k*x))
      (-(Real.sin (q+k*l))*k) l := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (q+k*l)).comp l
      (((hasDerivAt_id l).const_mul k).const_add q)
  have he : deriv (fun l => f l * Real.sin (q+k*l)) =
      fun l => df l * Real.sin (q+k*l) + f l*(Real.cos (q+k*l)*k) :=
    funext fun l => ((hf l).mul (hsin l)).deriv
  rw [he]
  convert (hdd.mul (hsin 0)).add ((hf 0).mul ((hcos 0).mul_const k)) using 1
  simp only [mul_zero, add_zero]
  ring

/-- The two density profiles through the second radial response. -/
def matterRay (s : ℝ) : ℝ → ℝ :=
  densityRay population (-slope*regulatorResponse s) (matterSecond s)

/-- Live regulator density on the same ray. -/
def regulatorRay (s : ℝ) : ℝ → ℝ :=
  densityRay density (regulatorResponse s) (regulatorSecond s)

theorem carrier_arg_values :
    Real.cos (Complex.arg (carrier seed)) = carrierCos seed ∧
    Real.sin (Complex.arg (carrier seed)) = (carrier seed).im := by
  have h := carrier_unit seed_background
  rw [Complex.normSq_eq_norm_sq] at h
  have hn : ‖carrier seed‖ = 1 := by
    have he := congrArg Real.sqrt h
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] using he
  have hne : carrier seed ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hn
    norm_num at hn
  exact ⟨by rw [Complex.cos_arg hne, hn, div_one, carrier_re],
    by rw [Complex.sin_arg, hn, div_one]⟩

theorem ray_current_second (s : ℝ) :
    HasDerivAt (deriv (rayCurrent (matterRay s) (regulatorRay s) s)) (currentCurvature s) 0 := by
  let R := regulatorResponse s
  let P := -slope*R
  let c := velocity s
  let y := direction s
  let q := Complex.arg (carrier seed)
  let h := timeStep
  let A := matterRay s
  let B := regulatorRay s
  let dA (l : ℝ) := P+matterSecond s*l
  let dB (l : ℝ) := R+regulatorSecond s*l
  have ha (l : ℝ) : HasDerivAt A (dA l) l := density_ray_hasDeriv _ _ _ _
  have hb (l : ℝ) : HasDerivAt B (dB l) l := density_ray_hasDeriv _ _ _ _
  have hda (l : ℝ) : HasDerivAt dA (matterSecond s) l := by
    simpa [dA] using ((hasDerivAt_id l).const_mul (matterSecond s)).const_add P
  have hdb (l : ℝ) : HasDerivAt dB (regulatorSecond s) l := by
    simpa [dB] using ((hasDerivAt_id l).const_mul (regulatorSecond s)).const_add R
  have hm := sine_current_second ha (hda 0) q (-c*h)
  have hχ := sine_current_second hb (hdb 0) 0 (-c*h*y)
  have hs := sine_current_second hb (hdb 0) 0 y
  have hd (l : ℝ) : HasDerivAt (A*B) (dA l*B l+A l*dB l) l := (ha l).mul (hb l)
  have hdd := ((hda 0).mul (hb 0)).add ((ha 0).mul (hdb 0))
  have harea := sine_current_second hd hdd 0 (1+y)
  have hdiff (l : ℝ) : DifferentiableAt ℝ A l ∧ DifferentiableAt ℝ B l :=
    ⟨(ha l).differentiableAt, (hb l).differentiableAt⟩
  have hsin (q k l : ℝ) : DifferentiableAt ℝ (fun x => Real.sin (q+k*x)) l := by fun_prop
  have he :
      deriv (rayCurrent A B s) =
        fun l => (deriv (fun x => A x*Real.sin (q+(-c*h)*x)) l +
          y * deriv (fun x => B x*Real.sin (0+(-c*h*y)*x)) l)*(-(c/h)) -
          12 * (y * deriv (fun x => B x*Real.sin (0+y*x)) l +
            ((1+y)/361) * deriv (fun x => (A*B) x*Real.sin (0+(1+y)*x)) l) := by
    funext l
    let F := fun x => A x*Real.sin (q+(-c*h)*x)
    let G := fun x => B x*Real.sin (0+(-c*h*y)*x)
    let H := fun x => B x*Real.sin (0+y*x)
    let I₀ := fun x => (A*B) x*Real.sin (0+(1+y)*x)
    have hF : DifferentiableAt ℝ F l := (hdiff l).1.mul (hsin _ _ _)
    have hG : DifferentiableAt ℝ G l := (hdiff l).2.mul (hsin _ _ _)
    have hH : DifferentiableAt ℝ H l := (hdiff l).2.mul (hsin _ _ _)
    have hI : DifferentiableAt ℝ I₀ l := ((hdiff l).1.mul (hdiff l).2).mul (hsin _ _ _)
    have hComb := (((hF.hasDerivAt.add (hG.hasDerivAt.const_mul y)).mul_const (-(c/h))).sub
      (((hH.hasDerivAt.const_mul y).add (hI.hasDerivAt.const_mul ((1+y)/361))).const_mul 12))
    have hfun : rayCurrent A B s = fun x =>
        (F x+y*G x)*(-(c/h)) - 12*(y*H x+((1+y)/361)*I₀ x) := by
      funext x
      dsimp [rayCurrent,F,G,H,I₀,c,y,q,h]
      ring_nf
    rw [hfun]
    exact hComb.deriv
  rw [he]
  have HH := (((hm.add (hχ.const_mul y)).mul_const (-(c/h))).sub
    (((hs.const_mul y).add (harea.const_mul ((1+y)/361))).const_mul 12))
  convert HH using 1
  · have hθ := carrier_arg_values
    simp only [Real.sin_zero, Real.cos_zero, mul_zero, add_zero, sub_zero,
      dA, dB, Pi.add_apply, Pi.mul_apply, A, B, matterRay, regulatorRay, densityRay] at *
    change currentCurvature s = _
    unfold currentCurvature temporalFirst
    dsimp only [c, y, q, h, P, R]
    rw [hθ.1, hθ.2]
    field_simp [time_pos.ne']
    ring
end

end C19KdV.Packet
