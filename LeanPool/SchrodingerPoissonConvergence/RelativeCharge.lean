/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.AreaWork

/-! # Carrier-normalized charge as a relative matter norm -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex Finset LeanDirac Stage1Native.SharedAction
open LeanGauge.Matter (cross)
noncomputable section

/-- The relative matter norm can use the carrier-normalized charge, at the
    cost of a quadratic adjusted time increment. This bound is pointwise
    and therefore also applies on any finite observation set. -/
theorem carrier_density_coercive (p : ℕ → Profile CubicSite) (z : ℂ)
    (hz : z.im ≠ 0) (n : ℕ) (i : CubicSite) :
    ‖p n i‖ ^ 2 ≤ 2 * carrierDensity p z n i +
      (‖carrierMismatch p z n i‖ / |z.im|) ^ 2 := by
  have hh := carrier_density_error_bound p z hz n i
  rw [Complex.normSq_eq_norm_sq] at hh
  have hl := (abs_le.mp hh).1
  rw [mul_div_assoc] at hl
  nlinarith only [hl, sq_nonneg (‖p n i‖ - ‖carrierMismatch p z n i‖ / |z.im|)]

/-- Common real onsite potentials cannot change the relative charge.
    Only the difference in χ, acting on the prepared matter, contributes
    at leading onsite order. -/
theorem leading_onsite_error_charge (p b u v : ℂ) :
    cross u (-38 * (↑b.re : ℂ) * u - 38 * (↑v.re : ℂ) * (p + u)) =
      -38 * v.re * cross u p := by
  simp [cross, Complex.mul_re, Complex.mul_im]
  ring

/-- A norm bound on the only leading onsite source of relative charge.
    The reference matter enters with spatial exponent three. -/
theorem leading_charge_source_sum (s : Finset CubicSite) (p b u v : Profile CubicSite)
    {P U V : ℝ} (hP : 0 < P) (hU : 0 < U) (hV : 0 < V)
    (hp : SpatialBound 3 p P) (hu : SpatialBound 2 u U) (hv : SpatialBound 6 v V) :
    (∑ i ∈ s, |cross (u i)
      (-38 * (↑(b i).re : ℂ) * u i - 38 * (↑(v i).re : ℂ) * (p i + u i))|) ≤
        38 * P * U * V := by
  have hs := sum_mixed_l3_l2_l6 s (fun i => ‖p i‖) (fun i => ‖u i‖) (fun i => ‖v i‖)
    (fun _ => norm_nonneg _) hP hU hV (hp.2 s) (hu.2 s) (hv.2 s)
  calc
    _ ≤ ∑ i ∈ s, 38 * (‖p i‖ * ‖u i‖ * ‖v i‖) := by
      apply sum_le_sum
      intro i _
      rw [leading_onsite_error_charge, abs_mul, abs_mul, abs_of_neg (by norm_num : (-38 : ℝ) < 0)]
      have hc : |cross (u i) (p i)| ≤ ‖u i‖ * ‖p i‖ :=
        (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, norm_star])
      have hb := mul_le_mul (Complex.abs_re_le_norm (v i)) hc (abs_nonneg _) (norm_nonneg _)
      calc
        _ ≤ 38 * (‖v i‖ * (‖u i‖ * ‖p i‖)) := by
          simpa only [neg_neg, mul_assoc] using mul_le_mul_of_nonneg_left hb (by norm_num : 0 ≤
            (38 : ℝ))
        _ = _ := by ring
    _ ≤ _ := by
      rw [← mul_sum]
      have hm := mul_le_mul_of_nonneg_left hs (by norm_num : 0 ≤ (38 : ℝ))
      simpa only [mul_assoc] using hm

private theorem error_current_eq_pair_flux (u : Profile CubicSite) (i : CubicSite) :
    cross (u i) (stencil infiniteC19 u i) =
      ∑ d : C19Neighbor, pairFlux infiniteC19 (fun j => I * u j) u i d := by
  have he (x y : ℂ) : realPair (I * x) y = cross x y := by
    simp [realPair, cross, Complex.mul_re, Complex.mul_im]
    ring
  have hz (x : ℂ) : cross x x = 0 := by
    simp [cross, Complex.mul_im]
    ring
  have hb : bondPair infiniteC19 (fun j => I * u j) u i = 0 := by
    unfold bondPair
    simp only [edgeDifference, ← mul_sub, he, hz, mul_zero, sum_const_zero]
  simpa only [he, hb, add_zero] using pair_stencil_flux infiniteC19 (fun j => I * u j) u i

/-- Relative charge balance at a native time link. The free spatial term
    is an explicitly antisymmetric flux. The other term is the exact
    nonlinear matter input and its reference defect. -/
theorem live_relative_charge_step (h : ℝ) (p0 c0 p1 c1 : Profile CubicSite)
    (ref : History) (n : ℕ) (i : CubicSite) :
    let live := polarizedHistory h p0 c0 p1 c1
    let U := fun j x => (live j).1 x - (ref j).1 x
    linkCharge U (n + 1) i - linkCharge U n i =
      h ^ 2 * (∑ d : C19Neighbor, pairFlux infiniteC19 (fun j => I * U (n + 1) j) (U (n + 1)) i d) +
      cross (U (n + 1) i) (matterErrorInput h live ref n i) := by
  let live := polarizedHistory h p0 c0 p1 c1
  let U := fun j x => (live j).1 x - (ref j).1 x
  have hn := (live_error_updates h p0 c0 p1 c1 ref n i).1
  change U (n + 2) i = 2 * U (n + 1) i - U n i +
    (h : ℂ) ^ 2 * matterFree (U (n + 1)) i + matterErrorInput h live ref n i at hn
  change cross (U (n + 1) i) (U (n + 2) i) - cross (U n i) (U (n + 1) i) =
    h ^ 2 * (∑ d : C19Neighbor, pairFlux infiniteC19 (fun j => I * U (n + 1) j) (U (n + 1)) i d) +
      cross (U (n + 1) i) (matterErrorInput h live ref n i)
  rw [hn, ← error_current_eq_pair_flux]
  simp only [cross, matterFree, ← Complex.ofReal_pow, Complex.mul_im, Complex.mul_re,
    star_def, conj_re, conj_im, Complex.add_im, Complex.add_re, Complex.sub_im, Complex.sub_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.im_ofNat, Complex.re_ofNat]
  ring

/-- Summing the exact relative charge law cancels the entire free C19
    transport. The source left in the total relative charge is the
    nonlinear matter difference and the reference defect. -/
theorem live_total_relative_charge_step (h : ℝ) (p0 c0 p1 c1 : Profile CubicSite)
    (ref : History) (n : ℕ) :
    let live := polarizedHistory h p0 c0 p1 c1
    let U := fun j x => (live j).1 x - (ref j).1 x
    Summable (linkCharge U n) → Summable (linkCharge U (n + 1)) →
    Summable (fun e : CubicSite × C19Neighbor =>
      pairFlux infiniteC19 (fun j => I * U (n + 1) j) (U (n + 1)) e.1 e.2) →
    (∑' i, linkCharge U (n + 1) i) - (∑' i, linkCharge U n i) =
      ∑' i, cross (U (n + 1) i) (matterErrorInput h live ref n i) := by
  intro live U hold hnew hflux
  let F (i : CubicSite) := ∑ d : C19Neighbor,
    pairFlux infiniteC19 (fun j => I * U (n + 1) j) (U (n + 1)) i d
  have hF : Summable F := by simpa only [F, tsum_fintype] using hflux.prod
  have hzero : (∑' i, F i) = 0 :=
    total_pair_flux_zero infiniteC19 (fun j => I * U (n + 1) j) (U (n + 1)) hflux
  have he (i : CubicSite) : linkCharge U (n + 1) i - linkCharge U n i =
      h ^ 2 * F i + cross (U (n + 1) i) (matterErrorInput h live ref n i) :=
    live_relative_charge_step h p0 c0 p1 c1 ref n i
  have hs : Summable (fun i => cross (U (n + 1) i) (matterErrorInput h live ref n i)) := by
    have hh := (hnew.sub hold).sub (hF.mul_left (h ^ 2))
    convert hh using 1
    funext i
    rw [he]
    ring
  rw [← hnew.tsum_sub hold]
  simp_rw [he]
  rw [(hF.mul_left (h ^ 2)).tsum_add hs, tsum_mul_left, hzero, mul_zero, zero_add]

end
end C19SchrodingerPoisson
