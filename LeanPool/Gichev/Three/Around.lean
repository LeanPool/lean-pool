/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Phases

/-!
# Local degree under changes of coordinates
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Filter Topology unitInterval Real

/-- Both components are evaluated on a positively oriented Euclidean circle. -/
def couple (u v : ℂ → ℝ) (z : ℂ) : ℂ := ⟨u z, v z⟩
/-- The counterclockwise parametrization of the circle of radius `r > 0` in one unit of time. -/
def ringPt (r : ℝ) (t : I) := rayPt r (((2 : ℕ) : ℝ) * π * t)
/-- On each sufficiently small circle about zero the winding number of `f` is `D`. -/
def LocalDegree (f : ℂ → ℂ) (D : ℤ) :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), Winds (fun t => f (ringPt r t)) D

lemma ring_close (r : ℝ) : ringPt r 1 = ringPt r 0 := by
  simpa [ringPt] using rayPt_periodic r 0

lemma point_in_circle (z : ℂ) : ∃ t, ringPt ‖z‖ t = z := by
  let x := z.arg
  let j : ℤ := ⌊x / (2 * π)⌋
  let t : I := ⟨Int.fract (x / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have e : x = 2 * π * t + j * (2 * π) := by
    change x = 2 * π * (x / (2 * π) - j) + j * (2 * π)
    rw [mul_sub, mul_div_cancel₀ _ two_pi_pos.ne'];ring
  have h : rayPt ‖z‖ x = z := Complex.norm_mul_exp_arg_mul_I z
  rw [e, ←zsmul_eq_mul, (rayPt_periodic ‖z‖).zsmul j (2 * π * t)] at h
  exact ⟨t, h⟩

variable {f g : ℂ → ℂ} {D : ℤ}
lemma LocalDegree.isolated (h : LocalDegree f D) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ≠ 0 := by
  have tt : Tendsto (fun z : ℂ => ‖z‖) (𝓝[≠] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (continuous_norm.continuousWithinAt (x:=(0 : ℂ)) (s:={(0 : ℂ)}ᶜ)).tendsto
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact norm_pos_iff.mpr hz
  filter_upwards [tt.eventually h] with z hw
  obtain ⟨t, ht⟩ := point_in_circle z
  simpa only [ht] using hw.1 t

lemma LocalDegree.congr (h : LocalDegree f D) (e : f =ᶠ[𝓝 0] g) : LocalDegree g D := by
  filter_upwards [h, all_small_circles e] with r hr he
  rwa [show (fun t => g (ringPt r t)) = (fun t => f (ringPt r t)) from
    funext fun t => (he (2 * π * t)).symm]

/-- The straight segment from the unit multiplier to `H z`, parametrized by `s`. -/
def stretch (H : ℂ → ℂ) (z : ℂ) (s : I) := 1 + (s : ℝ) * (H z - 1)

lemma stretch_dist {H : ℂ → ℂ} {z : ℂ} (h : ‖H z - 1‖ < 1) (s : I) :
    stretch H z s ≠ 0 ∧ ‖stretch H z s‖ < 2 := by
  have a : ‖((s : ℝ) : ℂ) * (H z - 1)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.property.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) s.property.2) h
  constructor
  · intro b
    rw [show ((s : ℝ) : ℂ) * (H z - 1) = -1 from eq_neg_of_add_eq_zero_right b,
      norm_neg, norm_one] at a
    exact lt_irrefl _ a
  exact lt_of_le_of_lt (norm_add_le _ _) (by rw [norm_one];linarith)

lemma LocalDegree.change_coordinates (h : LocalDegree f D)
    (hf : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt f z)
    {H : ℂ → ℂ} (ha : AnalyticAt ℂ H 0) (h0 : H 0 = 1) :
    LocalDegree (fun z => f (z * H z)) D := by
  have nn := h.isolated
  rw [eventually_nhdsWithin_iff] at nn
  obtain ⟨δ, hδ, small⟩ := Metric.eventually_nhds_iff.mp (hf.and nn)
  have near : ∀ᶠ z in 𝓝 (0 : ℂ), ‖H z - 1‖ < 1 := by
    simpa [h0, dist_eq_norm] using ha.continuousAt.eventually (Metric.ball_mem_nhds (H 0) one_pos)
  filter_upwards [h, self_mem_nhdsWithin,
    (eventually_lt_nhds (half_pos hδ)).filter_mono nhdsWithin_le_nhds,
    all_small_circles (ha.eventually_analyticAt.and near)] with r hw hr rd a
  have rp : 0 < r := hr
  let R (p : I × I) := ringPt r p.2
  let P (p : I × I) := R p * stretch H (R p) p.1
  have A (p : I × I) : AnalyticAt ℂ H (R p) ∧ ‖H (R p) - 1‖ < 1 := a _
  have smallP (p) : ContinuousAt f (P p) ∧ f (P p) ≠ 0 := by
    have e : ‖R p‖ = r := rayPt_norm rp.le _
    have c := stretch_dist (A p).2 p.1
    have d : dist (P p) 0 < δ := by
      unfold P
      rw [dist_zero_right, norm_mul, e]
      exact lt_trans (mul_lt_mul_of_pos_left c.2 rp) (by linarith)
    have nz : P p ≠ 0 := mul_ne_zero (norm_pos_iff.mp (e.symm ▸ rp)) c.1
    exact ⟨(small d).1, (small d).2 nz⟩
  have cr : Continuous R := by unfold R ringPt rayPt phase;fun_prop
  have ch : Continuous (fun p => H (R p)) :=
    continuous_iff_continuousAt.mpr fun p => (A p).1.continuousAt.comp cr.continuousAt
  have cp : Continuous P := by
    have cs : Continuous (fun p : I × I => ((p.1 : ℝ) : ℂ)) := by fun_prop
    exact cr.mul (continuous_const.add (cs.mul (ch.sub continuous_const)))
  let L (s t : I) := f (P (s, t))
  have lc : Continuous (Function.uncurry L) :=
    continuous_iff_continuousAt.mpr fun p => (smallP p).1.comp cp.continuousAt
  have le (s : I) : L s 1 = L s 0 := by simp [L, P, R, ring_close]
  have z : L 0 = fun t => f (ringPt r t) := by funext t;simp [L, P, R, stretch]
  have o : L 1 = fun t => f (ringPt r t * H (ringPt r t)) := by funext t;simp [L, P, R, stretch]
  rw [←z, winds_homotopy L lc le (fun s t => (smallP (s, t)).2), o] at hw
  exact hw
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
