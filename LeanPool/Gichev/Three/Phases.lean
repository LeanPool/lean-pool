/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Angular waves in a complex power series
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Filter Topology unitInterval Real

/-- The point on the complex unit circle with argument `x` modulo one turn. -/
def phase (x : ℝ) : ℂ := Complex.exp (x * Complex.I)
/-- The complex point at signed radius `r` along the direction of angle `x`. -/
def rayPt (r x : ℝ) : ℂ := r * phase x
/-- The real homogeneous harmonic polynomial given by the imaginary part of `c * z^i`. -/
def piece (i : ℕ) (c : ℂ) (z : ℂ) : ℝ := (z ^ i * c).im
/-- The imaginary part of `z^i * G z` in the local factorization of a harmonic germ. -/
def shell (i : ℕ) (G : ℂ → ℂ) (z : ℂ) : ℝ := piece i (G z) z

@[simp] lemma phase_norm (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _
@[simp] lemma rayPt_norm {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : ‖rayPt r x‖ = r := by
  simp [rayPt, abs_of_nonneg hr]
lemma rayPt_periodic (r : ℝ) : Function.Periodic (rayPt r) (2 * π) := by
  intro x
  simp only [rayPt, phase, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, add_mul,
    Complex.exp_periodic _]
lemma rayPt_tendsto (x : ℝ) :
    Tendsto (fun r : ℝ => rayPt r x) (𝓝[>] 0) (𝓝 0) := by
  simpa [rayPt] using ((Complex.continuous_ofReal.mul_const (phase x)).continuousWithinAt
    (x:=0) (s:=Set.Ioi 0)).tendsto
lemma all_small_circles {P : ℂ → Prop} (hp : ∀ᶠ z in 𝓝 (0 : ℂ), P z) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x, P (rayPt r x) := by
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.mp hp
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with r hr h x
  have a : 0 < r := hr
  exact H (by rwa [dist_zero_right, rayPt_norm a.le])
lemma phase_pow (x : ℝ) (i : ℕ) : phase x ^ i = phase (i * x) := by
  simp [phase, ← Complex.exp_natCast_mul, mul_assoc]
lemma piece_on_ray (r x : ℝ) (i : ℕ) (c : ℂ) :
    piece i c (rayPt r x) = r ^ i * piece i c (phase x) := by
  simp [piece, rayPt, mul_pow, mul_assoc, ← Complex.ofReal_pow, Complex.mul_im]

lemma piece_real (x b : ℝ) (i : ℕ) :
    piece i b (phase x) = b * sn i x := by
  rw [piece, phase_pow]
  simp only [phase, sn, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add,
    Complex.exp_ofReal_mul_I_im, mul_comm (sin _) b]

lemma piece_wave (i : ℕ) (c : ℂ) : Wave i (fun x => piece i c (phase x)) := by
  refine ⟨‖c‖, π / 2 - c.arg, norm_nonneg _, fun x => ?_⟩
  change piece i c (phase x) = _
  rw [piece, phase_pow]
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I c]
  simp only [phase, rot, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re,
    zero_mul, add_zero, sub_sub_eq_add_sub]
  rw [show (i : ℝ) * x + c.arg - π / 2 = - (π / 2 - (i * x + c.arg)) by ring,
    cos_neg, cos_pi_div_two_sub, sin_add]
  ring

lemma ray_series {l : ℕ} {G : ℂ → ℂ} {b : ℝ} (hg : AnalyticAt ℂ G 0) (hb : G 0 = b) :
    ∃ M, HarmonicSeries l b (fun r x => shell l G (rayPt r x)) M := by
  obtain ⟨p, hp⟩ := hg
  let c (i : ℕ) := if i < l then (0 : ℂ) else p.coeff (i - l)
  let M (i : ℕ) (x : ℝ) := piece i (c i) (phase x)
  refine ⟨M, fun i => piece_wave i (c i), fun i hi x => ?_, fun x => ?_, ?_, fun x => ?_⟩
  · simp [M, c, hi, piece]
  · have H : p.coeff 0 = b := (hp.coeff_zero (fun _ => 1)).trans hb
    simpa [M, c, H] using piece_real x b l
  · filter_upwards [all_small_circles hp.analyticAt.eventually_analyticAt] with r hr
    refine ⟨?_, fun x => congrArg (shell l G) (rayPt_periodic r x)⟩
    apply continuous_iff_continuousAt.mpr
    intro x
    have hu : Continuous (rayPt r) := by unfold rayPt phase;fun_prop
    exact ((hu.continuousAt.pow l).mul ((hr x).continuousAt.comp hu.continuousAt)).im
  have S : ∀ᶠ r in 𝓝[>] (0 : ℝ), HasSum (fun i => r ^ i * M i x) (shell l G (rayPt r x)) := by
    filter_upwards [(rayPt_tendsto x).eventually hp.eventually_hasSum] with r hr
    rw [zero_add] at hr
    simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul] at hr
    have H := Complex.hasSum_im (hr.mul_left (rayPt r x ^ l))
    apply (hasSum_nat_add_iff' l).mp
    rw [Finset.sum_eq_zero (fun i hi => by
      simp [M, piece, c, Finset.mem_range.mp hi]), sub_zero]
    convert H using 1
    · funext j
      rw [show r ^ (j + l) * M (j + l) x = piece (j + l) (c (j + l)) (rayPt r x) from
        (piece_on_ray _ _ _ _).symm]
      simp [piece, c, pow_add, mul_assoc, mul_left_comm]
    rfl
  refine ⟨?_, S⟩
  obtain ⟨r, h, hr⟩ := (S.and (self_mem_nhdsWithin (s:=Set.Ioi (0 : ℝ)))).exists
  have hpos : 0 < r := hr
  obtain ⟨v, hv⟩ := h.summable.abs
  exact ⟨r, v, hpos, by simpa only [abs_mul, abs_pow, abs_of_pos hpos] using hv⟩
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
