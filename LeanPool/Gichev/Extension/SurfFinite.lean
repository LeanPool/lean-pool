/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.SurfReduction

/-!
# Finite orders of isolated common zeros of harmonic germs
-/

@[expose] public section

/-!
For harmonic functions the positive finite orders follow from isolation
of a common zero. A nontrivial analytic germ has a finite order, and a
real harmonic germ vanishing at the centre has a zero on every small circle.
-/

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
open Filter Topology Real InnerProductSpace
open scoped ContDiff

variable {u v : Plane}

lemma analytic_finite (h : AnalyticAt ℝ u 0) (e : u 0 = 0)
    (n : ¬ u =ᶠ[𝓝 0] 0) : ∃ k > 0, JetOrder u k := by
  classical
  have E : ∃ i, iteratedFDeriv ℝ i u 0 ≠ 0 := by
    by_contra! h0
    apply n
    obtain ⟨p, r, a⟩ := h
    filter_upwards [Metric.eball_mem_nhds (0 : ℂ) a.r_pos] with z hz
    have H := a.hasSum_iteratedFDeriv hz
    simpa [h0] using H.tsum_eq.symm
  let k := Nat.find E
  have nk : iteratedFDeriv ℝ k u 0 ≠ 0 := Nat.find_spec E
  refine ⟨k, Nat.pos_of_ne_zero ?_, fun i hi => by_contra fun t => ?_, nk⟩
  · intro z
    apply nk
    rw [z]
    ext
    simp [e]
  exact (not_le_of_gt hi) (Nat.find_min' E t)

lemma harmonic_smooth (h : HarmonicAt u 0) : Smooth u := by
  filter_upwards [h.eventually] with z hz
  exact (HarmonicAt.analyticAt (show HarmonicAt u z from hz)).contDiffAt

theorem harmonic_zeros (h : HarmonicAt u 0) (e : u 0 = 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ x, u (rayPt r x) = 0 := by
  by_cases n : u =ᶠ[𝓝 0] 0
  · filter_upwards [all_small_circles n] with r hr
    exact ⟨0, hr 0⟩
  obtain ⟨k, hk, o⟩ := analytic_finite (HarmonicAt.analyticAt h) e n
  obtain ⟨r, nr⟩ := o.limits (harmonic_smooth h)
  obtain ⟨c, ec⟩ := harmonic_ray_limits h hk r
  have nc : c ≠ 0 := by
    intro eq
    apply nr
    ext z
    simp [ec, eq, piece]
  obtain ⟨b, t, nb, w⟩ := piece_wave k c
  change ∀ x, piece k c (phase x) = b * rot k t x at w
  have bp : 0 < b := nb.lt_of_ne (by
    intro hb
    apply nc
    apply piece_inj hk
    intro x
    simpa [piece, ← hb] using w x)
  let x := t / k
  let y := (π + t) / k
  have kp : (0 : ℝ) < k := by positivity
  have xy : x ≤ y := div_le_div_of_nonneg_right (by linarith [pi_pos]) kp.le
  have a : 0 < taylorTerm u k (phase x) := by
    rw [ec, w x]
    simpa [x, rot, mul_div_cancel₀ _ kp.ne'] using bp
  have d : taylorTerm u k (phase y) < 0 := by
    rw [ec, w y]
    simpa [y, rot, mul_div_cancel₀ _ kp.ne'] using bp
  filter_upwards [all_small_circles (harmonic_smooth h),
    (r.on_circle x).eventually (eventually_gt_nhds a),
    (r.on_circle y).eventually (eventually_lt_nhds d), self_mem_nhdsWithin] with s c' p q hs
  have sp : 0 < s := hs
  have ps := (div_pos_iff_of_pos_right (pow_pos sp k)).mp p
  have qs : u (rayPt s y) < 0 := by
    simpa using (div_lt_iff₀ (pow_pos sp k)).mp q
  have cc : Continuous (fun t => u (rayPt s t)) := by
    have t : Continuous (rayPt s) := by unfold rayPt phase;fun_prop
    exact continuous_iff_continuousAt.mpr fun x =>
      (c' x).continuousAt.comp t.continuousAt
  obtain ⟨w, _, hw⟩ := intermediate_value_Icc' xy cc.continuousOn ⟨qs.le, ps.le⟩
  exact ⟨w, hw⟩

lemma harmonic_nonflat (h : HarmonicAt v 0) (e : v 0 = 0)
    (i : Isolated (couple u v)) : ¬ u =ᶠ[𝓝 0] 0 := by
  intro z
  unfold Isolated at i
  rw [eventually_nhdsWithin_iff] at i
  have H : ∀ᶠ r in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [all_small_circles z, all_small_circles i, harmonic_zeros h e,
      self_mem_nhdsWithin] with r hr hi hz hp
    obtain ⟨x, hx⟩ := hz
    have rp : 0 < r := hp
    exact hi x (norm_pos_iff.mp (by rw [rayPt_norm rp.le];exact rp)) (Complex.ext (hr x) hx)
  exact H.exists.choose_spec

theorem harmonic_orders (h : HarmonicAt u 0) (g : HarmonicAt v 0)
    (e : u 0 = 0) (f : v 0 = 0) (i : Isolated (couple u v)) :
    (∃ k > 0, JetOrder u k) ∧ (∃ l > 0, JetOrder v l) := by
  have j : Isolated (couple v u) := by
    filter_upwards [i] with z hz
    intro t
    exact hz (Complex.ext (congrArg Complex.im t) (congrArg Complex.re t))
  exact ⟨analytic_finite (HarmonicAt.analyticAt h) e (harmonic_nonflat g f i),
    analytic_finite (HarmonicAt.analyticAt g) f (harmonic_nonflat h e j)⟩

end ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
end
