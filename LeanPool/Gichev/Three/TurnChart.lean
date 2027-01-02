/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.PlaneIndex

/-!
# Local index under rotations and changes of sign
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Filter Topology unitInterval Real InnerProductSpace

/-- Rotate the argument through angle `x` and scale the value of the germ by `a`. -/
def change (a x : ℝ) (u : ℂ → ℝ) (z : ℂ) := a * u (z * phase x)
/-- Scaling one component by nonzero `a` reverses the index exactly when `a < 0`. -/
def orient (a : ℝ) (D : ℤ) := if 0 < a then D else -D
lemma phase_nonzero (x) : phase x ≠ 0 := Complex.exp_ne_zero _
lemma phase_add (x y) : phase (x + y) = phase x * phase y := by
  rw [phase, phase, phase, Complex.ofReal_add, add_mul, Complex.exp_add]
lemma phase_neg (x) : phase (-x) = (phase x)⁻¹ := by
  rw [phase, phase, Complex.ofReal_neg, neg_mul, Complex.exp_neg]

variable {k : ℕ} {u v : ℂ → ℝ} {D : ℤ} {C : ℂ}
lemma Leading.transformed (h : Leading u k C) (hk : k > 0) (a x : ℝ) :
    Leading (change a x u) k (a * (phase x ^ k * C)) := by
  obtain ⟨F, ha, f0, he⟩ := factor_germ hk h
  let G (z : ℂ) := (a : ℂ) * (phase x ^ k * F (z * phase x))
  have p : AnalyticAt ℂ (fun z : ℂ => z * phase x) 0 :=
    analyticAt_id.fun_mul analyticAt_const
  have t : Tendsto (fun z : ℂ => z * phase x) (𝓝 0) (𝓝 0) := by
    simpa using p.continuousAt.tendsto
  have ga : AnalyticAt ℂ G 0 := analyticAt_const.fun_mul (analyticAt_const.fun_mul
    ((show AnalyticAt ℂ F (0 * phase x) by simpa using ha).comp (f:=fun z => z * phase x) p))
  have e : change a x u =ᶠ[𝓝 0] shell k G := by
    filter_upwards [t.eventually he] with z hz
    rw [change, hz, shell, shell, piece, piece, mul_pow]
    unfold G
    rw [show z ^ k * (↑a * (phase x ^ k * F (z * phase x))) =
       (a : ℂ) * (z ^ k * phase x ^ k * F (z * phase x)) by ring]
    simp
  have hg := shell_leading hk ga
  rw [show G 0 = a * (phase x ^ k * C) by simp [G, f0]] at hg
  refine ⟨(harmonicAt_congr_nhds e).mpr hg.1, e.self_of_nhds.trans hg.2.1, fun y => ?_⟩
  apply (hg.2.2 y).congr'
  filter_upwards [(rayPt_tendsto y).eventually e] with r hr
  rw [hr]

theorem change_index (hu : HarmonicAt u 0) (hv : HarmonicAt v 0)
    (h : LocalDegree (couple u v) D) {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    LocalDegree (couple (change a x u) (change 1 x v)) (orient a D) := by
  filter_upwards [h, all_small_circles (hu.eventually.and hv.eventually),
    self_mem_nhdsWithin] with r hw hc hr
  let Z (s t : I) := ringPt r t * phase (s * x)
  have hcZ : Continuous (Function.uncurry Z) := by
    unfold Function.uncurry Z ringPt rayPt phase
    fun_prop
  have eq (s t : I) : Z s t = rayPt r (2 * π * t + s * x) := by
    simp [rayPt, ringPt, Z, phase_add, mul_assoc]
  have cu : Continuous (fun p : I × I => u (Z p.1 p.2)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have d : ContinuousAt u (Z p.1 p.2) := by rw [eq];exact (hc _).1.1.continuousAt
    exact d.comp (f:=Function.uncurry Z) hcZ.continuousAt
  have cv : Continuous (fun p : I × I => v (Z p.1 p.2)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have d : ContinuousAt v (Z p.1 p.2) := by rw [eq];exact (hc _).2.1.continuousAt
    exact d.comp (f:=Function.uncurry Z) hcZ.continuousAt
  let A (s : I) := 1 - (s : ℝ) + s*|a|
  let L (s t : I) := (⟨A s * u (Z s t), v (Z s t)⟩ : ℂ)
  have lc : Continuous (Function.uncurry L) := by
    have ca : Continuous (fun p : I × I => A p.1) := by unfold A;fun_prop
    exact joined_cont (ca.mul cu) cv
  have le (s : I) : L s 1 = L s 0 := by simp [L, Z, ring_close]
  have nz (s t : I) : L s t ≠ 0 := by
    have pos : 0 < A s := by
      unfold A
      rcases s.property.1.eq_or_lt with h0|hs
      · simp [←h0]
      exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr s.property.2) (mul_pos hs (abs_pos.mpr ha))
    have hn : couple u v (Z s t) ≠ 0 := by
      obtain ⟨j, hj⟩ := point_in_circle (Z s t)
      rw [eq, rayPt_norm (show 0 < r from hr).le, ←eq] at hj
      simpa only [hj] using hw.1 j
    intro h0
    have ux :=
      (mul_eq_zero.mp (show A s * u (Z s t) = 0 from congrArg Complex.re h0)).resolve_left pos.ne'
    have vx : v (Z s t) = 0 := congrArg Complex.im h0
    exact hn (Complex.ext ux vx)
  have z : L 0 = fun t => couple u v (ringPt r t) := by funext t;simp [L, A, Z, phase, couple]
  rw [←z, winds_homotopy L lc le nz] at hw
  unfold orient
  split_ifs with hp
  · have e : L 1 = fun t => couple (change a x u) (change 1 x v) (ringPt r t) := by
      funext t;simp [change, couple, L, A, Z, abs_of_pos hp]
    exact e ▸ hw
  have e : (fun t => (-1 : ℂ) * starRingEnd ℂ (L 1 t)) =
      fun t => couple (change a x u) (change 1 x v) (ringPt r t) := by
    funext t;apply Complex.ext <;> simp [change, couple, L, A, Z, abs_of_nonpos (not_lt.mp hp)]
  rw [←e]
  simpa only [zero_add] using (Winds.const (show (-1 : ℂ) ≠ 0 by norm_num)).mul hw.conj
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
