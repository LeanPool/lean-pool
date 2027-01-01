/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Interval.Class

/-! # The interior Poisson estimate on the reflecting interval -/

@[expose] public section

open MeasureTheory Set Filter Topology Metric

namespace LiYau.Interval

variable {x : X} {r M N : ℝ} {f p : ℝ → ℝ}

/-- Integrate the oscillation of the derivative against an affine comparison. -/
lemma ac_remainder (hf : AbsolutelyContinuousOnInterval f 0 1) {c : ℝ} (hn : 0 ≤ N)
    (hd : ∀ᵐ (z : X) ∂volume.restrict (ball x r), |deriv f z - c| ≤ N)
    {y : X} (hy : y ∈ ball x r) :
    |f y - f x - c * ((y:ℝ) - x)| ≤ N * dist y x := by
  have ha : AbsolutelyContinuousOnInterval (fun z : ℝ => c * z) 0 1 :=
    (contDiffOn_id.absolutelyContinuousOnInterval).const_mul c
  have hi : ∀ᵐ (z : X) ∂volume.restrict (ball x r),
      ‖deriv (f - fun s => c * s) z‖ ≤ N := by
    filter_upwards [hd,ae_restrict_of_ae (ac_deriv_ae hf)] with z hz h
    rw [(h.hasDerivAt.sub ((hasDerivAt_id' (z:ℝ)).const_mul c)).deriv,mul_one,Real.norm_eq_abs]
    exact hz
  have h := (ac_lip (hf.sub ha) (k := ⟨N,hn⟩) hi).dist_le_mul y hy x
    (mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp hy)))
  change dist (f y - c * y) (f x - c * x) ≤ N * dist y x at h
  rw [Real.dist_eq] at h
  rwa [show f y - f x - c * ((y:ℝ) - x) = f y - c * y - (f x - c * x) by ring]

lemma flux_bound (hr : 0 < r) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hf : AbsolutelyContinuousOnInterval f 0 1) (hp : AbsolutelyContinuousOnInterval p 0 1)
    (h1 : p 1 = 0) (hb : ∀ y ∈ ball x (r / 2), |f y| ≤ M)
    (hd : ∀ᵐ (y : X) ∂volume.restrict (ball x (r / 2)), deriv f y = p y ∧ |deriv p y| ≤ N) :
    |p x| ≤ 8 * (M/r + r*N) := by
  have hl := ac_lip hp (x := x) (r := r/2) (k := ⟨N,hn⟩)
    (hd.mono fun y hy => by rw [Real.norm_eq_abs]; exact hy.2)
  have hx : x ∈ ball x (r/2) := mem_ball_self (by positivity)
  have H (y : X) (hy : y ∈ ball x (r/2)) : |p y - p x| ≤ r*N := by
    rw [← Real.dist_eq,mul_comm]
    exact (hl.dist_le_mul y hy x hx).trans
      (mul_le_mul_of_nonneg_left (by linarith [mem_ball.mp hy]) hn)
  by_cases ht : (x:ℝ) + r/4 ≤ 1
  · let y : X := ⟨x + r/4,by constructor <;> linarith [x.property.1]⟩
    have e : (y:ℝ) - x = r/4 := by dsimp [y]; ring
    have ed : dist y x = r/4 := by
      change dist (y:ℝ) (x:ℝ) = _
      rw [Real.dist_eq,e,abs_of_pos (by positivity)]
    have hy : y ∈ ball x (r/2) := mem_ball.mpr (by rw [ed]; linarith)
    have h := ac_remainder hf (c := p x) (mul_nonneg hr.le hn)
      (hd.and (ae_restrict_mem isOpen_ball.measurableSet) |>.mono
        fun z hz => by rw [hz.1.1]; exact H z hz.2) hy
    rw [e,ed] at h
    have he : |p x| * (r/4) ≤ 2*M + r*N*(r/4) := by
      rw [← abs_of_pos (show 0 < r/4 by positivity)]
      rw [← abs_mul,abs_of_pos (show 0 < r/4 by positivity)]
      apply abs_le.mpr
      constructor <;> linarith [abs_le.mp h,abs_le.mp (hb y hy),abs_le.mp (hb x hx)]
    field_simp
    nlinarith [mul_nonneg (sq_nonneg r) hn]
  · have hy : (1:X) ∈ ball x (r/2) := by
      change dist (1:ℝ) (x:ℝ) < r/2
      rw [Real.dist_eq,abs_of_nonneg (by linarith [x.property.2])]
      linarith
    have h := H 1 hy
    change |p 1 - p x| ≤ _ at h
    rw [h1,zero_sub,abs_neg] at h
    linarith [div_nonneg hm hr.le,mul_nonneg hr.le hn]

lemma estimate_of_flux {z : X} {u g : X → ℝ} (hr : 0 < r)
    (hm : 0 ≤ M) (hn : 0 ≤ N)
    (h : ∀ V, IsOpen V → closure V ⊆ ball z (2 * r) → ∃ (a : F) (b : H),
      Matches V a u ∧ ⇑b =ᵐ[volume.restrict V] g ∧ FluxOn V a b)
    (hu : ∀ᵐ y ∂volume.restrict (ball z (2 * r)), |u y| ≤ M)
    (hg : ∀ᵐ y ∂volume.restrict (ball z (2 * r)), |g y| ≤ N) :
    ∀ᵐ y ∂volume.restrict (ball z r), Real.sqrt (gamma u y) ≤ 8 * (M/r + r*N) := by
  let V := ball z (7*r/4)
  have ho : IsOpen V := isOpen_ball
  have hs : closure V ⊆ ball z (2*r) :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  have hs' : V ⊆ ball z (2*r) := subset_closure.trans hs
  have hV : ball z r ⊆ V := ball_subset_ball (by linarith)
  obtain ⟨a,d,ha,hd,p,hp,_,h1,he⟩ := h V ho hs
  obtain ⟨f,hf,hfa,hfd⟩ := representative a
  have eq : (fun y : X => f y) =ᵐ[volume.restrict V] u :=
    EventuallyEq.trans (EventuallyEq.symm (ae_restrict_of_ae hfa)) ha
  have hb : ∀ y ∈ V, |f y| ≤ M := by
    have e : (fun y : X => min |f y| M) =ᵐ[volume.restrict V] fun y => |f y| := by
      filter_upwards [eq,ae_restrict_of_ae_restrict_of_subset hs' hu] with y hy hy'
      exact min_eq_left (by rw [hy]; exact hy')
    have hc := (acContinuous hf).abs.continuousOn (s := V)
    exact fun y hy => min_eq_left_iff.mp
      (Measure.eqOn_of_ae_eq e (((acContinuous hf).abs.min continuous_const).continuousOn) hc
        (by rw [ho.interior_eq]; exact subset_closure) hy)
  have hder : ∀ᵐ (y : X) ∂volume.restrict V, deriv f y = p y ∧ |deriv p y| ≤ N := by
    filter_upwards [he,hd,ae_restrict_of_ae hfd,ae_restrict_of_ae_restrict_of_subset hs' hg]
      with y h' h'' h''' hy
    exact ⟨h'''.trans h'.1,by rw [h'.2,h'']; exact hy⟩
  have es := slopeD_patch ho ⟨a,ha⟩ (acContinuous hf) eq
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hV es,
    ae_restrict_of_ae_restrict_of_subset hV hder,ae_restrict_mem isOpen_ball.measurableSet]
    with y e hy hy'
  have hsub : ball y (r/2) ⊆ V := by
    intro w hw
    exact mem_ball.mpr (by linarith [dist_triangle w y z,mem_ball.mp hw,mem_ball.mp hy'])
  rw [gamma,Real.sqrt_sq_eq_abs,e,hy.1]
  exact flux_bound hr hm hn hf hp h1 (fun w hw => hb w (hsub hw))
    (ae_restrict_of_ae_restrict_of_subset hsub hder)

/-- The ball estimate for the solution class holds at every scale. -/
theorem poisson_estimate (R : ℝ) : localClass.PE R 8 := by
  intro z r hr _ u g M N h hu hg
  have hz : z ∈ ball z (2*r) := mem_ball_self (by positivity)
  have hm := (abs_nonneg _).trans (hu z hz)
  have hn := (abs_nonneg _).trans (hg z hz)
  refine estimate_of_flux (g := g) hr hm hn ?_
    ((ae_restrict_mem measurableSet_ball).mono hu) ((ae_restrict_mem measurableSet_ball).mono hg)
  intro V ho hs
  obtain ⟨a,d,ha,hd,hf⟩ := (show Spatial _ _ _ from h) V ho hs
  exact ⟨a,form.j d,ha,hd,hf⟩

/-- An integrated Poisson equation on each relatively compact patch.
Only the unknown has to admit a form lift. -/
def WeakPoisson (U : Set X) (u g : X → ℝ) : Prop :=
  ∀ W, IsOpen W → closure W ⊆ U → ∃ a : F, Matches W a u ∧
    ∀ φ, form.Test W φ → (∫ y, g y * form.j φ y) + form.energy a φ = 0

/-- Definition hub(b) with arbitrary essentially bounded data and essential
bounds on the unknown. The datum need only be measurable on the outer ball. -/
theorem weak_poisson_estimate {z : X} {u g : X → ℝ} (hr : 0 < r)
    (hm : 0 ≤ M) (hn : 0 ≤ N) (h : WeakPoisson (ball z (2 * r)) u g)
    (hmg : AEStronglyMeasurable g (volume.restrict (ball z (2 * r))))
    (hu : ∀ᵐ y ∂volume.restrict (ball z (2 * r)), |u y| ≤ M)
    (hg : ∀ᵐ y ∂volume.restrict (ball z (2 * r)), |g y| ≤ N) :
    ∀ᵐ y ∂volume.restrict (ball z r), Real.sqrt (gamma u y) ≤ 8 * (M/r + r*N) := by
  apply estimate_of_flux hr hm hn _ hu hg
  intro V hv hs
  obtain ⟨W,hw,hs',hs''⟩ := enlarge isClosed_closure.isCompact isOpen_ball hs
  obtain ⟨a,ha,hd⟩ := h W hw hs''
  let U := ball z (2*r)
  have hU : MeasurableSet U := measurableSet_ball
  have hb : MemLp (U.indicator g) 2 volume :=
    (memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr
      (MemLp.of_bound hmg N (by simpa only [Real.norm_eq_abs] using hg))
  let b := hb.toLp _
  have he : ⇑b =ᵐ[volume.restrict U] g := by
    filter_upwards [ae_restrict_of_ae hb.coeFn_toLp,ae_restrict_mem hU] with y hy hy'
    exact hy.trans (indicator_of_mem hy' _)
  have hp : LocalPoisson W a b := by
    intro φ hφ
    have H := hd φ hφ
    obtain ⟨K,_,hk,hz⟩ := hφ
    have e : (∫ y, b y * form.j φ y) = ∫ y, g y * form.j φ y := by
      apply integral_congr_ae
      filter_upwards [hb.coeFn_toLp,hz] with y h1 h2
      by_cases hy : y ∈ K
      · exact congrArg (· * form.j φ y)
          (h1.trans (indicator_of_mem (hs'' (subset_closure (hk hy))) _))
      simp [h2 hy]
    exact e ▸ H
  exact ⟨a,b,ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hs') ha,
    ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hs) he,hp.flux hw hv hs'⟩

end LiYau.Interval
