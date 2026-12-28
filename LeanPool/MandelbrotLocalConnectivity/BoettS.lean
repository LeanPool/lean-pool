/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FiniteOrbit

/-!
# Stability of the landing of external rays

`R c θ t` is a family of rays, continuous for the parameters `c` in a set `S`, with `f_c(R c θ t)
= R c (2θ) (2t)`. Nothing else is assumed (no Böttcher map).
* `near_per`: if the ray of a periodic angle lands at a repelling point `p` for the parameter
  `c₀`, then for `c ∈ S` near `c₀` and small potentials the ray is near `p`. Proof: at the last
  time at which the ray leaves a
  small disk at `p`, its image under the expanding map `f_c^k` is outside the disk; but the image
  is a later point of the ray;
* `near_pre`: the same for preperiodic angles;
* **`stab`** ([Sch00, Lemma 2.2]): the ray with its landing point depends continuously on the
  parameter. It is not needed that the orbit of the landing point misses `0`.
-/

@[expose] public section

open Set Filter Topology Metric Complex Function

namespace MLC.Btt
open MLC.FinOrb

/-- continuity on the parameters in `S`, and the functional equation -/
structure RayFam (S : Set ℂ) (R : ℂ → ℝ → ℝ → ℂ) : Prop where
  step : ∀ c ∈ S, ∀ θ t, 0 < t → f c (R c θ t) = R c (2 * θ) (2 * t)
  cont : ContinuousOn (fun x : ℂ × ℝ × ℝ => R x.1 x.2.1 x.2.2) (S ×ˢ univ ×ˢ Ioi 0)
  per : ∀ c ∈ S, ∀ θ t, 0 < t → R c (θ + 1) t = R c θ t

variable {S : Set ℂ} {R : ℂ → ℝ → ℝ → ℂ} {c c₀ p w : ℂ} {θ ε : ℝ} {k l : ℕ}

lemma RayFam.iter (H : RayFam S R) (hc : c ∈ S) (θ : ℝ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (f c)^[n] (R c θ t) = R c (2 ^ n * θ) (2 ^ n * t) := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', ih, H.step c hc _ _ (by positivity)]; congr 1 <;> ring

lemma RayFam.add_int (H : RayFam S R) (hc : c ∈ S) (θ : ℝ) {t : ℝ} (ht : 0 < t) (n : ℤ) :
    R c (θ + n) t = R c θ t := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show θ + ((n + 1 : ℤ) : ℝ) = (θ + ((n : ℤ) : ℝ)) + 1 by push_cast; ring,
      H.per c hc _ _ ht, ih]
  | pred n ih =>
    rw [← ih,
      show θ + ((-(n : ℤ) : ℤ) : ℝ) = (θ + ((-(n : ℤ) - 1 : ℤ) : ℝ)) + 1 by push_cast; ring,
      H.per c hc _ _ ht]

lemma RayFam.cont_ray (H : RayFam S R) (hc : c ∈ S) (θ : ℝ) : ContinuousOn (R c θ) (Ioi 0) :=
  H.cont.comp (f := fun t : ℝ => (c, θ, t)) (by fun_prop) fun _ ht => ⟨hc, mem_univ _, ht⟩

lemma RayFam.cont_at (H : RayFam S R) (hc : c₀ ∈ S) (θ : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun x : ℂ × ℝ => R x.1 θ x.2) (𝓝[S ×ˢ Ioi 0] (c₀, t)) (𝓝 (R c₀ θ t)) :=
  ((H.cont.comp (f := fun x : ℂ × ℝ => (x.1, θ, x.2)) (s := S ×ˢ Ioi (0 : ℝ)) (by fun_prop)
      fun _ h => ⟨h.1, mem_univ _, h.2⟩)
    (c₀, t) ⟨hc, ht⟩)

/-- the rays of near parameters are near on compact sets of potentials -/
lemma RayFam.unif (H : RayFam S R) (hc : c₀ ∈ S) (θ : ℝ) {a b : ℝ} (ha : 0 < a) {U : Set ℂ}
    (hU : IsOpen U) (h : ∀ t ∈ Icc a b, R c₀ θ t ∈ U) :
    ∀ᶠ c in 𝓝[S] c₀, ∀ t ∈ Icc a b, R c θ t ∈ U :=
  by
  have h1 : ∀ᶠ c in 𝓝 c₀, ∀ t ∈ Icc a b, c ∈ S → R c θ t ∈ U :=
    by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have h2 := (H.cont_at hc θ (ha.trans_le ht.1)).eventually (hU.mem_nhds (h t ht))
    rw [eventually_nhdsWithin_iff] at h2
    have h3 : ∀ᶠ x : ℂ × ℝ in 𝓝 (c₀, t), 0 < x.2 :=
      (continuous_snd.tendsto (c₀, t)).eventually (lt_mem_nhds (ha.trans_le ht.1))
    filter_upwards [h2, h3] with x h4 h5 h6 using h4 ⟨h6, h5⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h1] with c h2 h3 t ht using h2 t ht h3

/-- `f_c^k` is expanding near a repelling point, for near parameters -/
lemma expand (hrep : 1 < ‖deriv (f c₀)^[k] p‖) :
    ∃ μ > 1,
      ∃ ρ₀ > 0,
        ∀ᶠ c in 𝓝 c₀, ∀ z : ℂ, ‖z - p‖ < ρ₀ → μ * ‖z - p‖ ≤ ‖(f c)^[k] z - (f c)^[k] p‖ :=
  by
  set l := deriv (f c₀)^[k] p
  have hG : ContDiff ℂ ⊤ fun u : ℂ × ℂ => (f u.1)^[k] u.2 := contDiff_iter k
  set ε := (‖l‖ - 1) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
      -- the derivative in `z` is continuous in both variables
  have hd :
    ∀ c z : ℂ,
      HasDerivAt (f c)^[k] (fderiv ℂ (fun u : ℂ × ℂ => (f u.1)^[k] u.2) (c, z) (0, 1)) z :=
    fun c z =>
    by
    have h1 :=
      ((hG.differentiable (by simp)) (c, z)).hasFDerivAt.comp z
        (hasFDerivAt_prodMk_right c z)
    have h2 := h1.hasDerivAt
    exact h2.congr_deriv (by simp)
  have hc :
    Continuous fun u : ℂ × ℂ => fderiv ℂ (fun u : ℂ × ℂ => (f u.1)^[k] u.2) u (0, 1) :=
    (hG.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 :
    ∀ᶠ u : ℂ × ℂ in 𝓝 (c₀, p),
      ‖fderiv ℂ (fun u : ℂ × ℂ => (f u.1)^[k] u.2) u (0, 1) - l‖ < ε :=
    by
    have h2 :=
      ((hc.sub continuous_const).norm (f := fun u : ℂ × ℂ =>
            fderiv ℂ (fun u : ℂ × ℂ => (f u.1)^[k] u.2) u (0, 1) - l)).tendsto
        (c₀, p)
    rw [show fderiv ℂ (fun u : ℂ × ℂ => (f u.1)^[k] u.2) (c₀, p) (0, 1) = l from
        (hd c₀ p).deriv.symm,
      sub_self, norm_zero] at h2
    exact h2.eventually (gt_mem_nhds hε0)
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1 h1
  obtain ⟨ρ₀, hρ₀, hW⟩ := Metric.mem_nhds_iff.1 hW
  refine ⟨1 + ε, by linarith, ρ₀, hρ₀, ?_⟩
  filter_upwards [hV] with c hc z hz
  have h3 :=
    (convex_ball p ρ₀).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun z =>
      (f c)^[k] z - l * z) (f' := fun z =>
      fderiv ℂ (fun u : ℂ × ℂ => (f u.1)^[k] u.2) (c, z) (0, 1) - l) (C := ε)
      (fun x _ =>
        ((hd c x).sub
            ((hasDerivAt_id x).const_mul l |>.congr_deriv (mul_one l))).hasDerivWithinAt)
      (fun x hx => (hVW (mk_mem_prod hc (hW hx)) : ‖_ - l‖ < ε).le) (mem_ball_self hρ₀)
      (mem_ball_iff_norm.2 hz)
  have h4 :
    l * (z - p) =
      ((f c)^[k] z - (f c)^[k] p) - (((f c)^[k] z - l * z) - ((f c)^[k] p - l * p)) :=
    by ring
  have h5 : ‖l‖ * ‖z - p‖ ≤ ‖(f c)^[k] z - (f c)^[k] p‖ + ε * ‖z - p‖ := by
    rw [← norm_mul, h4]; exact (norm_sub_le _ _).trans (by gcongr)
  have h6 : ‖l‖ = 1 + 2 * ε := by rw [hε]; ring
  rw [h6] at h5; linarith

/-- **Rays of periodic angles stay near a repelling landing point.** -/
theorem near_per (H : RayFam S R) (hc₀ : c₀ ∈ S) (hk : 0 < k) (hθ : ∃ n : ℤ, 2 ^ k * θ = θ + n)
    (hl : Tendsto (R c₀ θ) (𝓝[>] 0) (𝓝 p)) (hp : (f c₀)^[k] p = p) (hrep : 1 < ‖deriv (f c₀)^[k]
    p‖) (hε : 0 < ε) :
    ∃ T > 0, ∀ᶠ c in 𝓝[S] c₀, ∀ t ∈ Ioc 0 T, ‖R c θ t - p‖ < ε := by
  obtain ⟨n, hn⟩ := hθ
  obtain ⟨μ, hμ, ρ₀, hρ₀, hex⟩ := expand hrep
  set ρ := min (ρ₀ / 2) ε
  have hρ : 0 < ρ := lt_min (by linarith) hε
  have h2k : (1 : ℝ) < 2 ^ k := one_lt_pow₀ one_lt_two hk.ne'
  -- the ray of `c₀`
  obtain ⟨T, hT, h1⟩ : ∃ T > 0, ∀ t ∈ Ioc 0 T, R c₀ θ t ∈ ball p ρ := by
    have h2 := hl.eventually (ball_mem_nhds p hρ)
    obtain ⟨T, hT, h3⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h2
    exact ⟨T, hT, fun t ht => h3 ht⟩
  have hT : 0 < T := hT
  have h2 := H.unif hc₀ θ (a := T / 2 ^ k) (b := T) (by positivity) isOpen_ball fun t ht => h1 t
      ⟨(by positivity : 0 < T / 2 ^ k).trans_le ht.1, ht.2⟩
  have h3 : ∀ᶠ c in 𝓝 c₀, ‖(f c)^[k] p - p‖ < (μ - 1) * ρ := by
    have h4 : Continuous fun c : ℂ => ‖(f c)^[k] p - p‖ := (((contDiff_iter k).continuous.comp (f
        := fun c : ℂ => (c, p)) (by fun_prop)).sub continuous_const).norm
    have h5 := h4.tendsto c₀
    rw [hp, sub_self, norm_zero] at h5
    exact h5.eventually (gt_mem_nhds (mul_pos (by linarith) hρ))
  refine ⟨T, hT, ?_⟩
  filter_upwards [h2, nhdsWithin_le_nhds h3, nhdsWithin_le_nhds hex, self_mem_nhdsWithin]
      with c a1 a2 a3 hcS
  have hcr := H.cont_ray hcS θ
  suffices h : ∀ t ∈ Ioc 0 T, ‖R c θ t - p‖ < ρ from fun t ht => (h t ht).trans_le (min_le_right _
      _)
  by_contra! hcon
  obtain ⟨t₀, ht₀, hbad⟩ := hcon
  -- the last bad time
  set B := {t ∈ Icc t₀ T | ρ ≤ ‖R c θ t - p‖}
  have hcI : ContinuousOn (fun t => ‖R c θ t - p‖) (Icc t₀ T) := ((hcr.mono fun t (ht : t ∈ Icc t₀
      T) => ht₀.1.trans_le ht.1).sub continuousOn_const).norm
  have hBc : IsCompact B := by
    have : IsClosed B := hcI.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    exact isCompact_Icc.of_isClosed_subset this fun t ht => ht.1
  obtain ⟨s, hs, hmax⟩ := hBc.exists_isGreatest ⟨t₀, left_mem_Icc.2 ht₀.2, hbad⟩
  have hs0 : 0 < s := ht₀.1.trans_le hs.1.1
  have hsT : s < T / 2 ^ k := by
    by_contra! h
    have := a1 s ⟨h, hs.1.2⟩
    rw [mem_ball_iff_norm] at this; exact absurd hs.2 (not_le.2 this)
  have hsT' : s < T := hsT.trans (div_lt_self hT h2k)
  have hgood : ∀ t ∈ Ioc s T, ‖R c θ t - p‖ < ρ := fun t ht => by
    by_contra! h
    exact absurd (hmax ⟨⟨hs.1.1.trans ht.1.le, ht.2⟩, h⟩) (not_le.2 ht.1)
  -- so the ray is on the circle at the time `s`
  have heq : ‖R c θ s - p‖ ≤ ρ := by
    have h4 : Tendsto (fun t => ‖R c θ t - p‖) (𝓝[>] s) (𝓝 ‖R c θ s - p‖) :=
      ((hcr.continuousAt (Ioi_mem_nhds hs0)).tendsto.sub_const p).norm.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto h4 ?_
    filter_upwards [Ioc_mem_nhdsGT hsT'] with t ht using (hgood t ht).le
  have h5 := a3 (R c θ s) (heq.trans_lt ((min_le_left _ _).trans_lt (by linarith)))
  have h6 : (f c)^[k] (R c θ s) = R c θ (2 ^ k * s) := by rw [H.iter hcS θ hs0, hn,
      H.add_int hcS θ (by positivity)]
  have h7 := hgood (2 ^ k * s) ⟨by nlinarith, by rw [lt_div_iff₀ (by positivity)] at hsT; linarith⟩
  rw [h6] at h5
  have h8 : ‖R c θ (2 ^ k * s) - (f c)^[k] p‖ ≤ ‖R c θ (2 ^ k * s) - p‖ + ‖(f c)^[k] p - p‖ := by
    rw [norm_sub_rev ((f c)^[k] p) p]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h9 : μ * ρ ≤ μ * ‖R c θ s - p‖ := mul_le_mul_of_nonneg_left hs.2 (by linarith)
  linarith

/-- an iterate is nowhere locally constant -/
lemma iter_isolated (c : ℂ) (l : ℕ) (w : ℂ) : ∀ᶠ z in 𝓝[≠] w, (f c)^[l] z ≠ (f c)^[l] w := by
  have hd : Differentiable ℂ (f c)^[l] := (differentiable_f c).iterate l
  refine ((hd.analyticAt w).eventually_eq_or_eventually_ne analyticAt_const).resolve_left fun h =>
      ?_
  have h1 : (f c)^[l] = fun _ => (f c)^[l] w := AnalyticOnNhd.eq_of_eventuallyEq (fun z _ =>
      hd.analyticAt z) (fun z _ => analyticAt_const) h
  -- the potential is not constant
  have h2 : ∀ z, Gr c z = Gr c w := fun z => by
    have h3 := Gr_iter c z l
    rw [congrFun h1 z, Gr_iter] at h3
    exact (mul_left_cancel₀ (by positivity) h3).symm
  obtain ⟨u, hu⟩ : ∃ u, f c u = u := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (1 - 4 * c) two_pos
    exact ⟨(1 + s) / 2, by simp only [f]; linear_combination hs / 4⟩
  have h3 : Gr c w = 0 := by
    have h4 := Gr_f c u; rw [hu] at h4
    rw [← h2 u]; linarith
  obtain ⟨z, hz⟩ : ∃ z : ℂ, Real.log (1 + ‖c‖) < Lp z ∧ True := by
    refine ⟨((Real.exp (Real.log (1 + ‖c‖) + 1) : ℝ) : ℂ), ?_, trivial⟩
    have h5 : Real.log (Real.exp (Real.log (1 + ‖c‖) + 1)) ≤ Lp ((Real.exp (Real.log (1 + ‖c‖)
        + 1) : ℝ) : ℂ) :=
      Real.log_le_log (Real.exp_pos _) (by rw [norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]; exact le_max_right _ _)
    rw [Real.log_exp] at h5; linarith
  have h6 := dist_le_of_le_geometric_two_of_tendsto₀ (Gr_dist c z) (Gr_tendsto c z)
  simp only [iterate_zero, id, pow_zero, div_one, Real.dist_eq] at h6
  rw [h2 z, h3, sub_zero, abs_of_nonneg (Lp_nonneg z)] at h6
  linarith [hz.1]

/-- **Rays of preperiodic angles stay near the landing point**, if it is mapped to a repelling
point. -/
theorem near_pre (H : RayFam S R) (hc₀ : c₀ ∈ S) (hk : 0 < k) (hθ : ∃ n : ℤ, 2 ^ (l + k) * θ =
    2 ^ l * θ + n) (hl : Tendsto (R c₀ θ) (𝓝[>] 0) (𝓝 w)) (hw : (f c₀)^[l + k] w = (f c₀)^[l] w)
    (hrep : 1 < ‖deriv (f c₀)^[k] ((f c₀)^[l] w)‖) (hε : 0 < ε) : ∃ T > 0, ∀ᶠ c in 𝓝[S] c₀,
        ∀ t ∈ Ioc 0 T, ‖R c θ t - w‖ < ε := by
  set p := (f c₀)^[l] w
  have h2l : (0 : ℝ) < 2 ^ l := by positivity
  have hmul : Tendsto (fun t : ℝ => t / 2 ^ l) (𝓝[>] 0) (𝓝[>] 0) := by
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t / 2 ^ l := by
      filter_upwards [self_mem_nhdsWithin] with t ht using div_pos ht h2l
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hpos⟩
    have h1 : Continuous fun t : ℝ => t / 2 ^ l := by fun_prop
    have h2 := h1.tendsto 0; rw [zero_div] at h2; exact h2.mono_left nhdsWithin_le_nhds
  -- the ray of the angle `2^l θ`
  have hlp : Tendsto (R c₀ (2 ^ l * θ)) (𝓝[>] 0) (𝓝 p) := by
    have h1 := (((differentiable_f c₀).iterate l).continuous.tendsto w).comp (hl.comp hmul)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [comp_apply]; rw [H.iter hc₀ θ (div_pos ht h2l), mul_div_cancel₀ _ h2l.ne']
  -- a circle around `w` without other preimages
  obtain ⟨ρ, ⟨h1, hρε⟩, hρ⟩ : ∃ ρ : ℝ, ((∀ z ∈ closedBall w ρ, z ≠ w → (f c₀)^[l] z ≠ p) ∧ ρ < ε)
      ∧ 0 < ρ := by
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1
        (iter_isolated c₀ l w))
    refine ⟨min (δ / 2) (ε / 2), ⟨fun z hz hzw => h2 z ?_ hzw, (min_le_right _ _).trans_lt (by
        linarith)⟩, lt_min (by linarith) (by linarith)⟩
    exact closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith)) hz
  have hcd : Continuous fun x : ℂ × ℂ => ‖(f x.1)^[l] x.2 - p‖ := ((contDiff_iter
      l).continuous.sub continuous_const).norm
  obtain ⟨δ, hδ, h2⟩ : ∃ δ > 0, ∀ z ∈ sphere w ρ, 2 * δ ≤ ‖(f c₀)^[l] z - p‖ := by
    obtain ⟨z, hz, hmin⟩ := (isCompact_sphere w ρ).exists_isMinOn (NormedSpace.sphere_nonempty.2
        hρ.le) (hcd.comp (f := fun z : ℂ => (c₀, z)) (by fun_prop)).continuousOn
    have hzw : z ≠ w := fun h => by rw [h, mem_sphere, dist_self] at hz; linarith
    refine ⟨‖(f c₀)^[l] z - p‖ / 2, half_pos (norm_pos_iff.2 (sub_ne_zero.2 (h1 z
        (sphere_subset_closedBall hz) hzw))), fun u hu => ?_⟩
    rw [mul_div_cancel₀ _ two_ne_zero]; exact hmin hu
  have h3 : ∀ᶠ c in 𝓝 c₀, ∀ z ∈ sphere w ρ, δ < ‖(f c)^[l] z - p‖ := by
    refine (isCompact_sphere w ρ).eventually_forall_of_forall_eventually fun z hz => ?_
    exact (hcd.tendsto (c₀, z)).eventually (lt_mem_nhds (show δ < ‖(f c₀)^[l]
        z - p‖ by linarith [h2 z hz]))
  obtain ⟨n, hn⟩ := hθ
  obtain ⟨T', hT', h4⟩ := near_per H hc₀ hk ⟨n, by rw [← hn, pow_add]; ring⟩
      hlp (by rw [← iterate_add_apply, Nat.add_comm]; exact hw) hrep hδ
  obtain ⟨T₁, hT₁, h5⟩ : ∃ T > 0, ∀ t ∈ Ioc 0 T, R c₀ θ t ∈ ball w ρ := by
    obtain ⟨T, hT, h3⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hl.eventually (ball_mem_nhds w hρ))
    exact ⟨T, hT, fun t ht => h3 ht⟩
  set T := min T₁ (T' / 2 ^ l)
  have hT : 0 < T := lt_min hT₁ (div_pos hT' h2l)
  have h6 := H.unif hc₀ θ (a := T) (b := T) hT isOpen_ball fun t ht => h5 t ⟨hT.trans_le ht.1,
      ht.2.trans (min_le_left _ _)⟩
  refine ⟨T, hT, ?_⟩
  filter_upwards [h4, h6, nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with c a1 a2 a3 hcS t ht
  refine lt_of_lt_of_le ?_ hρε.le
  by_contra! hcon
  -- the ray meets the circle
  have hcI : ContinuousOn (fun t => ‖R c θ t - w‖) (Icc t T) := (((H.cont_ray hcS θ).mono fun s
      (hs : s ∈ Icc t T) => ht.1.trans_le hs.1).sub continuousOn_const).norm
  obtain ⟨s, hs, h7⟩ := intermediate_value_Icc' ht.2 hcI ⟨(mem_ball_iff_norm.1 (a2 T ⟨le_rfl,
      le_rfl⟩)).le, hcon⟩
  have hs0 : 0 < s := ht.1.trans_le hs.1
  have h8 := a3 (R c θ s) (mem_sphere_iff_norm.2 h7)
  have h9 : 2 ^ l * s ≤ T' := by
    have := hs.2.trans (min_le_right _ _); rw [le_div_iff₀ h2l] at this; linarith
  rw [H.iter hcS θ hs0] at h8
  exact absurd (a1 (2 ^ l * s) ⟨by positivity, h9⟩) (not_lt.2 h8.le)

/-- **Stability of the landing** at preperiodic points that are mapped to repelling points
([Sch00, Lemma 2.2]). `hland`: for the parameters in `S` the ray of angle `θ` lands. -/
theorem stab (H : RayFam S R) (hc₀ : c₀ ∈ S) (hk : 0 < k) (hθ : ∃ n : ℤ, 2 ^ (l + k) * θ =
    2 ^ l * θ + n) (hland : ∀ c ∈ S, ∃ w, Tendsto (R c θ) (𝓝[>] 0) (𝓝 w)) (hl : Tendsto (R c₀ θ)
    (𝓝[>] 0) (𝓝 w))
    (hw : (f c₀)^[l + k] w = (f c₀)^[l] w) (hrep : 1 < ‖deriv (f c₀)^[k] ((f c₀)^[l] w)‖) :
    ∃ B ∈ 𝓝 c₀, ∃ v : ℂ → ℂ, v c₀ = w ∧ (∀ c ∈ B ∩ S, Tendsto (R c θ) (𝓝[>] 0) (𝓝 (v c)))
        ∧ ContinuousOn (fun x : ℂ × ℝ => if x.2 = 0 then v x.1 else R x.1 θ x.2) ((B ∩ S)
        ×ˢ Ici 0) := by
  classical
  choose! v hv using hland
  have v0 : v c₀ = w := tendsto_nhds_unique (hv c₀ hc₀) hl
  -- the landing point is near `w`
  have hlim : ∀ ε > 0, ∀ᶠ c in 𝓝[S] c₀, ‖v c - w‖ ≤ ε := fun ε hε => by
    obtain ⟨T, hT, h1⟩ := near_pre H hc₀ hk hθ hl hw hrep hε
    filter_upwards [h1, self_mem_nhdsWithin] with c h2 hcS
    refine le_of_tendsto ((hv c hcS).sub_const w).norm ?_
    filter_upwards [Ioc_mem_nhdsGT hT] with t ht using (h2 t ht).le
  have hvc : Tendsto (fun c => (c, v c)) (𝓝[S] c₀) (𝓝 (c₀, w)) := by
    refine (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds
        (tendsto_iff_norm_sub_tendsto_zero.2 (Metric.tendsto_nhds.2 fun ε hε => ?_))
    filter_upwards [hlim (ε / 2) (by linarith)] with c hc
    rw [dist_zero_right, norm_norm]; linarith
  -- it stays repelling
  have hrep' : ∀ᶠ c in 𝓝[S] c₀, 1 < ‖deriv (f c)^[k] ((f c)^[l] (v c))‖ := by
    have h1 : Continuous fun u : ℂ × ℂ => deriv (f u.1)^[k] ((f u.1)^[l] u.2) := by
      have h2 : (fun u : ℂ × ℂ => deriv (f u.1)^[k] ((f u.1)^[l] u.2)) = fun u : ℂ × ℂ => ∏ j ∈
          Finset.range k, 2 * (f u.1)^[j] ((f u.1)^[l] u.2) := funext fun u => (FinOrb.iter_deriv
          u.1 _ k).deriv
      rw [h2]
      refine continuous_finsetProd _ fun j _ => continuous_const.mul ?_
      exact (contDiff_iter j).continuous.comp (f := fun u : ℂ × ℂ => (u.1, (f u.1)^[l] u.2))
          (continuous_fst.prodMk (contDiff_iter l).continuous)
    exact (h1.norm.tendsto (c₀, w)).comp hvc |>.eventually (lt_mem_nhds hrep)
  obtain ⟨B, hB, hBS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hrep'
  refine ⟨B, hB, v, v0, fun c hc => hv c hc.2, ?_⟩
  rintro ⟨c, t⟩ ⟨hc, ht⟩
  have ht : 0 ≤ t := ht
  have hsub : (B ∩ S) ×ˢ Ici (0 : ℝ) ⊆ S ×ˢ Ici 0 := prod_mono inter_subset_right subset_rfl
  rcases ht.eq_or_lt with rfl | ht
  · -- at the landing point
    have hc' : (f c)^[l + k] (v c) = (f c)^[l] (v c) := by
      obtain ⟨n, hn⟩ := hθ
      have key : ∀ m : ℕ, Tendsto (fun t => R c (2 ^ m * θ) (2 ^ m * t)) (𝓝[>] 0) (𝓝 ((f c)^[m]
          (v c))) := fun m => by
        refine ((((differentiable_f c).iterate m).continuous.tendsto _).comp (hv c hc.2)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht using H.iter hc.2 θ ht m
      have hm : Tendsto (fun t : ℝ => 2 ^ k * t) (𝓝[>] 0) (𝓝[>] 0) := by
        have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < 2 ^ k * t := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact mul_pos (by positivity) ht
        refine tendsto_nhdsWithin_iff.2 ⟨?_, hpos⟩
        have h1 : Continuous fun t : ℝ => 2 ^ k * t := by fun_prop
        have h2 := h1.tendsto 0; rw [mul_zero] at h2; exact h2.mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique (key (l + k)) (((key l).comp hm).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : 0 < t := ht
      simp only [comp_apply]; rw [hn, H.add_int hc.2 _ (by positivity)]; congr 1; ring
    change Tendsto _ _ _
    simp only [ite_true]
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨T, hT, h1⟩ := near_pre H hc.2 hk hθ (hv c hc.2) hc' (hBS hc) (half_pos hε)
    rw [eventually_nhdsWithin_iff] at h1 ⊢
    have h2 : ∀ᶠ x : ℂ × ℝ in 𝓝 (c, 0), x.2 < T := (continuous_snd.tendsto (c, (0 :
        ℝ))).eventually (gt_mem_nhds hT)
    filter_upwards [(continuous_fst.tendsto (c, (0 : ℝ))).eventually h1, h2] with x h3 h4 h5
    have h6 := h3 h5.1.2
    rw [dist_eq_norm]
    split_ifs with h7
    · refine lt_of_le_of_lt (le_of_tendsto ((hv x.1 h5.1.2).sub_const (v c)).norm ?_)
        (half_lt_self hε)
      filter_upwards [Ioc_mem_nhdsGT hT] with t ht using (h6 t ht).le
    · exact (h6 x.2 ⟨lt_of_le_of_ne h5.2 (Ne.symm h7), h4.le⟩).trans (half_lt_self hε)
  · have h1 := H.cont_at hc.2 θ ht
    change Tendsto _ _ (𝓝 (if t = 0 then v c else R c θ t))
    rw [ite_eq_right ht.ne']
    have h2 : ∀ᶠ x : ℂ × ℝ in 𝓝[(B ∩ S) ×ˢ Ici 0] (c, t), 0 < x.2 := nhdsWithin_le_nhds
        ((continuous_snd.tendsto (c, t)).eventually (lt_mem_nhds ht))
    have h3 : Tendsto (fun x : ℂ × ℝ => R x.1 θ x.2) (𝓝[(B ∩ S) ×ˢ Ici 0] (c, t)) (𝓝 (R c θ t)) :=
        by
      refine h1.mono_left (nhdsWithin_le_iff.2 ?_)
      filter_upwards [h2, self_mem_nhdsWithin] with x h4 h5 using ⟨h5.1.2, h4⟩
    refine h3.congr' ?_
    filter_upwards [h2] with x hx
    rw [ite_eq_right hx.ne']

end MLC.Btt
