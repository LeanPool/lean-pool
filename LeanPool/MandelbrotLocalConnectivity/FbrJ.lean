/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WakeDC

/-! # A parameter ray that lands at a postcritically finite parameter

notes-review/Fibers-proof.md, Section 6, Lemma M: if the ray `a` of `y ∈ M` lands at the critical
value `y`, and the orbit of `y` ends in a repelling cycle without meeting `0`, then the parameter
ray `a` lands at `y`.
* `dyr_an`: a point of a dynamic ray depends holomorphically on the parameter;
* `param_land`: Hurwitz's theorem for `x ↦ dyr Y x a u - x`, `u → 0`. -/

public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Fbr
open MLC.FinOrb MLC.CoverFacts MLC.RecordWire MLC.DynR MLC.WakeD
open MLC.Pseudo (Lands withEnd)
open MLC.Crossing (rayG ExtMap)
open MLC.Fib (PLands)

variable {Y : ℂ → ℂ → ℂ} {Φ : ℂ → ℂ} {x₀ y : ℂ} {a θ u : ℝ} {l n : ℕ}

theorem dyr_an (hY : Boe Y) (hD : ∀ᶠ x in 𝓝 x₀, Def Y x θ 0) (hu : 0 < u)
    (hc : ContinuousAt (fun x => dyr Y x θ u) x₀) :
    AnalyticAt ℂ (fun x => dyr Y x θ u) x₀ :=
  by
  obtain ⟨k, hk⟩ := exists_pow hu (Gr x₀ 0)
  obtain ⟨d, hd0, hd⟩ :=
    iter_deriv_ne (c := x₀) (z := dyr Y x₀ θ u) (k := k) fun i _ =>
      (hD.self_of_nhds.ray le_rfl).ne u hu i
  let F : ℂ × ℂ → ℂ := fun p => (f p.1)^[k] p.2
  have hF : AnalyticAt ℂ F (x₀, dyr Y x₀ θ u) := iter_an k _
  let R : ℂ → ℂ := fun x => DynR.top Y x (2 ^ k * θ) (2 ^ k * u)
  have hR : AnalyticAt ℂ R x₀ :=
    by
    obtain ⟨h1, h2⟩ :=
      one_lt_exp (c := x₀) (ζ := ((2 ^ k * u : ℝ) : ℂ) + 2 * π * I * ((2 ^ k * θ : ℝ) : ℂ))
        (by rwa [arg_re])
    exact
      AnalyticAt.comp (g := fun p : ℂ × ℂ => Y p.1 p.2) (f := fun x : ℂ =>
        (exp (((2 ^ k * u : ℝ) : ℂ) + 2 * π * I * ((2 ^ k * θ : ℝ) : ℂ)), x))
        (hY.an _ _ h1 h2) (analyticAt_const.prod analyticAt_id)
  have hev : ∀ᶠ x in 𝓝 x₀, F (x, dyr Y x θ u) = R x :=
    by
    filter_upwards [hD, Btt.Gr0_cont.continuousAt.eventually (gt_mem_nhds hk)] with x h1 h2
    change (f x)^[k] (dyr Y x θ u) = _
    rw [dyr_iter h1 le_rfl hu, dyr_top hY h2]
  obtain ⟨h, h1, h2⟩ := imp hF hd hd0
  have e0 : F (x₀, dyr Y x₀ θ u) = R x₀ := hev.self_of_nhds
  rw [e0] at h1 h2
  have hH : AnalyticAt ℂ (fun x => h (x, R x)) x₀ :=
    AnalyticAt.comp (g := h) (f := fun x => (x, R x)) h2.self_of_nhds.1
      (analyticAt_id.prod hR)
  have hpt : ContinuousAt (fun x => (x, R x)) x₀ := continuousAt_id.prodMk hR.continuousAt
  obtain ⟨m, hm0, hm⟩ := exists_between (norm_pos_iff.2 hd0)
  obtain ⟨ρ, hρ, h3⟩ := lower hF hd hm
  refine hH.congr ?_
  filter_upwards [hev, hpt.eventually h2, ball_mem_nhds x₀ hρ,
    hc.eventually (ball_mem_nhds _ hρ),
    hH.continuousAt.eventually (p := fun z => z ∈ ball (dyr Y x₀ θ u) ρ)
      (by
        change ball (dyr Y x₀ θ u) ρ ∈ 𝓝 (h (x₀, R x₀))
        rw [h1]
        exact ball_mem_nhds _ hρ)] with
    x h4 h5 h6 h7 h8
  have h9 := h3 x h6 _ h8 _ h7
  rw [h4, h5.2, sub_self, norm_zero] at h9
  have h10 : ‖h (x, R x) - dyr Y x θ u‖ ≤ 0 := by by_contra! h; nlinarith
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h10)

/-- the critical value of `f_x` is not preperiodic for all `x` -/
lemma not_all (hΦ : ExtMap Φ) (hn : 0 < n) (y : ℂ) :
    ¬∀ᶠ x in 𝓝 y, (f x)^[l + n] x = (f x)^[l] x := fun h =>
  by
  have an : ∀ k : ℕ, AnalyticOnNhd ℂ (fun x : ℂ => (f x)^[k] x) univ := fun k x _ =>
    AnalyticAt.comp (g := fun p : ℂ × ℂ => (f p.1)^[k] p.2) (f := fun x : ℂ => (x, x))
      (iter_an k _) (analyticAt_id.prod analyticAt_id)
  have h1 :=
    (an (l + n)).eqOn_of_preconnected_of_eventuallyEq (an l) isPreconnected_univ
      (mem_univ y) h
  let x : ℂ := rayG Φ 0 1
  have h2 := h1 (mem_univ x)
  have h3 := congrArg (Gr x) h2
  simp only at h3
  rw [Gr_iter, Gr_iter, pow_add] at h3
  have h4 : 0 < Gr x x :=
    by
    have h5 : Gr x x = 2 * Gr x 0 := by rw [← Gr_f]; simp [f]
    have h6 : Gr x 0 = 1 / 2 := param_gr hΦ 0 one_pos
    rw [h5, h6]; norm_num
  have h5 : (1 : ℝ) < 2 ^ n := one_lt_pow₀ one_lt_two hn.ne'
  have h6 : (0 : ℝ) < 2 ^ l := by positivity
  nlinarith [mul_pos h6 h4, mul_pos (mul_pos h6 h4) (sub_pos.2 h5)]

/-- **Lemma M.** -/
theorem param_land (hY : Boe Y) (hΦ : ExtMap Φ) (dh : ∀ z : ℂ, 1 < ‖z‖ → Y z (Φ z) = Φ z)
    (hn : 0 < n) (hθ : ∃ m : ℤ, 2 ^ (l + n) * a = 2 ^ l * a + m) (h : Def Y y a 0)
    (hw : Lands (dyr Y) y a y) (hrep : 1 < ‖deriv (f y)^[n] ((f y)^[l] y)‖)
    (horb : ∀ i < l, (f y)^[i] y ≠ 0) : PLands Φ a y :=
  by
  obtain ⟨v, va, v0, hev, -⟩ := stab hY hn hθ h hw hrep horb
  obtain ⟨B, hB, v', -, hB1, hB2⟩ := stab_cont hY hn hθ h hw hrep horb
  obtain ⟨r, hr, h1⟩ :=
    Metric.eventually_nhds_iff_ball.1
      ((va.eventually_analyticAt.and hev).and (eventually_eventually_nhds.2 hB))
  have hBn : ∀ t ∈ ball y r, B ∈ 𝓝 t := fun t ht => (h1 t ht).2
  have evv : ∀ t ∈ ball y r, v' t = v t := fun t ht =>
    tendsto_nhds_unique (hB1 t (mem_of_mem_nhds (hBn t ht))).2 (h1 t ht).1.2.2.1
  have cont : ∀ u : ℝ, 0 < u → ∀ t ∈ ball y r, ContinuousAt (fun x => dyr Y x a u) t :=
    fun u hu t ht =>
    by
    have h2 : ContinuousAt (fun x : ℂ × ℝ => withEnd (v' x.1) (dyr Y x.1 a) x.2) (t, u) :=
      hB2.continuousAt (prod_mem_nhds (hBn t ht) (Ici_mem_nhds hu))
    have h3 :=
      ContinuousAt.comp (g := fun x : ℂ × ℝ => withEnd (v' x.1) (dyr Y x.1 a) x.2) (f :=
        fun x : ℂ => (x, u)) h2 (by fun_prop)
    exact h3.congr (Eventually.of_forall fun x => Pseudo.withEnd_ne _ _ hu.ne')
  have han : ∀ u : ℝ, 0 < u → ∀ t ∈ ball y r, AnalyticAt ℂ (fun x => dyr Y x a u) t :=
    fun u hu t ht =>
    dyr_an hY (by filter_upwards [hBn t ht] with x hx using (hB1 x hx).1) hu
      (cont u hu t ht)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have H :=
    HC.hurwitz (l := 𝓝[>] (0 : ℝ)) (F := fun u x => dyr Y x a u - x) (g := fun x => v x - x)
      (t₀ := y) hr ?_ (fun t ht => ?_)
      (fun t ht =>
        ((h1 t ht).1.1.differentiableAt.sub differentiableAt_id).differentiableWithinAt)
      (by show v y - y = 0; rw [v0, sub_self]) (fun h2 => not_all (l := l) hΦ hn y ?_)
      (lt_min hε hr)
  · filter_upwards [H, self_mem_nhdsWithin] with u ⟨x, hx, e⟩ hu
    have hu : 0 < u := hu
    have hxr : x ∈ ball y r := ball_subset_ball (min_le_right _ _) hx
    have e : dyr Y x a u = x := sub_eq_zero.1 e
    have D := (h1 x hxr).1.2.1
    have g1 : Gr x x = u := by have := dyr_gr hY D le_rfl hu; rwa [e] at this
    have g2 : Gr x x = 2 * Gr x 0 := by rw [← Gr_f]; simp [f]
    have g3 : DynR.top Y x a u = x := by rw [← dyr_top hY (by linarith), e]
    obtain ⟨τ, g, hg, ex⟩ :=
      exists_param hΦ (c := x) fun h => by rw [Gr_eq_zero h] at g2; linarith
    have g4 : DynR.top Y x τ g = x := by have := param_top (Y := Y) dh τ hg; rwa [← ex] at this
    have g5 : Gr x 0 = g / 2 := by rw [ex]; exact param_gr hΦ τ hg
    obtain ⟨g6, m, hm⟩ := top_inj hY (by linarith) (by linarith) (g3.trans g4.symm)
    have g7 : rayG Φ a u = x := by
      rw [ex, hm, g6]
      exact (((param_ex hΦ).inj _ _ _ _ hg hg).2 ⟨rfl, m, rfl⟩)
    rw [g7]; exact ball_subset_ball (min_le_left _ _) hx
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact fun t ht =>
      ((han u hu t ht).differentiableAt.sub differentiableAt_id).differentiableWithinAt
  · have h2 :
      Tendsto (fun x : ℂ × ℝ => withEnd (v' x.1) (dyr Y x.1 a) x.2) (𝓝[B ×ˢ Ici 0] (t, 0))
        (𝓝 (v t)) :=
      by
      have := hB2 (t, 0) ⟨mem_of_mem_nhds (hBn t ht), self_mem_Ici⟩
      have e : withEnd (v' t) (dyr Y t a) 0 = v t := by rw [Pseudo.withEnd_zero, evv t ht]
      rw [← e]; exact this
    have h3 :
      Tendsto (fun q : ℝ × ℂ => (q.2, q.1)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 t) (𝓝[B ×ˢ Ici 0] (t, 0)) :=
      by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [nhds_prod_eq];
        exact tendsto_snd.prodMk (tendsto_fst.mono_right nhdsWithin_le_nhds)
      · filter_upwards [prod_mem_prod (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))
            (hBn t ht)] with
          q hq using ⟨hq.2, mem_Ici.2 (le_of_lt (mem_Ioi.1 hq.1))⟩
    have h4 : Tendsto (fun q : ℝ × ℂ => dyr Y q.2 a q.1) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 t) (𝓝 (v t)) :=
      (h2.comp h3).congr'
        (by
          filter_upwards [prod_mem_prod (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))
              univ_mem] with
            q hq using Pseudo.withEnd_ne _ _ (ne_of_gt hq.1))
    exact h4.sub tendsto_snd
  · filter_upwards [h2, ball_mem_nhds y hr] with x h3 h4
    have h5 := (h1 x h4).1.2.2.2.1
    rwa [sub_eq_zero.1 h3] at h5

end MLC.Fbr
