/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.OpenMapping
meta import Mathlib.Tactic.FunProp
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Push
public import TauCeti.Analysis.Complex.Conformal.LocalDegree
public import TauCeti.Analysis.Analytic.IsolatedCriticalPoints

/-!
# Proper holomorphic maps to the exterior of the disk

**`bijOn_of_proper`**: a holomorphic map `F` from an open set `U ⊆ ℂ` to `{|w| > 1}` for which the
sets `{a ≤ |F| ≤ b}`, `a > 1`, are compact, and which is injective where `|F|` is large, is a
bijection of `U`
onto `{|w| > 1}`. No connectedness of `U` is needed.
Surjectivity: the image is open and closed. Injectivity: otherwise take pairs `c₁ ≠ c₂` with `F c₁
= F c₂` and `|F c₁|` tending to its supremum `t`; in the limit there are two points, or one
critical point, with `|F| = t`,
and by the open mapping theorem (local degree) there is a pair with a larger `|F|`.
-/

public section

open Set Filter Topology Metric Complex

namespace MLC.Btt

variable {F : ℂ → ℂ} {U : Set ℂ}

/-- a map with compact level sets is nowhere locally constant -/
lemma not_const (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hm : MapsTo F U {w | 1 < ‖w‖})
    (hK : ∀ a b : ℝ, 1 < a → IsCompact (U ∩ {c | a ≤ ‖F c‖ ∧ ‖F c‖ ≤ b})) {c : ℂ}
    (hc : c ∈ U) : ∀ᶠ z in 𝓝[≠] c, F z ≠ F c :=
  by
  refine
    (((hF.analyticAt (hU.mem_nhds hc)).eventually_eq_or_eventually_ne
          analyticAt_const).resolve_left
      fun h0 => ?_)
  set A := {x | ∀ᶠ z in 𝓝 x, F z = F c ∧ z ∈ U}
  have hA0 : c ∈ A := h0.and (hU.mem_nhds hc)
  have hAK : A ⊆ U ∩ {z | ‖F c‖ ≤ ‖F z‖ ∧ ‖F z‖ ≤ ‖F c‖} := fun x hx =>
    by
    obtain ⟨h1, h2⟩ := hx.self_of_nhds
    exact ⟨h2, by rw [mem_ofPred_eq, h1]; exact ⟨le_rfl, le_rfl⟩⟩
  have hKc := hK ‖F c‖ ‖F c‖ (hm hc)
  have hAo : IsOpen A := isOpen_iff_mem_nhds.2 fun x hx => eventually_eventually_nhds.2 hx
  have hAc : IsClosed A :=
    isClosed_of_closure_subset fun x hx =>
      by
      by_contra hxA
      have hxU := (closure_minimal hAK hKc.isClosed hx).1
      have h1 : ∃ᶠ z in 𝓝[≠] x, F z = F c :=
        by
        have h2 : ∃ᶠ z in 𝓝 x, z ∈ A := mem_closure_iff_frequently.1 hx
        rw [frequently_nhdsWithin_iff]
        exact
          h2.mono fun z hz =>
            ⟨hz.self_of_nhds.1, fun e => hxA (by rw [← mem_singleton_iff.1 e]; exact hz)⟩
      have h3 :=
        (((hF.analyticAt (hU.mem_nhds hxU)).eventually_eq_or_eventually_ne
              (analyticAt_const (v := F c))).resolve_right
          fun h4 => h1 h4)
      exact hxA (h3.and (hU.mem_nhds hxU))
  have h1 : A = univ :=
    (isClopen_iff.1 ⟨hAc, hAo⟩).resolve_left (ne_empty_iff_nonempty.2 ⟨c, hA0⟩)
  have h2 : Bornology.IsBounded (univ : Set ℂ) := by
    rw [← h1]
    exact hKc.isBounded.subset hAK
  exact NormedSpace.unbounded_univ ℂ ℂ h2

/-- near a critical point each nearby value has two preimages -/
lemma two_near {c : ℂ} (hF : AnalyticAt ℂ F c) (hne : ∀ᶠ z in 𝓝[≠] c, F z ≠ F c)
    (hd : deriv F c = 0) (hU : U ∈ 𝓝 c) :
    ∃ δ > 0,
      ∀ w : ℂ, w ≠ F c → ‖w - F c‖ < δ → ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ F a = w ∧ F b = w :=
  by
  obtain ⟨r, hrU, ⟨h1, h2, h3⟩, hr⟩ :=
    (((eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds).and
        ((hF.eventually_analyticOnNhd_closedBall_and_ne_and_deriv_ne_zero hne).and
          self_mem_nhdsWithin)).exists
  have hr : 0 < r := hr
  obtain ⟨δ, hδ, h4⟩ := TauCeti.localDegree_card hr h1 h2 h3
  have hA : AnalyticAt ℂ (fun ζ => F ζ - F c) c := hF.sub analyticAt_const
  have htop : analyticOrderAt (fun ζ => F ζ - F c) c ≠ ⊤ :=
    by
    rw [Ne, analyticOrderAt_eq_top]
    intro h
    obtain ⟨z, h5, h6⟩ := ((hne.and (h.filter_mono nhdsWithin_le_nhds)).exists)
    exact h5 (sub_eq_zero.1 h6)
  have h5 : 2 ≤ analyticOrderNatAt (fun ζ => F ζ - F c) c :=
    by
    have hle : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun ζ => F ζ - F c) c :=
      by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hA]
      intro i hi
      interval_cases i
      · simp
      · simpa [iteratedDeriv_one, deriv_sub_const] using hd
    simpa [analyticOrderNatAt] using (ENat.toNat_le_toNat hle htop)
  refine ⟨δ, hδ, fun w hw hwδ => ?_⟩
  obtain ⟨h6, h7, -⟩ := h4 w hw hwδ
  have := h6.to_subtype
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Set.one_lt_ncard_iff_nontrivial.mp
      (show 1 < {z ∈ ball c r | F z = w}.ncard by rw [h7]; omega)
  exact
    ⟨a, hrU (ball_subset_closedBall ha.1), b, hrU (ball_subset_closedBall hb.1), hab, ha.2,
      hb.2⟩

/--
**Proper holomorphic maps to the exterior of the disk that are injective near `∞` are bijective.**
-/
theorem bijOn_of_proper (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hm : MapsTo F U {w | 1 < ‖w‖})
    (hK : ∀ a b : ℝ, 1 < a → IsCompact (U ∩ {c | a ≤ ‖F c‖ ∧ ‖F c‖ ≤ b})) (hne : U.Nonempty)
    (hinf : ∃ R : ℝ, InjOn F (U ∩ {c | R < ‖F c‖})) : BijOn F U {w | 1 < ‖w‖} :=
  by
  have han : ∀ c ∈ U, AnalyticAt ℂ F c := fun c hc => hF.analyticAt (hU.mem_nhds hc)
  have hnc : ∀ c ∈ U, ∀ᶠ z in 𝓝[≠] c, F z ≠ F c := fun c hc => not_const hU hF hm hK hc
  have hop : ∀ c ∈ U, 𝓝 (F c) ≤ map F (𝓝 c) := fun c hc =>
    (han c hc).eventually_constant_or_nhds_le_map_nhds.resolve_left fun h =>
      by
      obtain ⟨z, h1, h2⟩ := ((hnc c hc).and (h.filter_mono nhdsWithin_le_nhds)).exists
      exact h1 h2
  refine ⟨hm, ?_, ?_⟩
  · -- injectivity
    obtain ⟨R, hR⟩ := hinf
    by_contra hcon
    set T := {t : ℝ | ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ F a = F b ∧ ‖F a‖ = t}
    have hT0 : T.Nonempty := by
      unfold InjOn at hcon; push Not at hcon
      obtain ⟨a, ha, b, hb, h1, h2⟩ := hcon
      exact ⟨_, a, ha, b, hb, h2, h1, rfl⟩
    have hTb : BddAbove T :=
      ⟨R, by
        rintro _ ⟨a, ha, b, hb, h1, h2, rfl⟩
        by_contra! h3
        exact h1 (hR ⟨ha, h3⟩ ⟨hb, by rw [mem_ofPred_eq, ← h2]; exact h3⟩ h2)⟩
    obtain ⟨u, hu, hut, huT⟩ := exists_seq_tendsto_sSup hT0 hTb
    choose a ha b hb hab he hn using huT
    set t := sSup T
    have h1 : 1 < u 0 := by rw [← hn 0]; exact hm (ha 0)
    have hKc := hK (u 0) t h1
    have haK :
      ∀ n,
        (a n, b n) ∈
          (U ∩ {c | u 0 ≤ ‖F c‖ ∧ ‖F c‖ ≤ t}) ×ˢ (U ∩ {c | u 0 ≤ ‖F c‖ ∧ ‖F c‖ ≤ t}) :=
      fun n =>
      by
      have h2 : u 0 ≤ ‖F (a n)‖ ∧ ‖F (a n)‖ ≤ t := by
        rw [hn n]
        exact ⟨hu (Nat.zero_le n), le_csSup hTb ⟨a n, ha n, b n, hb n, hab n, he n, hn n⟩⟩
      exact ⟨⟨ha n, h2⟩, ⟨hb n, by rw [mem_ofPred_eq, ← he n]; exact h2⟩⟩
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, φ, hφ, hlim⟩ := (hKc.prod hKc).tendsto_subseq haK
    have lx : Tendsto (fun n => a (φ n)) atTop (𝓝 x) := (continuous_fst.tendsto _).comp hlim
    have ly : Tendsto (fun n => b (φ n)) atTop (𝓝 y) := (continuous_snd.tendsto _).comp hlim
    have fx := (han x hx.1).continuousAt.tendsto.comp lx
    have fy := (han y hy.1).continuousAt.tendsto.comp ly
    have hxy : F x = F y := tendsto_nhds_unique fx (fy.congr fun n => (he (φ n)).symm)
    have hxt : ‖F x‖ = t :=
      tendsto_nhds_unique fx.norm
        ((hut.comp hφ.tendsto_atTop).congr fun n => (hn (φ n)).symm)
    have hF0 : F x ≠ 0 :=
      norm_pos_iff.1
        (one_pos.trans (hm hx.1))
          -- values with a larger modulus
    have hw : Tendsto (fun η : ℝ => F x * ((1 + η : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (F x)) :=
      by
      have h2 : Continuous fun η : ℝ => F x * ((1 + η : ℝ) : ℂ) := by fun_prop
      have h3 := h2.tendsto 0
      simp only [add_zero, ofReal_one, mul_one] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have hwt : ∀ᶠ η : ℝ in 𝓝[>] 0, t < ‖F x * ((1 + η : ℝ) : ℂ)‖ :=
      by
      filter_upwards [self_mem_nhdsWithin] with η hη
      have hη : 0 < η := hη
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith), hxt]
      have : 0 < t := by rw [← hxt]; exact norm_pos_iff.2 hF0
      nlinarith
    have hfin :
      ∀ᶠ η : ℝ in 𝓝[>] 0,
        ∃ p ∈ U,
          ∃ q ∈ U, p ≠ q ∧ F p = F x * ((1 + η : ℝ) : ℂ) ∧ F q = F x * ((1 + η : ℝ) : ℂ) :=
      by
      by_cases e : x = y
      · -- one critical point
        subst e
        have hd : deriv F x = 0 := by
          by_contra hd
          obtain ⟨V, hV, hi⟩ :=
            (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (han x hx.1)).2 hd
          obtain ⟨n, h2, h3⟩ := ((lx.eventually_mem hV).and (ly.eventually_mem hV)).exists
          exact hab _ (hi h2 h3 (he _))
        obtain ⟨δ, hδ, h2⟩ := two_near (han x hx.1) (hnc x hx.1) hd (hU.mem_nhds hx.1)
        filter_upwards [hw.eventually (ball_mem_nhds _ hδ), hwt] with η h3 h4
        exact
          h2 _ (fun h5 => by rw [h5, hxt] at h4; exact lt_irrefl _ h4)
            (mem_ball_iff_norm.1 h3)
      · -- two points
        obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := t2_separation e
        have h2 : F '' (A ∩ U) ∈ 𝓝 (F x) :=
          hop x hx.1 (image_mem_map ((hA.inter hU).mem_nhds ⟨hxA, hx.1⟩))
        have h3 : F '' (B ∩ U) ∈ 𝓝 (F x) := by
          rw [hxy]
          exact hop y hy.1 (image_mem_map ((hB.inter hU).mem_nhds ⟨hyB, hy.1⟩))
        filter_upwards [hw.eventually_mem h2, hw.eventually_mem h3] with η ⟨p, hp, h4⟩
          ⟨q, hq, h5⟩
        exact ⟨p, hp.2, q, hq.2, fun h => Set.disjoint_left.1 hAB hp.1 (h ▸ hq.1), h4, h5⟩
    obtain ⟨η, h2, p, hp, q, hq, h3, h4, h5⟩ := (hwt.and hfin).exists
    exact
      absurd (le_csSup hTb ⟨p, hp, q, hq, h3, h4.trans h5.symm, congrArg norm h4⟩)
        (not_le.2 h2)
  · -- surjectivity
    have hio : IsOpen (F '' U) :=
      isOpen_iff_mem_nhds.2
        (by rintro _ ⟨c, hc, rfl⟩; exact hop c hc (image_mem_map (hU.mem_nhds hc)))
    have hconn : IsPreconnected {w : ℂ | 1 < ‖w‖} :=
      by
      have h1 : {w : ℂ | 1 < ‖w‖} = exp '' {s : ℂ | 0 < s.re} :=
        by
        ext w
        constructor
        · intro hw
          have h0 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans hw)
          exact ⟨log w, by rw [mem_ofPred_eq, log_re]; exact Real.log_pos hw, exp_log h0⟩
        · rintro ⟨s, hs, rfl⟩
          rw [mem_ofPred_eq, norm_exp]; exact Real.one_lt_exp_iff.2 hs
      rw [h1];
      exact (convex_halfSpace_re_gt 0).isPreconnected.image _ continuous_exp.continuousOn
    obtain ⟨c₀, hc₀⟩ := hne
    refine
      hconn.subset_of_closure_inter_subset hio ⟨F c₀, hm hc₀, mem_image_of_mem F hc₀⟩ ?_
    rintro w ⟨hw, hw1⟩
    have hw1 : 1 < ‖w‖ := hw1
    set K := U ∩ {c | (1 + ‖w‖) / 2 ≤ ‖F c‖ ∧ ‖F c‖ ≤ ‖w‖ + 1}
    have hKi : IsClosed (F '' K) :=
      ((hK _ _ (by linarith)).image_of_continuousOn
          (hF.continuousOn.mono inter_subset_left)).isClosed
    have h1 : w ∈ closure (F '' K) :=
      by
      refine mem_closure_iff_frequently.2 ?_
      have h2 := mem_closure_iff_frequently.1 hw
      have h3 : ∀ᶠ z : ℂ in 𝓝 w, (1 + ‖w‖) / 2 < ‖z‖ ∧ ‖z‖ < ‖w‖ + 1 :=
        (continuous_norm.tendsto w).eventually
          ((lt_mem_nhds (by linarith)).and (gt_mem_nhds (by linarith)))
      refine (h2.and_eventually h3).mono ?_
      rintro _ ⟨⟨c, hc, rfl⟩, h4, h5⟩
      exact ⟨c, ⟨hc, h4.le, h5.le⟩, rfl⟩
    rw [hKi.closure_eq] at h1
    exact image_mono inter_subset_left h1

end MLC.Btt
