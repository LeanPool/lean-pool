/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SiblingRayC

/-!
# From the root to the center of an actual satellite component

* `wake_vertex`: the repelling orbit over the wake (`ParamFacts.Mil00bOrbit`) is the cycle of the
  vertices `S.V` of the component: both tend to the parabolic cycle at the root, where the
  multiplier is not `1`.
* `center_lands`: hence the rays that land at the vertices at the center have the angles of the
  rays that land at the parabolic cycle at the root.
Hypotheses, all ACCEPTED and used before: `AMap.ParabolicFact`, `ParamFacts.Mil00bOrbit`.
-/

public section

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.SibRay
open MLC.Vertex MLC.AMap MLC.FinOrb MLC.SatRoot MLC.SatAll MLC.ParamFacts MLC.RecordWire

lemma continuous_mult (n : ℕ) : Continuous fun p : ℂ × ℂ => m n p.1 p.2 :=
  by
  have h1 : (fun p : ℂ × ℂ => m n p.1 p.2) = fun p => fderiv ℂ (J n) p (0, 1) :=
    funext fun p => m_eq n p.1 p.2
  rw [h1]
  exact ((contDiff_J n).continuous_fderiv (by simp)).clm_apply continuous_const

lemma per_bound {c z : ℂ} {n : ℕ} (hn : 0 < n) (h : (f c)^[n] z = z) : ‖z‖ ≤ 1 + ‖c‖ := by
  have h1 := SibRays.mem_K_of_per hn h
  rw [K_eq] at h1
  exact Centers.norm_le_of_Gr' h1

lemma lim_mult {ι : Type*} {l : Filter ι} {c v : ι → ℂ} {c₀ ζ : ℂ} (hc : Tendsto c l (𝓝 c₀))
    (hv : Tendsto v l (𝓝 ζ)) (n : ℕ) :
    Tendsto (fun i => m n (c i) (v i)) l (𝓝 (m n c₀ ζ)) :=
  Tendsto.comp (g := fun p : ℂ × ℂ => m n p.1 p.2) (f := fun i => (c i, v i))
    ((continuous_mult n).tendsto (c₀, ζ)) (hc.prodMk_nhds hv)

lemma lim_iter {ι : Type*} {l : Filter ι} {c v : ι → ℂ} {c₀ ζ : ℂ} (hc : Tendsto c l (𝓝 c₀))
    (hv : Tendsto v l (𝓝 ζ)) (n : ℕ) :
    Tendsto (fun i => (f (c i))^[n] (v i)) l (𝓝 ((f c₀)^[n] ζ)) :=
  Tendsto.comp (g := fun p : ℂ × ℂ => (f p.1)^[n] p.2) (f := fun i => (c i, v i))
    ((Annul.cont_iter2 n).tendsto (c₀, ζ)) (hc.prodMk_nhds hv)

/-- **the repelling orbit over the wake is the cycle of the vertices** -/
theorem wake_vertex (hP : ParabolicFact) {κ εF : ℝ} (hκ : 0 < κ) (S : SatComp κ εF) {z : ℂ}
    {a : ℕ} (Q : SatPar (S.ψ 1) S.nm S.k z a) {W : Set ℂ} (hsub : S.ψ '' ball 0 1 ⊆ W)
    {x : ℂ → ℂ} (hx : DifferentiableOn ℂ x W) {i : ℕ} (hlim : Tendsto x (𝓝[W] (S.ψ 1))
        (𝓝 ((f (S.ψ 1))^[i] z))) (hcyc : ∀ c ∈ W, (f c)^[S.nm] (x c) = x c) :
    ∃ j : ℕ, S.V 0 = (f (S.ψ 0))^[j] (x (S.ψ 0)) := by
  have hnm := S.core.nm_pos
  have hk : 0 < S.k := by have := S.core.two_le; omega
  have hψd : DifferentiableOn ℂ S.ψ (ball 0 1) := S.core.chart.diff.mono (ball_subset_ball (by
      linarith))
  have h1b : (𝓝[ball (0 : ℂ) 1] 1).NeBot := by rw [←
      mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero]; simp
  have h1mem : (1 : ℂ) ∈ ball 0 (1 + κ) := by
    rw [mem_ball_zero_iff, norm_one]
    linarith
  have hψ1 : Tendsto S.ψ (𝓝[ball 0 1] 1) (𝓝 (S.ψ 1)) :=
    ((S.core.chart.diff.differentiableAt
      (isOpen_ball.mem_nhds h1mem)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hψW : Tendsto S.ψ (𝓝[ball 0 1] 1) (𝓝[W] (S.ψ 1)) :=
    tendsto_nhdsWithin_iff.2 ⟨hψ1, by filter_upwards
            [self_mem_nhdsWithin] with μ hμ using hsub (mem_image_of_mem _ hμ)⟩
  have hy := hlim.comp hψW
  -- the parabolic cycle
  have hprim : IsPrimitiveRoot (m S.nm (S.ψ 1) z) S.k := by
    have h1 : m S.nm (S.ψ 1) z = Chart.e ((a : ℝ) / S.k) := Q.cyc.mult
    rw [h1, Chart.e]
    have := Complex.isPrimitiveRoot_exp_of_coprime a S.k hk.ne' Q.cop
    convert this using 2; push_cast; ring
  obtain ⟨hpar, -⟩ := hP (S.ψ 1) z S.nm S.k hnm hk Q.cyc.per hprim
  have hVf : ∀ μ ∈ ball (0 : ℂ) 1, (f (S.ψ μ))^[S.nm] (S.V μ) = S.V μ := fun μ hμ => fix_of_period
      (S.core.V_branch.per μ hμ)
  -- near the root the vertex is on the orbit of `x`
  have hnear : ∀ᶠ μ in 𝓝[ball (0 : ℂ) 1] 1, ∃ j ∈ Finset.range S.nm, S.V μ = (f (S.ψ μ))^[j]
      (x (S.ψ μ)) := by
    by_contra hcon
    set l := 𝓝[ball (0 : ℂ) 1] 1 ⊓ 𝓟 {μ | ¬ ∃ j ∈ Finset.range S.nm, S.V μ = (f (S.ψ μ))^[j]
        (x (S.ψ μ))} with hl
    have hlN : l.NeBot := by rw [hl, ← frequently_mem_iff_neBot]; exact not_eventually.1 hcon
    have hbd : ∀ᶠ μ in l, S.V μ ∈ closedBall (0 : ℂ) (2 + ‖S.ψ 1‖) := by
      have h1 : ∀ᶠ μ in 𝓝[ball (0 : ℂ) 1] 1, S.V μ ∈ closedBall (0 : ℂ) (2 + ‖S.ψ 1‖) := by
        filter_upwards [self_mem_nhdsWithin, hψ1.norm.eventually (gt_mem_nhds (lt_add_one _))]
            with μ h1 h2
        rw [mem_closedBall_zero_iff]; linarith [per_bound hnm (hVf μ h1)]
      exact h1.filter_mono inf_le_left
    obtain ⟨ζ, -, hζ⟩ := (isCompact_closedBall (0 : ℂ) _).exists_mapClusterPt_of_frequently
        hbd.frequently
    obtain ⟨U, hU, hVU⟩ := mapClusterPt_iff_ultrafilter.1 hζ
    have hU1 : (U : Filter ℂ) ≤ 𝓝[ball (0 : ℂ) 1] 1 := hU.trans inf_le_left
    have hpair : Tendsto (fun μ => (S.ψ μ, S.V μ)) U (𝓝 (S.ψ 1, ζ)) := (hψ1.mono_left
        hU1).prodMk_nhds hVU
    have hψU := hψ1.mono_left hU1
    have hfix : (f (S.ψ 1))^[S.nm] ζ = ζ := by
      refine tendsto_nhds_unique (lim_iter hψU hVU S.nm) (hVU.congr' ?_)
      filter_upwards [hU1 self_mem_nhdsWithin] with μ hμ using (hVf μ hμ).symm
    have hmul : m S.nm (S.ψ 1) ζ = S.ξ := tendsto_nhds_unique (lim_mult hψU hVU S.nm)
        (S.core.V_lim.mono_left hU1)
    have hfixk : (f (S.ψ 1))^[S.k * S.nm] ζ = ζ :=
      by rw [mul_comm, iterate_mul]; exact iterate_fixed hfix _
    obtain ⟨i', hi'⟩ := hpar ζ hfixk (by rw [mul_comm, m_mul hfix, hmul, S.core.prim.pow_eq_one])
    -- the point of the orbit of `x` that tends to `ζ`
    obtain ⟨j, hj, hj'⟩ : ∃ j < S.nm, (f (S.ψ 1))^[j] ((f (S.ψ 1))^[i] z) = ζ := by
      have hzf : (f (S.ψ 1))^[S.nm] z = z := Q.cyc.fix
      refine ⟨(i' + (S.nm - 1) * i) % S.nm, Nat.mod_lt _ hnm, ?_⟩
      have hmod : ∀ n : ℕ, ∀ u : ℂ, (f (S.ψ 1))^[S.nm] u = u → (f (S.ψ 1))^[n % S.nm] u =
          (f (S.ψ 1))^[n] u := fun n u hu => IsPeriodicPt.iterate_mod_apply hu n
      rw [hmod _ _ (isCycle_shift Q.cyc i).fix, ← iterate_add_apply, show i' + (S.nm - 1)
          * i + i = i' + S.nm * i by
        obtain ⟨n, hn⟩ : ∃ n, S.nm = n + 1 := ⟨S.nm - 1, by omega⟩
        rw [hn]; simp only [Nat.add_sub_cancel]; ring, iterate_add_apply, iterate_mul,
            iterate_fixed hzf, hi']
    have hyj : Tendsto (fun μ => (S.ψ μ, (f (S.ψ μ))^[j] (x (S.ψ μ)))) U (𝓝 (S.ψ 1, ζ)) := by
      have h1 := lim_iter hψU (hy.mono_left hU1) j
      rw [hj'] at h1
      exact hψU.prodMk_nhds h1
    have hd : HasDerivAt (f (S.ψ 1))^[S.nm] S.ξ ζ := by
      have := (((FinOrb.differentiable_f (S.ψ 1)).iterate S.nm) ζ).hasDerivAt
      rwa [show deriv (f (S.ψ 1))^[S.nm] ζ = S.ξ from hmul] at this
    obtain ⟨γ, -, -, -, γ4⟩ := exists_cont hfix hd (S.core.prim.ne_one (by
        have := S.core.two_le; omega))
    have E3 : ∀ᶠ μ in (U : Filter ℂ), μ ∈ ball (0 : ℂ) 1 := hU1 self_mem_nhdsWithin
    have E4 : ∀ᶠ μ in (U : Filter ℂ), ¬ ∃ j ∈ Finset.range S.nm, S.V μ = (f (S.ψ μ))^[j]
        (x (S.ψ μ)) := hU (mem_inf_of_right (mem_principal_self _))
    obtain ⟨μ, e1, e2, e3, e4⟩ := ((hpair.eventually γ4).and ((hyj.eventually γ4).and (E3.and
        E4))).exists
    refine e4 ⟨j, Finset.mem_range.2 hj, ?_⟩
    have h1 := hcyc _ (hsub (mem_image_of_mem _ e3))
    exact (e1 (hVf μ e3)).trans (e2 (by
      change (f (S.ψ μ))^[S.nm] ((f (S.ψ μ))^[j] (x (S.ψ μ))) = (f (S.ψ μ))^[j] (x (S.ψ μ))
      rw [← iterate_add_apply, add_comm, iterate_add_apply, h1])).symm
  -- one index near a point of the disk
  obtain ⟨O, hO, hO1, hO2⟩ := mem_nhdsWithin.1 hnear
  obtain ⟨μ₀, h3, h4⟩ := mem_closure_iff.1 (mem_closure_iff_nhdsWithin_neBot.2 h1b) O hO hO1
  have h5 : ∀ᶠ μ in 𝓝[≠] μ₀, ∃ j ∈ Finset.range S.nm, S.V μ = (f (S.ψ μ))^[j] (x (S.ψ μ)) :=
    mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset ((hO.inter isOpen_ball).mem_nhds ⟨h3, h4⟩)
        hO2)
  obtain ⟨j, h6⟩ : ∃ j, ∃ᶠ μ in 𝓝[≠] μ₀, S.V μ = (f (S.ψ μ))^[j] (x (S.ψ μ)) := by
    by_contra hcon
    push Not at hcon
    have h7 : ∀ᶠ μ in 𝓝[≠] μ₀, ∀ j ∈ Finset.range S.nm, S.V μ ≠ (f (S.ψ μ))^[j] (x (S.ψ μ)) :=
        (Finset.range S.nm).eventually_all.2 fun j _ => hcon j
    obtain ⟨μ, ⟨j, a1, a2⟩, a3⟩ := (h5.and h7).exists
    exact a3 j a1 a2
  have hyd : DifferentiableOn ℂ (fun μ => (f (S.ψ μ))^[j] (x (S.ψ μ))) (ball 0 1) :=
    differentiableOn_iter hψd (hx.comp hψd fun μ hμ => hsub (mem_image_of_mem _ hμ)) j
  exact ⟨j, (S.core.V_branch.diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      (hyd.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected h4 h6 (mem_ball_self
      one_pos)⟩

end MLC.SibRay
