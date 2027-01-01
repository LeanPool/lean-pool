/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LitC
public import LeanPool.MandelbrotLocalConnectivity.SiblingRayE

/-!
# The wake and the portrait of a satellite component, from the statements of [Mil00b]

`SatFam.PortraitFacts` and `RecordWire.PortraitAngles` (field `portrait` of `RayRest`) say that
over a satellite component the rays at the parent cycle do not depend on the parameter and form
one cycle under doubling. [Jas26b, 17.1] argues this from [Mil00b]. Here both are PROVED from
`ParamFacts.Mil00b`, `ParamFacts.Mil00bOrbit` (statements of [Mil00b], ACCEPTED) and the external
rays.
* `satPar_of_core`: the vertices tend to a parabolic cycle at the root, of the same period, with
  multiplier `ξ`;
* `vertex_eq_wake`: they are the repelling orbit over the wake; the argument is that of
  `SibRay.wake_vertex`, for `SatCore`;
* `portraitAngles`, `portraitFacts`.
-/

public section

open Set Filter Topology Metric Complex Function
open scoped Real

noncomputable section
namespace MLC.Lit
open MLC.Vertex MLC.AMap MLC.FinOrb MLC.SatRoot MLC.SatAll MLC.ParamFacts MLC.RecordWire MLC.SibRay

variable {κ εF : ℝ} {ψp ψ : ℂ → ℂ} {nm k : ℕ} {ξ : ℂ} {V : ℂ → ℂ}

lemma nebot1 : (𝓝[ball (0 : ℂ) 1] 1).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero]; simp

lemma core_lim (hκ : 0 < κ) (D : SatCore κ εF ψp ψ nm k ξ V) :
    Tendsto ψ (𝓝[ball 0 1] 1) (𝓝 (ψ 1)) := by
  have h1 : (1 : ℂ) ∈ ball 0 (1 + κ) := by
    rw [mem_ball_zero_iff, norm_one]
    linarith
  exact ((D.chart.diff.differentiableAt (isOpen_ball.mem_nhds h1)).continuousAt.tendsto).mono_left
    nhdsWithin_le_nhds

lemma core_fix (D : SatCore κ εF ψp ψ nm k ξ V) {μ : ℂ} (hμ : μ ∈ ball (0 : ℂ) 1) :
    (f (ψ μ))^[nm] (V μ) = V μ :=
  fix_of_period (D.V_branch.per μ hμ)

/--
**at the root the vertices become a parabolic cycle** of the same period `nm`, with the multiplier
`ξ = e(a/k)`
-/
theorem satPar_of_core (hκ : 0 < κ) (D : SatCore κ εF ψp ψ nm k ξ V) :
    ∃ (z : ℂ) (a : ℕ), SatPar (ψ 1) nm k z a ∧ ξ = Chart.e ((a : ℝ) / k) :=
  by
  have hnm := D.nm_pos
  have hk2 := D.two_le
  have h1b := nebot1
  have hψ1 := core_lim hκ D
  set l := 𝓝[ball (0 : ℂ) 1] 1 with hl
  have hbd : ∀ᶠ μ in l, V μ ∈ closedBall (0 : ℂ) (2 + ‖ψ 1‖) :=
    by
    filter_upwards [self_mem_nhdsWithin,
      hψ1.norm.eventually (gt_mem_nhds (lt_add_one _))] with μ h1 h2
    rw [mem_closedBall_zero_iff]; linarith [per_bound hnm (core_fix D h1)]
  obtain ⟨ζ, -, hζ⟩ :=
    (isCompact_closedBall (0 : ℂ) _).exists_mapClusterPt_of_frequently hbd.frequently
  obtain ⟨U, hU1, hVU⟩ := mapClusterPt_iff_ultrafilter.1 hζ
  have hψU := hψ1.mono_left hU1
  have hball : ∀ᶠ μ in (U : Filter ℂ), μ ∈ ball (0 : ℂ) 1 := hU1 self_mem_nhdsWithin
  have hfix : (f (ψ 1))^[nm] ζ = ζ :=
    by
    refine tendsto_nhds_unique (lim_iter hψU hVU nm) (hVU.congr' ?_)
    filter_upwards [hball] with μ hμ using (core_fix D hμ).symm
  have hmul : m nm (ψ 1) ζ = ξ :=
    tendsto_nhds_unique (lim_mult hψU hVU nm) (D.V_lim.mono_left hU1)
  have hd : HasDerivAt (f (ψ 1))^[nm] ξ ζ :=
    by
    have := (((FinOrb.differentiable_f (ψ 1)).iterate nm) ζ).hasDerivAt
    rwa [show deriv (f (ψ 1))^[nm] ζ = ξ from hmul] at this
  have hξ : ξ ≠ 1 :=
    D.prim.ne_one
      (by omega)
  -- The continuation of a point of smaller period would be the vertex.
  set d := minimalPeriod (f (ψ 1)) ζ with hd0
  have hdvd : d ∣ nm := IsPeriodicPt.minimalPeriod_dvd hfix
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hnm
  obtain ⟨e, he⟩ := hdvd
  have hfixd : (f (ψ 1))^[d] ζ = ζ := iterate_minimalPeriod
  have hdd := (((FinOrb.differentiable_f (ψ 1)).iterate d) ζ).hasDerivAt
  have hlam : deriv (f (ψ 1))^[d] ζ ≠ 1 := fun h =>
    hξ
      (by
        have h2 := HasDerivAt.iterate ζ hdd hfixd e
        rw [← iterate_mul, ← he, h, one_pow] at h2
        exact hd.unique h2)
  obtain ⟨γ, γ1, γ2, γ3, -⟩ := exists_cont hfixd hdd hlam
  obtain ⟨γ', -, -, -, γ4⟩ := exists_cont hfix hd hξ
  have hpair : Tendsto (fun μ => (ψ μ, V μ)) U (𝓝 (ψ 1, ζ)) := hψU.prodMk_nhds hVU
  have hpair' : Tendsto (fun μ => (ψ μ, γ (ψ μ))) U (𝓝 (ψ 1, ζ)) :=
    hψU.prodMk_nhds
      (by have := γ1.continuousAt.tendsto; rw [γ2] at this; exact this.comp hψU)
  obtain ⟨μ, e1, e2, e3, e4⟩ :=
    ((hpair.eventually γ4).and
        ((hpair'.eventually γ4).and ((hψU.eventually γ3).and hball))).exists
  have h5 : V μ = γ (ψ μ) := (e1 (core_fix D e4)).trans (e2 (by
    change (f (ψ μ))^[nm] (γ (ψ μ)) = γ (ψ μ); rw [he, iterate_mul];
            exact iterate_fixed e3 _)).symm
  have h6 : nm ∣ d := by
    rw [← D.V_branch.per μ e4]
    exact IsPeriodicPt.minimalPeriod_dvd (by rw [h5]; exact e3)
  have h7 : d = nm := Nat.dvd_antisymm ⟨e, he⟩ h6
  obtain ⟨a, ha, hc, hea⟩ := (Complex.isPrimitiveRoot_iff _ _ (by omega)).1 D.prim
  have hξe : ξ = Chart.e ((a : ℝ) / k) := by rw [← hea, Chart.e]; push_cast; rfl
  exact ⟨ζ, a, ⟨⟨hnm, h7, by rw [hd.deriv, hξe]⟩, hc, ha, hk2⟩, hξe⟩

/-- **the vertices are the repelling orbit over the wake**, with one index over the whole
component (the argument of `SibRay.wake_vertex`) -/
theorem vertex_eq_wake (hP : ParabolicFact) (hκ : 0 < κ) (D : SatCore κ εF ψp ψ nm k ξ V) {z : ℂ}
    {a : ℕ} (Q : SatPar (ψ 1) nm k z a) {W : Set ℂ} (hsub : ψ '' ball 0 1 ⊆ W)
    {x : ℂ → ℂ} (hx : DifferentiableOn ℂ x W) {i : ℕ} (hlim : Tendsto x (𝓝[W] (ψ 1))
        (𝓝 ((f (ψ 1))^[i] z))) (hcyc : ∀ c ∈ W, (f c)^[nm] (x c) = x c) :
    ∃ j : ℕ, ∀ μ ∈ ball (0 : ℂ) 1, V μ = (f (ψ μ))^[j] (x (ψ μ)) := by
  have hnm := D.nm_pos
  have hk : 0 < k := by have := D.two_le; omega
  have hψd : DifferentiableOn ℂ ψ (ball 0 1) := D.chart.diff.mono (ball_subset_ball (by linarith))
  have h1b : (𝓝[ball (0 : ℂ) 1] 1).NeBot := by rw [←
      mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero]; simp
  have hψ1 : Tendsto ψ (𝓝[ball 0 1] 1) (𝓝 (ψ 1)) :=
    ((D.chart.diff.differentiableAt (isOpen_ball.mem_nhds (by
      rw [mem_ball_zero_iff, norm_one];
      linarith))).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hψW : Tendsto ψ (𝓝[ball 0 1] 1) (𝓝[W] (ψ 1)) :=
    tendsto_nhdsWithin_iff.2 ⟨hψ1, by filter_upwards
            [self_mem_nhdsWithin] with μ hμ using hsub (mem_image_of_mem _ hμ)⟩
  have hy := hlim.comp hψW
  -- the parabolic cycle
  have hprim : IsPrimitiveRoot (m nm (ψ 1) z) k := by
    have h1 : m nm (ψ 1) z = Chart.e ((a : ℝ) / k) := Q.cyc.mult
    rw [h1, Chart.e]
    have := Complex.isPrimitiveRoot_exp_of_coprime a k hk.ne' Q.cop
    convert this using 2; push_cast; ring
  obtain ⟨hpar, -⟩ := hP (ψ 1) z nm k hnm hk Q.cyc.per hprim
  have hVf : ∀ μ ∈ ball (0 : ℂ) 1, (f (ψ μ))^[nm] (V μ) = V μ := fun μ hμ => fix_of_period
      (D.V_branch.per μ hμ)
  -- near the root the vertex is on the orbit of `x`
  have hnear : ∀ᶠ μ in 𝓝[ball (0 : ℂ) 1] 1, ∃ j ∈ Finset.range nm, V μ = (f (ψ μ))^[j] (x (ψ μ))
      := by
    by_contra hcon
    set l := 𝓝[ball (0 : ℂ) 1] 1 ⊓ 𝓟 {μ | ¬ ∃ j ∈ Finset.range nm, V μ = (f (ψ μ))^[j] (x (ψ μ))}
        with hl
    have hlN : l.NeBot := by rw [hl, ← frequently_mem_iff_neBot]; exact not_eventually.1 hcon
    have hbd : ∀ᶠ μ in l, V μ ∈ closedBall (0 : ℂ) (2 + ‖ψ 1‖) := by
      have h1 : ∀ᶠ μ in 𝓝[ball (0 : ℂ) 1] 1, V μ ∈ closedBall (0 : ℂ) (2 + ‖ψ 1‖) := by
        filter_upwards [self_mem_nhdsWithin, hψ1.norm.eventually (gt_mem_nhds (lt_add_one _))]
            with μ h1 h2
        rw [mem_closedBall_zero_iff]; linarith [per_bound hnm (hVf μ h1)]
      exact h1.filter_mono inf_le_left
    obtain ⟨ζ, -, hζ⟩ := (isCompact_closedBall (0 : ℂ) _).exists_mapClusterPt_of_frequently
        hbd.frequently
    obtain ⟨U, hU, hVU⟩ := mapClusterPt_iff_ultrafilter.1 hζ
    have hU1 : (U : Filter ℂ) ≤ 𝓝[ball (0 : ℂ) 1] 1 := hU.trans inf_le_left
    have hpair : Tendsto (fun μ => (ψ μ, V μ)) U (𝓝 (ψ 1, ζ)) := (hψ1.mono_left hU1).prodMk_nhds hVU
    have hψU := hψ1.mono_left hU1
    have hfix : (f (ψ 1))^[nm] ζ = ζ := by
      refine tendsto_nhds_unique (lim_iter hψU hVU nm) (hVU.congr' ?_)
      filter_upwards [hU1 self_mem_nhdsWithin] with μ hμ using (hVf μ hμ).symm
    have hmul : m nm (ψ 1) ζ = ξ := tendsto_nhds_unique (lim_mult hψU hVU nm) (D.V_lim.mono_left
        hU1)
    have hfixk : (f (ψ 1))^[k * nm] ζ = ζ := by
      rw [mul_comm, iterate_mul]
      exact iterate_fixed hfix _
    obtain ⟨i', hi'⟩ := hpar ζ hfixk (by rw [mul_comm, m_mul hfix, hmul, D.prim.pow_eq_one])
    -- the point of the orbit of `x` that tends to `ζ`
    obtain ⟨j, hj, hj'⟩ : ∃ j < nm, (f (ψ 1))^[j] ((f (ψ 1))^[i] z) = ζ := by
      have hzf : (f (ψ 1))^[nm] z = z := Q.cyc.fix
      refine ⟨(i' + (nm - 1) * i) % nm, Nat.mod_lt _ hnm, ?_⟩
      have hmod : ∀ n : ℕ, ∀ u : ℂ, (f (ψ 1))^[nm] u = u → (f (ψ 1))^[n % nm] u = (f (ψ 1))^[n]
          u := fun n u hu => IsPeriodicPt.iterate_mod_apply hu n
      rw [hmod _ _ (isCycle_shift Q.cyc i).fix, ← iterate_add_apply, show i' + (nm - 1) * i + i =
          i' + nm * i by
        obtain ⟨n, hn⟩ : ∃ n, nm = n + 1 := ⟨nm - 1, by omega⟩
        rw [hn]; simp only [Nat.add_sub_cancel]; ring, iterate_add_apply, iterate_mul,
            iterate_fixed hzf, hi']
    have hyj : Tendsto (fun μ => (ψ μ, (f (ψ μ))^[j] (x (ψ μ)))) U (𝓝 (ψ 1, ζ)) := by
      have h1 := lim_iter hψU (hy.mono_left hU1) j
      rw [hj'] at h1
      exact hψU.prodMk_nhds h1
    have hd : HasDerivAt (f (ψ 1))^[nm] ξ ζ := by
      have := (((FinOrb.differentiable_f (ψ 1)).iterate nm) ζ).hasDerivAt
      rwa [show deriv (f (ψ 1))^[nm] ζ = ξ from hmul] at this
    obtain ⟨γ, -, -, -, γ4⟩ := exists_cont hfix hd (D.prim.ne_one (by have := D.two_le; omega))
    have E3 : ∀ᶠ μ in (U : Filter ℂ), μ ∈ ball (0 : ℂ) 1 := hU1 self_mem_nhdsWithin
    have E4 : ∀ᶠ μ in (U : Filter ℂ), ¬ ∃ j ∈ Finset.range nm, V μ = (f (ψ μ))^[j] (x (ψ μ)) :=
        hU (mem_inf_of_right (mem_principal_self _))
    obtain ⟨μ, e1, e2, e3, e4⟩ := ((hpair.eventually γ4).and ((hyj.eventually γ4).and (E3.and
        E4))).exists
    refine e4 ⟨j, Finset.mem_range.2 hj, ?_⟩
    have h1 := hcyc _ (hsub (mem_image_of_mem _ e3))
    exact (e1 (hVf μ e3)).trans (e2 (by
      change (f (ψ μ))^[nm] ((f (ψ μ))^[j] (x (ψ μ))) = (f (ψ μ))^[j] (x (ψ μ))
      rw [← iterate_add_apply, add_comm, iterate_add_apply, h1])).symm
  -- one index near a point of the disk
  obtain ⟨O, hO, hO1, hO2⟩ := mem_nhdsWithin.1 hnear
  obtain ⟨μ₀, h3, h4⟩ := mem_closure_iff.1 (mem_closure_iff_nhdsWithin_neBot.2 h1b) O hO hO1
  have h5 : ∀ᶠ μ in 𝓝[≠] μ₀, ∃ j ∈ Finset.range nm, V μ = (f (ψ μ))^[j] (x (ψ μ)) :=
    mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset ((hO.inter isOpen_ball).mem_nhds ⟨h3, h4⟩)
        hO2)
  obtain ⟨j, h6⟩ : ∃ j, ∃ᶠ μ in 𝓝[≠] μ₀, V μ = (f (ψ μ))^[j] (x (ψ μ)) := by
    by_contra hcon
    push Not at hcon
    have h7 : ∀ᶠ μ in 𝓝[≠] μ₀, ∀ j ∈ Finset.range nm, V μ ≠ (f (ψ μ))^[j] (x (ψ μ)) :=
        (Finset.range nm).eventually_all.2 fun j _ => hcon j
    obtain ⟨μ, ⟨j, a1, a2⟩, a3⟩ := (h5.and h7).exists
    exact a3 j a1 a2
  have hyd : DifferentiableOn ℂ (fun μ => (f (ψ μ))^[j] (x (ψ μ))) (ball 0 1) :=
    differentiableOn_iter hψd (hx.comp hψd fun μ hμ => hsub (mem_image_of_mem _ hμ)) j
  exact ⟨j, (D.V_branch.diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      (hyd.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected h4 h6⟩



/-- the parameters of a satellite component lie in `M` -/
lemma core_mem_M {εA CA : ℝ} (hA : A6 εA CA) (D : SatCore κ εF ψp ψ nm k ξ V) {μ : ℂ}
    (hμ : ‖μ‖ < 1) : ψ μ ∈ M :=
  by
  obtain ⟨z, h1, h2⟩ := D.cyc μ hμ
  exact
    (⟨by have := D.nm_pos; have := D.two_le; positivity, h1, h2⟩ :
          IsCycle (ψ μ) (k * nm) z μ).mem_M
      hA hμ

/-- the data over a satellite component from [Mil00b]: the root, the characteristic arc, the wake,
and the angles of the rays at the vertices, which are those of the parabolic cycle -/
theorem core_wake {Φ : ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} (hP : ParabolicFact) {εA CA : ℝ} (hA : A6 εA CA)
    (N : Mil00b Φ R) (N' : Mil00bOrbit Φ R) (hκ : 0 < κ) (D : SatCore κ εF ψp ψ nm k ξ V) :
    ∃ (z : ℂ) (a : ℕ) (t t' : ℝ), ξ = Chart.e ((a : ℝ) / k) ∧ SatPar (ψ 1) nm k z a ∧ CharArc R (ψ
        1) z t t' ∧ ∀ μ ∈ ball (0 : ℂ) 1, ∀ i θ, Pseudo.Lands R (ψ μ) θ ((f (ψ μ))^[i] (V μ))
        ↔ Pseudo.Lands R (ψ 1) θ ((f (ψ 1))^[i] z) := by
  obtain ⟨z, a, Q, hξ⟩ := satPar_of_core hκ D
  obtain ⟨t, t', Ch⟩ := N.arc Q
  have hnz : NeZero (nm * k) := ⟨by have := D.nm_pos; have := D.two_le; positivity⟩
  have hsub : ψ '' ball 0 1 ⊆ WP Φ t t' (ψ 1) := by
    refine N.inside Q Ch ψ ⟨multChart_of (D.chart.diff.mono (ball_subset_ball (by linarith)))
        D.chart.inj fun l hl => ?_, (core_lim hκ D).mapClusterPt⟩
    obtain ⟨w, h1, h2⟩ := D.cyc l (mem_ball_zero_iff.1 hl)
    rw [mul_comm k nm] at h1 h2
    exact ⟨w, Nat.pos_of_ne_zero hnz.out, h1, h2⟩
  obtain ⟨x, x1, ⟨i, x2⟩, x3⟩ := N' Q Ch
  have hfix : ∀ c ∈ WP Φ t t' (ψ 1), (f c)^[nm] (x c) = x c := fun c hc => by
      obtain ⟨m, h1, -⟩ := (x3 c hc).1; exact h1.fix
  obtain ⟨j, hj⟩ := vertex_eq_wake hP hκ D Q hsub x1 x2 hfix
  -- shift the base point of the parabolic cycle by `j`
  have Q' : SatPar (ψ 1) nm k ((f (ψ 1))^[j] z) a := ⟨isCycle_shift Q.cyc j, Q.cop, Q.lt, Q.two_le⟩
  obtain ⟨s, s', Ch'⟩ := N.arc Q'
  refine ⟨_, a, s, s', hξ, Q', Ch', fun μ hμ i θ => ?_⟩
  rw [hj μ hμ, ← iterate_add_apply, ← iterate_add_apply]
  exact (x3 _ (hsub (mem_image_of_mem _ hμ))).2 (core_mem_M hA D (mem_ball_zero_iff.1 hμ)) (i + j) θ

/-- the label `lab … i` in terms of a natural number -/
lemma lab_mod {c z : ℂ} {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (h : (f c)^[n] z = z) (j : ℤ) :
    (f c)^[(j % (k * n : ℕ)).toNat] z = lab c n z j :=
  by
  have h1 : (j % (k * n : ℕ)).toNat % n = (j % n).toNat :=
    by
    have e : (((j % (k * n : ℕ)).toNat % n : ℕ) : ℤ) = ((j % n).toNat : ℤ) :=
      by
      rw [Int.natCast_emod, SatConf.toNat_mod_cast (Nat.mul_pos hk hn),
        SatConf.toNat_mod_cast hn]
      exact Int.emod_emod_of_dvd j (by push_cast; exact dvd_mul_left _ _)
    exact_mod_cast e
  rw [lab, ← h1]; exact (IsPeriodicPt.iterate_mod_apply h _).symm

/--
**`RecordWire.PortraitAngles`** from [Mil00b]: `θ_j = 2^j θ₀`, for one angle `θ₀` of a ray that
lands at the vertex. These rays form one cycle, of length `k nm`
-/
theorem portraitAngles {Φ : ℂ → ℂ} {Y : ℂ → ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} (hP : ParabolicFact)
    (hU : CuspUniformization) (hGB : GaussBonnet) (N : Mil00b Φ R) (N' : Mil00bOrbit Φ R)
    (hR : Pseudo.Rays R)
    (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = Crossing.rayG (fun w => Y w c) θ t) :
    PortraitAngles Y := by
  intro κ εF ψp ψ nm k ξ V D hκ
  obtain ⟨εA, CA, hA⟩ := lemma_A_6 hU hGB
  obtain ⟨z, a, t, t', -, Q, -, hL⟩ := core_wake hP hA N N' hκ.1 D
  obtain ⟨s, s1, -, s3, -⟩ := N.rotation Q
  have hk : 0 < k := by have := D.two_le; omega
  have hnm := D.nm_pos
  have hn : 0 < k * nm := Nat.mul_pos hk hnm
  have h0 : Pseudo.Lands R (ψ 1) (s 0) z := (s3 _ (s1 0 hk).1 (s1 0 hk).2).2 ⟨0, hk, rfl⟩
  obtain ⟨⟨m, hm⟩, -⟩ := N.period Q 0 (s 0) h0
  refine
    ⟨fun j => 2 ^ (j % (k * nm : ℕ)).toNat * s 0, fun j => ⟨0, ?_⟩, fun j => ?_,
      fun j μ hμ => ?_⟩
  · simp only [Int.add_emod_right, Int.cast_zero, add_zero]
  · have hlt := SatConf.toNat_mod_lt hn j
    simp only [SatConf.toNat_succ hn]
    set r := (j % (k * nm : ℕ)).toNat
    rcases Nat.lt_or_ge (r + 1) (k * nm) with h | h
    · exact ⟨0, by rw [Nat.mod_eq_of_lt h, pow_succ]; push_cast; ring⟩
    · have e : r + 1 = k * nm := by omega
      refine ⟨m, ?_⟩
      rw [e, Nat.mod_self, pow_zero, one_mul, ← hm, ← mul_assoc, ← pow_succ', e,
        mul_comm k nm]
  · have hc := core_mem_M hA D hμ
    have hμ' : μ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hμ
    have h1 : Pseudo.Lands R (ψ μ) (s 0) (V μ) := (hL μ hμ' 0 _).2 h0
    have h2 := h1.image hR hc (j % (k * nm : ℕ)).toNat
    rw [lab_mod hnm hk (core_fix D hμ')] at h2
    have h3 : Tendsto (fun d : ℝ => (2 : ℝ) ^ (-d)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2
        ⟨(tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp tendsto_neg_atTop_atBot,
          Eventually.of_forall fun d => Real.rpow_pos_of_pos two_pos _⟩
    refine (Tendsto.comp h2 h3).congr fun d => ?_
    simp only [Function.comp]
    rw [hRY _ hc _ _ (Real.rpow_pos_of_pos two_pos _)]; rfl

/--
**`SatFam.PortraitFacts`** from [Mil00b]: `wake` is Corollary 9.2 (`Mil00b.orbit`), `rays` is
Lemma 2.7 and Remark 6.4 at the root (`Mil00b.rotation`), carried to the center by `Mil00bOrbit`,
and `portrait` is `portraitAngles`
-/
theorem portraitFacts {Φ : ℂ → ℂ} {Y : ℂ → ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} (hP : ParabolicFact)
    (hU : CuspUniformization) (hGB : GaussBonnet) (N : Mil00b Φ R) (N' : Mil00bOrbit Φ R)
    (hR : Pseudo.Rays R) (hY : Boe Y)
    (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = Crossing.rayG (fun w => Y w c) θ t) :
    SatFam.PortraitFacts
    where
  wake {κ εF ψp ψ nm k ξ V} D
    hκ := by
    obtain ⟨z, a, Q, -⟩ := satPar_of_core hκ.1 D
    obtain ⟨t, t', Ch⟩ := N.arc Q
    obtain ⟨mm, h, -⟩ := N.orbit hκ D Q Ch
    exact ⟨mm, _, h⟩
  rays {κ εF ψp ψ nm k ξ V} D
    hκ := by
    obtain ⟨εA, CA, hA⟩ := lemma_A_6 hU hGB
    obtain ⟨z, a, t, t', hξ, Q, -, hL⟩ := core_wake hP hA N N' hκ.1 D
    have hk : 0 < k := by have := D.two_le; omega
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hc : ψ 0 ∈ M := core_mem_M hA D (by simp)
    refine
      ⟨fun w => Y w (ψ 0), fun ν hν =>
        ⟨ArmWire.boe_boettcher hY (Gr_eq_zero hc), fun i => ?_⟩⟩
    obtain ⟨s, s1, s2, s3, s4⟩ :=
      N.rotation (z := (f (ψ 1))^[(i % nm).toNat] z)
        ⟨isCycle_shift Q.cyc _, Q.cop, Q.lt, Q.two_le⟩
    refine exists_th (a₀ := a) hk ?_ s1 s2 s4 fun j hj => ?_
    · have h1 : Chart.e ((ν : ℝ) / k) = Chart.e ((a : ℝ) / k) := by
        rw [← hξ, hν, Chart.e]; push_cast; rfl
      obtain ⟨n, hn⟩ := e_eq h1
      refine ⟨n, ?_⟩
      have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      have : (ν : ℝ) - a = k * n := by field_simp at hn; linarith
      exact_mod_cast this
    · have h1 :=
        (hL 0 h0 (i % nm).toNat (s j)).2 ((s3 _ (s1 j hj).1 (s1 j hj).2).2 ⟨j, hj, rfl⟩)
      refine Tendsto.congr' ?_ h1
      filter_upwards [self_mem_nhdsWithin] with t ht using hRY _ hc _ _ ht
  portrait {κ εF ψp ψ nm k ξ V} D
    hκ := by
    obtain ⟨εA, CA, hA⟩ := lemma_A_6 hU hGB
    obtain ⟨θ, hθ⟩ := portraitAngles hP hU hGB N N' hR hRY D hκ
    exact
      ⟨hθ.portrait hY (D.chart.diff.mono (ball_subset_ball (by linarith [hκ.1])))
          fun μ hμ => core_mem_M hA D hμ⟩

end MLC.Lit
