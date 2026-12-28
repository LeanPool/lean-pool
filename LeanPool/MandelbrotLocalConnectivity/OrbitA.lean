/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LitD
public import LeanPool.MandelbrotLocalConnectivity.OneCycle
public import LeanPool.MandelbrotLocalConnectivity.TopBase

/-!
# The multiplier of the orbit over the wake: `Mil00b.orbit` is proved

The field `orbit` of `ParamFacts.Mil00b` combines [Mil00b, Corollary 9.2] with an identification
of charts. Here it is PROVED from the statements that are in Milnor's words: `Mil00bOrbit` (the
repelling orbit over the wake) and the
fields `land`, `inside` of `Mil00b`; also used are the exterior map of `M`, the flower theorem
(through `RootMap.oneCycle`) and the Douady-Hubbard charts. `Mil00bL` is `Mil00b` without `orbit`.

The function `mm` is
* in the wake `W`: the multiplier of the repelling orbit `x c` of `Mil00bOrbit`;
* in the parent component `ψp(𝔻)`: the inverse of the chart `ψp`;
* elsewhere: the multiplier `M c` of the continuation `γ c` of the parabolic cycle at the root `ψ
  1`.

Near the root all three are `M`:
* `exists_root`: `ψp` is the inverse of `M` near the root, by `SatCore.V_chart` and the identity
  theorem;
* `mult_eq`: a periodic point that tends to the parabolic cycle has the multiplier `M`; this gives
  the claim in the wake;
* `parent_near`: every non-repelling cycle near the root has multiplier `M`, since a parabolic
  polynomial has no second non-repelling cycle; with `parent_cycle` (`ψp μ` has a cycle of
  multiplier `μ` for all `μ ∈ 𝔻`) this gives the claim in the parent.
The parent does not meet the wake (`parent_disjoint`): it is connected and does not meet the rays
or the root, so otherwise it would lie in the wake, but near the root `M` has modulus `< 1` in the
parent and `> 1` in the wake.
-/

@[expose] public section

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Orbit
open MLC.Vertex MLC.AMap MLC.FinOrb MLC.SatRoot MLC.SatAll MLC.ParamFacts MLC.SibRay
  MLC.Pseudo MLC.Fib
open MLC.Crossing (rayG cut ExtMap)

/--
**Statements of [Mil00b]** (Milnor, *Periodic orbits, externals rays and the Mandelbrot set*,
arXiv math/9905169), for satellite portraits: `ParamFacts.Mil00b` without its field `orbit`, which
is proved (`Mil00bL.full`).
ALL FIELDS ARE PROVED where used (`MilS.mil00bL`), one for each cited statement; the comments are
those of `Mil00b`.
-/
structure Mil00bL (Φ : ℂ → ℂ) (R : ℂ → ℝ → ℝ → ℂ) : Prop where
  /--
  Theorem 1.4, Lemma 2.6; `0 < t₋ < t₊ < 1` is stated before Theorem 1.2 and in the remark after
  Lemma 2.6
  -/
  arc : ∀ {c z p q a}, SatPar c p q z a → ∃ t t', CharArc R c z t t'
  /-- Lemma 2.3(3), Definition 2.12; Section 4, the lines before Theorem 4.1 -/
  period :
    ∀ {c z p q a},
      SatPar c p q z a →
        ∀ j θ,
          Lands R c θ ((f c)^[j] z) →
            (∃ m : ℤ, 2 ^ (p * q) * θ = θ + m) ∧
              ∀ k, 0 < k → k < p * q → ∀ m : ℤ, 2 ^ k * θ ≠ θ + m
  /-- Lemma 2.7, satellite case, and Definition 2.12 with Remark 6.4 -/
  rotation :
    ∀ {c z p q a},
      SatPar c p q z a →
        ∃ s : ℕ → ℝ,
          (∀ j < q, 0 ≤ s j ∧ s j < 1) ∧
            (∀ i j, i < j → j < q → s i < s j) ∧
              (∀ θ, 0 ≤ θ → θ < 1 → (Lands R c θ z ↔ ∃ j < q, θ = s j)) ∧
                ∀ j < q, ∃ m : ℤ, 2 ^ p * s j = s ((j + a) % q) + m
  /-- Theorem 1.2 -/
  land :
    ∀ {c z p q a t t'}, SatPar c p q z a → CharArc R c z t t' → PLands Φ t c ∧ PLands Φ t' c
  /-- Remark 9.4; here for the angles that are periodic or preperiodic under doubling -/
  only :
    ∀ {c z p q a t t'},
      SatPar c p q z a →
        CharArc R c z t t' →
          ∀ x : ℝ,
            (∃ l n : ℕ, 0 < n ∧ ∃ m : ℤ, 2 ^ (l + n) * x = 2 ^ l * x + m) →
              PLands Φ x c → ∃ m : ℤ, x = t + m ∨ x = t' + m
  /-- the definitions after Theorem 1.2 -/
  outside :
    ∀ {c z p q a t t'},
      SatPar c p q z a →
        CharArc R c z t t' → ∀ x ∈ Ioo t' (t + 1), ∀ G : ℝ, 0 < G → rayG Φ x G ∉ WP Φ t t' c
  /-- Lemma 6.1 -/
  inside :
    ∀ {c z p q a t t'} [NeZero (p * q)],
      SatPar c p q z a →
        CharArc R c z t t' → ∀ ψ, Attached p q c ψ → ψ '' ball 0 1 ⊆ WP Φ t t' c
  /-- Corollary 9.3 for the zero portrait -/
  limb : IsPreconnected (M \ {1 / 4})
  /-- Lemma 6.3 -/
  boundary : RootBoundary

variable {κ εF : ℝ} {ψp ψ : ℂ → ℂ} {nm k : ℕ} {ξ : ℂ} {V : ℂ → ℂ}

/--
a fixed point of `f^n` that tends to a point of the cycle of `ζ` has the multiplier of the
continuation `γ` of `ζ`
-/
lemma mult_eq {ι : Type*} {l : Filter ι} {c w : ι → ℂ} {c₀ ζ : ℂ} {n : ℕ} {γ : ℂ → ℂ}
    (hζ : IsCycle c₀ n ζ ξ) (hξ : ξ ≠ 1) (hγ : ContinuousAt γ c₀) (hγ0 : γ c₀ = ζ)
    (hcyc : ∀ᶠ c in 𝓝 c₀, IsCycle c n (γ c) (m n c (γ c))) (hc : Tendsto c l (𝓝 c₀)) {j : ℕ}
    (hw : Tendsto w l (𝓝 ((f c₀)^[j] ζ))) (hf : ∀ᶠ i in l, (f (c i))^[n] (w i) = w i) :
    ∀ᶠ i in l, m n (c i) (w i) = m n (c i) (γ (c i)) :=
  by
  have hj := isCycle_shift hζ j
  have hd : HasDerivAt (f c₀)^[n] ξ ((f c₀)^[j] ζ) := by
    have := (((FinOrb.differentiable_f c₀).iterate n) ((f c₀)^[j] ζ)).hasDerivAt;
    rwa [hj.mult] at this
  obtain ⟨δ, -, -, -, h4⟩ := exists_cont hj.fix hd hξ
  have h1 : Tendsto (fun i => γ (c i)) l (𝓝 ζ) := by
    have := hγ.tendsto; rw [hγ0] at this; exact this.comp hc
  filter_upwards [(hc.prodMk_nhds hw).eventually h4,
    (hc.prodMk_nhds (lim_iter hc h1 j)).eventually h4, hf, hc.eventually hcyc] with i a1 a2
    a3 a4
  have h5 := isCycle_shift a4 j
  have h6 : w i = (f (c i))^[j] (γ (c i)) := (a1 a3).trans (a2 h5.fix).symm
  rw [h6]; exact h5.mult

/--
**the root**: the parabolic cycle of the root continues holomorphically, and the chart of the
parent is the inverse of its multiplier near `ξ`
-/
theorem exists_root (hκ : 0 < κ) (D : SatCore κ εF ψp ψ nm k ξ V) :
    ∃ (ζ : ℂ) (γ : ℂ → ℂ),
      IsCycle (ψ 1) nm ζ ξ ∧
        AnalyticAt ℂ γ (ψ 1) ∧
          γ (ψ 1) = ζ ∧
            (∀ᶠ c in 𝓝 (ψ 1), IsCycle c nm (γ c) (m nm c (γ c)) ∧ ψp (m nm c (γ c)) = c) ∧
              ∀ᶠ ν in 𝓝 ξ, IsCycle (ψp ν) nm (γ (ψp ν)) ν :=
  by
  have h1b := Lit.nebot1
  have hψ1 := Lit.core_lim hκ D
  have hξn : ‖ξ‖ = 1 := D.prim.norm'_eq_one (by have := D.two_le; omega)
  have hξ : ξ ≠ 1 := D.prim.ne_one (by have := D.two_le; omega)
  have hpa : AnalyticAt ℂ ψp ξ :=
    D.parent.diff.analyticAt
      (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff, hξn]; linarith))
        -- a cluster point of the vertices
  have hbd : ∀ᶠ μ in 𝓝[ball (0 : ℂ) 1] 1, V μ ∈ closedBall (0 : ℂ) (2 + ‖ψ 1‖) :=
    by
    filter_upwards [self_mem_nhdsWithin,
      hψ1.norm.eventually (gt_mem_nhds (lt_add_one _))] with μ h1 h2
    rw [mem_closedBall_zero_iff]; linarith [per_bound D.nm_pos (Lit.core_fix D h1)]
  obtain ⟨ζ, -, hζ⟩ :=
    (isCompact_closedBall (0 : ℂ) _).exists_mapClusterPt_of_frequently hbd.frequently
  obtain ⟨U, hU1, hVU⟩ := mapClusterPt_iff_ultrafilter.1 hζ
  have hψU := hψ1.mono_left hU1
  have hball : ∀ᶠ μ in (U : Filter ℂ), μ ∈ ball (0 : ℂ) 1 := hU1 self_mem_nhdsWithin
  have hfix : (f (ψ 1))^[nm] ζ = ζ :=
    by
    refine tendsto_nhds_unique (lim_iter hψU hVU nm) (hVU.congr' ?_)
    filter_upwards [hball] with μ hμ using (Lit.core_fix D hμ).symm
  have hmul : m nm (ψ 1) ζ = ξ :=
    tendsto_nhds_unique (lim_mult hψU hVU nm) (D.V_lim.mono_left hU1)
  have hd : HasDerivAt (f (ψ 1))^[nm] ξ ζ :=
    by
    have := (((FinOrb.differentiable_f (ψ 1)).iterate nm) ζ).hasDerivAt
    rwa [show deriv (f (ψ 1))^[nm] ζ = ξ from hmul] at this
  obtain ⟨γ, γ1, γ2, γ3, γ4⟩ := exists_cont hfix hd hξ
  have hVγ : ∀ᶠ μ in (U : Filter ℂ), V μ = γ (ψ μ) := by
    filter_upwards [(hψU.prodMk_nhds hVU).eventually γ4, hball] with μ h1 h2 using
      h1
        (Lit.core_fix D h2)
          -- the cycle over `ψp`
  have hroot := D.root
  have w1 : AnalyticAt ℂ (fun ν => γ (ψp ν)) ξ :=
    AnalyticAt.comp (g := γ) (f := ψp) (by rw [← hroot]; exact γ1) hpa
  have w2 : ∀ᶠ ν in 𝓝 ξ, (f (ψp ν))^[nm] (γ (ψp ν)) = γ (ψp ν) :=
    hpa.continuousAt.eventually (by rw [← hroot]; exact γ3)
  have w3 : Tendsto (fun μ => m nm (ψ μ) (V μ)) U (𝓝[≠] ξ) :=
    by
    refine tendsto_nhdsWithin_iff.2 ⟨D.V_lim.mono_left hU1, ?_⟩
    filter_upwards [hU1 D.V_chart, hball,
      hU1 (nhdsWithin_le_nhds (ball_mem_nhds (1 : ℂ) hκ))] with μ h1 h2 h3 h4
    rw [mem_singleton_iff.1 h4, ← hroot] at h1
    have h5 := D.chart.inj_circle 1 (by simp) (mem_ball_self hκ) h3 h1
    rw [← h5, mem_ball_zero_iff, norm_one] at h2; exact lt_irrefl _ h2
  have w4 : ∃ᶠ ν in 𝓝[≠] ξ, IsCycle (ψp ν) nm (γ (ψp ν)) ν :=
    by
    refine w3.frequently (Eventually.frequently ?_)
    filter_upwards [hU1 D.V_chart, hball, hVγ] with μ h1 h2 h3
    rw [h1, ← h3]
    exact ⟨D.nm_pos, D.V_branch.per μ h2, rfl⟩
  have w5 := eventually_nhdsWithin_iff.1 (ev_cycle hpa w1 w2 w4)
  have hper : minimalPeriod (f (ψ 1)) ζ = nm := by
    -- the period does not drop: a point of smaller period continues with that period
    set d := minimalPeriod (f (ψ 1)) ζ with hd0
    have hdvd : d ∣ nm := IsPeriodicPt.minimalPeriod_dvd hfix
    obtain ⟨e, he⟩ := hdvd
    have hfixd : (f (ψ 1))^[d] ζ = ζ := iterate_minimalPeriod
    have hdd := (((FinOrb.differentiable_f (ψ 1)).iterate d) ζ).hasDerivAt
    have hlam : deriv (f (ψ 1))^[d] ζ ≠ 1 := fun h =>
      hξ
        (by
          have h2 := HasDerivAt.iterate ζ hdd hfixd e
          rw [← iterate_mul, ← he, h, one_pow] at h2
          exact hd.unique h2)
    obtain ⟨δ, δ1, δ2, δ3, -⟩ := exists_cont hfixd hdd hlam
    have hpair : Tendsto (fun μ => (ψ μ, δ (ψ μ))) U (𝓝 (ψ 1, ζ)) :=
      hψU.prodMk_nhds
        (by have := δ1.continuousAt.tendsto; rw [δ2] at this; exact this.comp hψU)
    obtain ⟨μ, e1, e2, e3, e4⟩ :=
      (hVγ.and ((hpair.eventually γ4).and ((hψU.eventually δ3).and hball))).exists
    have h5 : V μ = δ (ψ μ) := e1.trans (e2 (by
      change (f (ψ μ))^[nm] (δ (ψ μ)) = δ (ψ μ); rw [he, iterate_mul];
              exact iterate_fixed e3 _)).symm
    have h6 : nm ∣ d := by
      rw [← D.V_branch.per μ e4]
      exact IsPeriodicPt.minimalPeriod_dvd (by rw [h5]; exact e3)
    exact Nat.dvd_antisymm ⟨e, he⟩ h6
  have hcζ : IsCycle (ψ 1) nm ζ ξ := ⟨D.nm_pos, hper, hmul⟩
  have w6 : ∀ᶠ ν in 𝓝 ξ, IsCycle (ψp ν) nm (γ (ψp ν)) ν :=
    by
    filter_upwards [w5] with ν h
    by_cases h0 : ν = ξ
    · rw [h0, ← hroot, γ2]; exact hcζ
    · exact h h0
  refine ⟨ζ, γ, hcζ, γ1, γ2, ?_, w6⟩
  have hop : map ψp (𝓝 ξ) = 𝓝 (ψ 1) := by
    rw [hroot]; exact hpa.hasStrictDerivAt.map_nhds_eq (dψp_ne hκ D)
  rw [← hop, eventually_map]
  filter_upwards [w6] with ν h
  have h1 : m nm (ψp ν) (γ (ψp ν)) = ν := h.mult
  rw [h1]; exact ⟨h, rfl⟩

/--
**the chart of the parent is the inverse of the multiplier** of the attracting cycle, on the whole
disk: it agrees near `ξ` with a Douady-Hubbard chart
-/
theorem parent_cycle (hDH : Quad.Charts) (hκ : 0 < κ) (D : SatCore κ εF ψp ψ nm k ξ V)
    {γ : ℂ → ℂ} (h : ∀ᶠ ν in 𝓝 ξ, IsCycle (ψp ν) nm (γ (ψp ν)) ν) :
    ∀ μ ∈ ball (0 : ℂ) 1, ∃ z, IsCycle (ψp μ) nm z μ :=
  by
  have hξn : ‖ξ‖ = 1 := D.prim.norm'_eq_one (by have := D.two_le; omega)
  have : NeZero nm := ⟨D.nm_pos.ne'⟩
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 h
  have hcl : ξ ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, hξn]
  obtain ⟨a, ha1, ha2⟩ := mem_closure_iff.1 hcl (ball ξ ρ) isOpen_ball (mem_ball_self hρ)
  obtain ⟨B, -, hB, -⟩ := cycle_of_isCycle (hb a ha1)
  obtain ⟨χ, c1, c2⟩ := hDH nm (ψp a) B (by rw [hB]; exact mem_ball_zero_iff.1 ha2)
  rw [hB] at c2
  have hpd : DifferentiableOn ℂ ψp (ball 0 1) :=
    D.parent.diff.mono (ball_subset_ball (by linarith))
  have hLo : IsOpen (ball ξ ρ ∩ ball (0 : ℂ) 1) := isOpen_ball.inter isOpen_ball
  have e1 : EqOn χ ψp (ball ξ ρ ∩ ball 0 1) :=
    charts_agree hLo ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      inter_subset_right (c1.diff.mono inter_subset_right) (hpd.mono inter_subset_right)
      (fun l hl => multChart_cycle c1 hl.2) (fun l hl => ⟨_, hb l hl.1⟩) ⟨ha1, ha2⟩ c2
  have e2 : EqOn χ ψp (ball 0 1) :=
    (c1.diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (hpd.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected ha2
      (by filter_upwards [hLo.mem_nhds ⟨ha1, ha2⟩] with l hl using e1 hl)
  intro μ hμ
  rw [← e2 hμ]; exact multChart_cycle c1 hμ

/--
near the root, the parameter `ψp μ` of the parent has `μ` as the multiplier of the continued
cycle, also if `μ` is not known to be near `ξ`: a parabolic polynomial has only one non-repelling
cycle
-/
theorem parent_near (hO : RootMap.OneCycle) (D : SatCore κ εF ψp ψ nm k ξ V) {ζ : ℂ}
    {γ : ℂ → ℂ} (hζ : IsCycle (ψ 1) nm ζ ξ) (hγ : ContinuousAt γ (ψ 1)) (hγ0 : γ (ψ 1) = ζ)
    (hcyc : ∀ᶠ c in 𝓝 (ψ 1), IsCycle c nm (γ c) (m nm c (γ c)))
    (hP : ∀ μ ∈ ball (0 : ℂ) 1, ∃ z, IsCycle (ψp μ) nm z μ) :
    ∀ᶠ c in 𝓝 (ψ 1), ∀ μ ∈ ball (0 : ℂ) 1, ψp μ = c → μ = m nm c (γ c) :=
  by
  by_contra hcon
  have hk : 0 < k := by have := D.two_le; omega
  have hξ : ξ ≠ 1 := D.prim.ne_one (by have := D.two_le; omega)
  set l := 𝓝 (ψ 1) ⊓ 𝓟 {c | ¬∀ μ ∈ ball (0 : ℂ) 1, ψp μ = c → μ = m nm c (γ c)} with hl
  have hlN : l.NeBot := by rw [hl, ← frequently_mem_iff_neBot]; exact not_eventually.1 hcon
  have hch :
    ∀ c,
      ∃ w μ : ℂ,
        (¬∀ μ ∈ ball (0 : ℂ) 1, ψp μ = c → μ = m nm c (γ c)) →
          ‖μ‖ < 1 ∧ IsCycle c nm w μ ∧ μ ≠ m nm c (γ c) :=
    fun c => by
    by_cases h : ∀ μ ∈ ball (0 : ℂ) 1, ψp μ = c → μ = m nm c (γ c)
    · exact ⟨0, 0, fun h' => absurd h h'⟩
    · push Not at h
      obtain ⟨μ, h1, h2, h3⟩ := h
      obtain ⟨w, hw⟩ := hP μ h1
      exact ⟨w, μ, fun _ => ⟨mem_ball_zero_iff.1 h1, h2 ▸ hw, h3⟩⟩
  choose w μ hwμ using hch
  have hbad : ∀ᶠ c in l, ‖μ c‖ < 1 ∧ IsCycle c nm (w c) (μ c) ∧ μ c ≠ m nm c (γ c) := by
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with c hc using hwμ c hc
  have hid : Tendsto (fun c : ℂ => c) l (𝓝 (ψ 1)) := inf_le_left
  have hbd : ∀ᶠ c in l, w c ∈ closedBall (0 : ℂ) (2 + ‖ψ 1‖) :=
    by
    filter_upwards [hbad, hid.norm.eventually (gt_mem_nhds (lt_add_one _))] with c h1 h2
    rw [mem_closedBall_zero_iff]; linarith [per_bound D.nm_pos h1.2.1.fix]
  obtain ⟨ζ', -, hζ'⟩ :=
    (isCompact_closedBall (0 : ℂ) _).exists_mapClusterPt_of_frequently hbd.frequently
  obtain ⟨U, hU, hwU⟩ := mapClusterPt_iff_ultrafilter.1 hζ'
  have hcU : Tendsto (fun c : ℂ => c) U (𝓝 (ψ 1)) := hid.mono_left hU
  have hbU :
    ∀ᶠ c in (U : Filter ℂ), ‖μ c‖ < 1 ∧ IsCycle c nm (w c) (μ c) ∧ μ c ≠ m nm c (γ c) :=
    hU hbad
  have hfix : (f (ψ 1))^[nm] ζ' = ζ' :=
    by
    refine tendsto_nhds_unique (lim_iter hcU hwU nm) (hwU.congr' ?_)
    filter_upwards [hbU] with c hc using hc.2.1.fix.symm
  have hle : ‖deriv (f (ψ 1))^[nm] ζ'‖ ≤ 1 :=
    by
    refine le_of_tendsto (lim_mult hcU hwU nm).norm ?_
    filter_upwards [hbU] with c hc
    rw [show m nm c (w c) = μ c from hc.2.1.mult]; exact hc.1.le
  obtain ⟨j, hj⟩ := hO (ψ 1) ζ ξ nm k hζ hk D.prim ζ' nm D.nm_pos hfix hle
  rw [hj] at hwU
  obtain ⟨c, h1, h2⟩ :=
    ((mult_eq hζ hξ hγ hγ0 hcyc hcU hwU (hbU.mono fun c hc => hc.2.1.fix)).and hbU).exists
  exact h2.2.2 (h2.2.1.mult.symm.trans h1)

/-- the multiplier of the orbit over the wake is that of the continued cycle, near the root
-/
theorem wake_near (hO : RootMap.OneCycle) (D : SatCore κ εF ψp ψ nm k ξ V) {ζ : ℂ}
    {γ : ℂ → ℂ} (hζ : IsCycle (ψ 1) nm ζ ξ) (hγ : ContinuousAt γ (ψ 1)) (hγ0 : γ (ψ 1) = ζ)
    (hcyc : ∀ᶠ c in 𝓝 (ψ 1), IsCycle c nm (γ c) (m nm c (γ c))) {q a : ℕ} {z : ℂ}
    (Q : SatPar (ψ 1) nm q z a) {W : Set ℂ} {x : ℂ → ℂ} {i : ℕ}
    (hlim : Tendsto x (𝓝[W] (ψ 1)) (𝓝 ((f (ψ 1))^[i] z)))
    (hfix : ∀ c ∈ W, (f c)^[nm] (x c) = x c) :
    ∀ᶠ c in 𝓝[W] (ψ 1), m nm c (x c) = m nm c (γ c) :=
  by
  have hξ : ξ ≠ 1 := D.prim.ne_one (by have := D.two_le; omega)
  have h1 := isCycle_shift Q.cyc i
  obtain ⟨j, hj⟩ :=
    hO (ψ 1) ζ ξ nm k hζ (by have := D.two_le; omega) D.prim _ nm D.nm_pos h1.fix
      (by rw [h1.mult, Chart.norm_e])
  rw [hj] at hlim
  exact
    mult_eq hζ hξ hγ hγ0 hcyc (tendsto_id.mono_left nhdsWithin_le_nhds) hlim
      (by filter_upwards [self_mem_nhdsWithin] with c hc using hfix c hc)

/--
**the parent component does not meet the wake.** `L` is the pair of rays with the root, `W` a
component of its complement
-/
theorem parent_disjoint (hκ : 0 < κ) (D : SatCore κ εF ψp ψ nm k ξ V) {γ : ℂ → ℂ}
    (hν : ∀ᶠ ν in 𝓝 ξ, IsCycle (ψp ν) nm (γ (ψp ν)) ν) {L : Set ℂ} {b : ℂ}
    (hL : ∀ μ ∈ ball (0 : ℂ) 1, ψp μ ∉ L)
    (hrep : ∀ᶠ c in 𝓝[connectedComponentIn Lᶜ b] (ψ 1), 1 < ‖m nm c (γ c)‖) :
    ∀ μ ∈ ball (0 : ℂ) 1, ψp μ ∉ connectedComponentIn Lᶜ b :=
  by
  intro μ hμ hc
  have hξn : ‖ξ‖ = 1 := D.prim.norm'_eq_one (by have := D.two_le; omega)
  have hpd : DifferentiableOn ℂ ψp (ball 0 (1 + κ)) := D.parent.diff
  have hsub : ψp '' ball 0 1 ⊆ connectedComponentIn Lᶜ b :=
    by
    rw [connectedComponentIn_eq hc]
    refine
      ((convex_ball _ _).isPreconnected.image _
            (hpd.continuousOn.mono
              (ball_subset_ball (by linarith)))).subset_connectedComponentIn
        ⟨μ, hμ, rfl⟩ ?_
    rintro _ ⟨ν, h, rfl⟩; exact hL ν h
  have hne : (𝓝[ball (0 : ℂ) 1] ξ).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero,
      mem_closedBall_zero_iff, hξn]
  have hca : ContinuousAt ψp ξ :=
    (hpd.differentiableAt
        (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff, hξn]; linarith))).continuousAt
  have ht : Tendsto ψp (𝓝[ball 0 1] ξ) (𝓝[connectedComponentIn Lᶜ b] (ψ 1)) :=
    by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [D.root]; exact hca.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ν h using hsub ⟨ν, h, rfl⟩
  have hν' := hν.filter_mono (nhdsWithin_le_nhds (s := ball (0 : ℂ) 1))
  obtain ⟨ν, h1, h2, h3⟩ := ((ht.eventually hrep).and (hν'.and self_mem_nhdsWithin)).exists
  rw [show m nm (ψp ν) (γ (ψp ν)) = ν from h2.mult] at h1
  exact absurd (mem_ball_zero_iff.1 h3) (not_lt.2 h1.le)

/-- **[Mil00b, Corollary 9.2], with the charts**: the field `orbit` of `ParamFacts.Mil00b`, proved
-/
theorem orbit {Φ : ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} (E : BaseFacts) (hΦ : ExtMap Φ) (N : Mil00bL Φ R)
    (N' : Mil00bOrbit Φ R) (hκ : 0 < κ) (D : SatCore κ εF ψp ψ nm k ξ V) {z : ℂ} {a : ℕ} {t t' : ℝ}
    (Q : SatPar (ψ 1) nm k z a) (Ch : CharArc R (ψ 1) z t t') : ∃ mm, Wake ψp ψ mm (WP Φ t t' (ψ
        1)) ∧ DifferentiableOn ℂ mm (WP Φ t t' (ψ 1)) := by
  classical
  have hO := RootMap.oneCycle E.flower
  obtain ⟨εA, CA, hA⟩ := lemma_A_6 E.sat.unif' E.sat.gaussBonnet
  have hk : 0 < k := by have := D.two_le; omega
  have hnz : NeZero (nm * k) := ⟨(Nat.mul_pos D.nm_pos hk).ne'⟩
  obtain ⟨l1, l2⟩ := N.land Q Ch
  have hWo : IsOpen (WP Φ t t' (ψ 1)) := (Crossing.isClosed_cut hΦ l1
      l2).isOpen_compl.connectedComponentIn
  have hsub : ψ '' ball 0 1 ⊆ WP Φ t t' (ψ 1) := by
    refine N.inside Q Ch ψ ⟨multChart_of (D.chart.diff.mono (ball_subset_ball (by linarith)))
        D.chart.inj fun l hl => ?_, (Lit.core_lim hκ D).mapClusterPt⟩
    obtain ⟨w, h1, h2⟩ := D.cyc l (mem_ball_zero_iff.1 hl)
    rw [mul_comm k nm] at h1 h2
    exact ⟨w, Nat.pos_of_ne_zero hnz.out, h1, h2⟩
  obtain ⟨x, x1, ⟨i, x2⟩, x3⟩ := N' Q Ch
  set W := WP Φ t t' (ψ 1) with hW
  have xf : ∀ c ∈ W, (f c)^[nm] (x c) = x c :=
    fun c hc => by obtain ⟨m, h1, -⟩ := (x3 c hc).1; exact h1.fix
  have xr : ∀ c ∈ W, 1 < ‖m nm c (x c)‖ := fun c hc => by
    obtain ⟨m', h1, h2⟩ := (x3 c hc).1; rw [show m nm c (x c) = m' from h1.mult]; exact h2
  obtain ⟨ζ, γ, hζ, γ1, γ2, γ3, γ4⟩ := exists_root hκ D
  have hcyc := γ3.mono fun c hc => hc.1
  have hP := parent_cycle E.charts hκ D γ4
  have n1 := parent_near hO D hζ γ1.continuousAt γ2 hcyc hP
  have n2 := wake_near hO D hζ γ1.continuousAt γ2 hcyc Q x2 xf
  -- the parent does not meet the rays or the root
  have hL : ∀ μ ∈ ball (0 : ℂ) 1, ψp μ ∉ cut Φ t t' (ψ 1) := fun μ hμ hc => by
    obtain ⟨w, hw⟩ := hP μ hμ
    have hμ1 := mem_ball_zero_iff.1 hμ
    have hM : ψp μ ∈ M := hw.mem_M hA hμ1
    rcases hc with (⟨s, hs, h⟩ | ⟨s, hs, h⟩) | h
    · exact Crossing.rayG_notMem hΦ _ hs (h ▸ hM)
    · exact Crossing.rayG_notMem hΦ _ hs (h ▸ hM)
    · rw [mem_singleton_iff.1 h] at hw
      obtain ⟨j, hj⟩ := hO (ψ 1) ζ ξ nm k hζ hk D.prim w nm D.nm_pos hw.fix
          (by rw [hw.mult]; exact hμ1.le)
      have h1 := (isCycle_shift hζ j).mult
      rw [← hj, hw.mult] at h1
      rw [h1, D.prim.norm'_eq_one hk.ne'] at hμ1; exact lt_irrefl _ hμ1
  have hdisj : ∀ μ ∈ ball (0 : ℂ) 1, ψp μ ∉ W := parent_disjoint hκ D γ4 hL (by
    change ∀ᶠ c in 𝓝[W] (ψ 1), _
    filter_upwards [n2, self_mem_nhdsWithin] with c h1 h2
    rw [← h1]; exact xr c h2)
  set mm : ℂ → ℂ := fun c => if c ∈ W then m nm c (x c) else if c ∈ ψp '' ball 0 1 then invFunOn
      ψp (ball 0 1) c else m nm c (γ c) with hmm
  have m1 : ∀ c ∈ W, mm c = m nm c (x c) := fun c hc => ite_eq_left hc
  have m2 : ∀ c ∈ ψp '' ball 0 1, mm c ∈ ball (0 : ℂ) 1 ∧ ψp (mm c) = c := fun c hc => by
    have h1 : c ∉ W := by obtain ⟨μ, hμ, rfl⟩ := hc; exact hdisj μ hμ
    have h2 : mm c = invFunOn ψp (ball 0 1) c := by rw [hmm]; simp only [ite_eq_right h1,
        ite_eq_left hc]
    rw [h2]; exact ⟨invFunOn_mem hc, invFunOn_eq hc⟩
  have hMan : AnalyticAt ℂ (fun c => m nm c (γ c)) (ψ 1) :=
    AnalyticAt.comp (g := fun p : ℂ × ℂ => m nm p.1 p.2) (f := fun c => (c, γ c))
        ((contDiff_m nm).contDiffAt.analyticAt) (analyticAt_id.prod γ1)
  have hnear : mm =ᶠ[𝓝 (ψ 1)] fun c => m nm c (γ c) := by
    filter_upwards [n1, eventually_nhdsWithin_iff.1 n2] with c h1 h2
    by_cases h3 : c ∈ W
    · rw [m1 c h3]; exact h2 h3
    · by_cases h4 : c ∈ ψp '' ball 0 1
      · exact h1 _ (m2 c h4).1 (m2 c h4).2
      · rw [hmm]; simp only [ite_eq_right h3, ite_eq_right h4]
  refine ⟨mm, ⟨hMan.congr hnear.symm, fun c hc => ⟨mem_ball_zero_iff.1 (m2 c hc).1, (m2 c hc).2⟩,
      hWo, hsub, fun c hc => by rw [m1 c hc]; exact xr c hc⟩, ?_⟩
  refine DifferentiableOn.congr (f := fun c => m nm c (x c)) (fun c hc => ?_) m1
  exact (((contDiff_m nm).differentiable (by simp)) (c, x c)).comp_differentiableWithinAt (f :=
      fun c => (c, x c)) c (differentiableWithinAt_id.prodMk (x1 c hc))

/-- **`Mil00b` from its fields without `orbit`** -/
theorem Mil00bL.full {Φ : ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} (N : Mil00bL Φ R) (E : BaseFacts)
    (hΦ : ExtMap Φ) (N' : Mil00bOrbit Φ R) : Mil00b Φ R :=
  ⟨N.arc, N.period, N.rotation, N.land, N.only, N.outside, N.inside, fun hκ D Q C =>
    orbit E hΦ N N' hκ.1 D Q C, N.limb, N.boundary⟩

end MLC.Orbit
