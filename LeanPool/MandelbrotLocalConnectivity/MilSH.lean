/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.MilSG
public import LeanPool.MandelbrotLocalConnectivity.MilSE
public import LeanPool.MandelbrotLocalConnectivity.QchA
public import LeanPool.MandelbrotLocalConnectivity.MilSC
public import LeanPool.MandelbrotLocalConnectivity.MilSD

/-!
# The root of a hyperbolic component determines the component

* `no_drop`: near a parabolic point of multiplier `1` for `f^D`, a fixed point of `f^(Dm)` is a
  fixed point of `f^D`;
* `prim_local`: near a primitive parabolic parameter the parameter is a function of the
  multiplier, from the transversality `Trv.transverse`;
* `cluster_cyc`, `root_period`: a cluster value `r` of a multiplier chart at `1` has a parabolic
  cycle, and `p q` is the period of the chart;
* `root_unique`: **two charts of one period with a common cluster value at `1` are equal**
  ([Mil00b, Lemma 6.3 and Theorem 6.5]).
-/

public section

open Set Filter Topology Metric

namespace MLC.MilS
open MLC.FinOrb MLC.ParamFacts MLC.Quad MLC.SatRoot MLC.DynR

variable {c z r y : ℂ} {p d D m : ℕ}

theorem no_drop (hD : (f r)^[D] y = y) (hd : deriv (f r)^[D] y = 1) (hm : 0 < m) :
    ∀ᶠ x : ℂ × ℂ in 𝓝 (r, y), (f x.1)^[D * m] x.2 = x.2 → (f x.1)^[D] x.2 = x.2 :=
  by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  let F : ℂ × ℂ → ℂ := fun x => (f x.1)^[D] x.2 - x.2
  have hF : AnalyticAt ℂ F (r, y) := (iter_an D (r, y)).sub analyticAt_snd
  have hL := hF.hasStrictFDerivAt
  have hL1 : fderiv ℂ F (r, y) (0, 1) = 0 :=
    by
    have := snd_deriv hL.hasFDerivAt ((iter_hd D r y).sub (hasDerivAt_id y))
    rw [this, hd, sub_self]
  have hb :
    ∀ᶠ q : (ℂ × ℂ) × (ℂ × ℂ) in 𝓝 ((r, y), (r, y)),
      q.1.1 = q.2.1 → ‖F q.1 - F q.2‖ ≤ 1 / (3 * m) * ‖q.1.2 - q.2.2‖ :=
    by
    filter_upwards [hL.isLittleO.def (show (0 : ℝ) < 1 / (3 * m) by positivity)] with q h3 e
    have h4 : q.1 - q.2 = (q.1.2 - q.2.2) • ((0, 1) : ℂ × ℂ) := by ext <;> simp [e]
    have h5 : ‖((0, 1) : ℂ × ℂ)‖ = 1 := by simp [Prod.norm_def]
    rwa [h4, map_smul, hL1, smul_zero, sub_zero, norm_smul, h5, mul_one] at h3
  have hc :
    ∀ i ∈ Finset.range m,
      ∀ᶠ x : ℂ × ℂ in 𝓝 (r, y),
        ‖F (x.1, (f x.1)^[D * i] x.2) - F x‖ ≤ 1 / (3 * m) * ‖(f x.1)^[D * i] x.2 - x.2‖ :=
    fun i _ =>
    by
    have h1 : ContinuousAt (fun x : ℂ × ℂ => ((x.1, (f x.1)^[D * i] x.2), x)) (r, y) :=
      (continuousAt_fst.prodMk (iter_an (D * i) (r, y)).continuousAt).prodMk continuousAt_id
    have h2 : ((r, (f r)^[D * i] y), (r, y)) = ((r, y), (r, y)) := by
      rw [Function.iterate_mul, Function.iterate_fixed hD]
    have h3 :
      Tendsto (fun x : ℂ × ℂ => ((x.1, (f x.1)^[D * i] x.2), x)) (𝓝 (r, y))
        (𝓝 ((r, y), (r, y))) :=
      by rw [← h2]; exact h1.tendsto
    exact (h3.eventually hb).mono fun x hx => hx rfl
  filter_upwards [(Filter.eventually_all_finset _).2 hc] with x hx hfix
  set S := ‖F x‖ with hS
  have key : ∀ i ≤ m, ‖(f x.1)^[D * i] x.2 - x.2 - i * F x‖ ≤ i / 2 * S := fun i => by
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hx i (Finset.mem_range.2 (by omega))
      have him : (i : ℝ) ≤ m := by exact_mod_cast (by omega : i ≤ m)
      have hS0 : 0 ≤ S := norm_nonneg _
      have h3 : ‖(f x.1)^[D * i] x.2 - x.2‖ ≤ 3 / 2 * m * S :=
        by
        have h4 := norm_add_le ((f x.1)^[D * i] x.2 - x.2 - i * F x) (i * F x)
        rw [sub_add_cancel, norm_mul, Complex.norm_natCast] at h4
        nlinarith [mul_le_mul_of_nonneg_right him hS0]
      have h4 : ‖F (x.1, (f x.1)^[D * i] x.2) - F x‖ ≤ 1 / 2 * S :=
        by
        refine h2.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_)
        field_simp
      have e :
        (f x.1)^[D * (i + 1)] x.2 - x.2 - (i + 1 : ℕ) * F x =
          ((f x.1)^[D * i] x.2 - x.2 - i * F x) + (F (x.1, (f x.1)^[D * i] x.2) - F x) :=
        by
        have :
          (f x.1)^[D * (i + 1)] x.2 = F (x.1, (f x.1)^[D * i] x.2) + (f x.1)^[D * i] x.2 :=
          by
          simp only [F]
          rw [mul_add, mul_one, add_comm (D * i), Function.iterate_add_apply]; ring
        rw [this]; push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      push_cast; linarith
  have h1 := key m le_rfl
  rw [hfix, sub_self, zero_sub, norm_neg, norm_mul, Complex.norm_natCast] at h1
  have h2 : S = 0 := le_antisymm (by by_contra h; push Not at h; nlinarith) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 h2)

/-- a periodic point is bounded -/
lemma per_bdd (hd : 0 < d) (h : (f c)^[d] z = z) : ‖z‖ ≤ 2 + ‖c‖ :=
  AMap.isBounded_of_iter hd (R := ‖z‖) fun j => by rw [Function.iterate_fixed h]

theorem cluster_cyc [NeZero d] (hRM : Ident.RiemannMapping) {ψ : ℂ → ℂ} (h : MultChart d ψ)
    (hr : MapClusterPt r (𝓝[ball (0 : ℂ) 1] 1) ψ) :
    ∃ (y : ℂ) (U : Ultrafilter ℂ) (ζ : ℂ → ℂ),
      (U : Filter ℂ) ≤ 𝓝[ball (0 : ℂ) 1] 1 ∧
        Tendsto ψ U (𝓝 r) ∧
          Tendsto ζ U (𝓝 y) ∧
            (∀ l ∈ ball (0 : ℂ) 1, IsCycle (ψ l) d (ζ l) l) ∧
              (f r)^[d] y = y ∧ deriv (f r)^[d] y = 1 :=
  by
  have hd : 0 < d := NeZero.pos d
  obtain ⟨U, hU, hUr⟩ := mapClusterPt_iff_ultrafilter.1 hr
  choose! ζ hζ using fun l (hl : l ∈ ball (0 : ℂ) 1) => multChart_cycle h hl
  have hU1 : ∀ᶠ l in (U : Filter ℂ), l ∈ ball (0 : ℂ) 1 := hU self_mem_nhdsWithin
  have hb : ∀ᶠ l in (U : Filter ℂ), ζ l ∈ closedBall (0 : ℂ) 4 :=
    hU1.mono fun l hl => by
      have h1 := hζ l hl
      have h2 := Btt.M_bdd (mem_M_of_attr hRM h1 (mem_ball_zero_iff.1 hl))
      have := per_bdd hd h1.fix
      rw [mem_closedBall_zero_iff]; linarith
  obtain ⟨y, -, hy⟩ :=
    (isCompact_closedBall (0 : ℂ) 4).ultrafilter_le_nhds (U.map ζ) (le_principal_iff.2 hb)
  have hy : Tendsto ζ U (𝓝 y) := hy
  have hx : Tendsto (fun l => (ψ l, ζ l)) U (𝓝 (r, y)) := hUr.prodMk_nhds hy
  have hid : Tendsto (fun l : ℂ => l) U (𝓝 1) := hU.trans nhdsWithin_le_nhds
  refine ⟨y, U, ζ, hU, hUr, hy, hζ, ?_, ?_⟩
  · exact
      tendsto_nhds_unique
        (((iter_an d (r, y)).continuousAt.tendsto.comp hx).congr'
          (hU1.mono fun l hl => (hζ l hl).fix))
        hy
  · have h1 :=
      ((RootP.ms_an d (r, y)).continuousAt.tendsto.comp hx).congr' (f₂ := fun l => l - 1)
        (hU1.mono fun l hl => by simp only [Function.comp, RootP.Ms]; rw [(hζ l hl).mult])
    have h2 := tendsto_nhds_unique h1 (hid.sub_const 1)
    rw [RootP.Ms, sub_self, sub_eq_zero] at h2; exact h2

/-- **The period of the chart is the period of its root.** -/
theorem root_period [NeZero d] (hRM : Ident.RiemannMapping) {ψ : ℂ → ℂ} (h : MultChart d ψ)
    (hr : MapClusterPt r (𝓝[ball (0 : ℂ) 1] 1) ψ) :
    ∃ p q y l, IsCycle r p y l ∧ 0 < q ∧ IsPrimitiveRoot l q ∧ d = p * q :=
  by
  have hd : 0 < d := NeZero.pos d
  obtain ⟨y, U, ζ, hU, hUr, hy, hζ, h1, h2⟩ := cluster_cyc hRM h hr
  obtain ⟨p, q, l, C, hq, hl⟩ := cyc_of_one hd h1 h2
  refine ⟨p, q, y, l, C, hq, hl, ?_⟩
  obtain ⟨j, hj⟩ : p ∣ d := by rw [← C.per]; exact Function.IsPeriodicPt.minimalPeriod_dvd h1
  have h3 := h2
  rw [hj, RootP.mult_pow C.fix, C.mult] at h3
  obtain ⟨m, hm⟩ := hl.dvd_of_pow_eq_one _ h3
  have e : d = p * q * m := by rw [hj, hm, mul_assoc]
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at e; omega
  obtain ⟨h4, h5⟩ := mult_one C hl
  have h6 := (hUr.prodMk_nhds hy).eventually (no_drop h4 h5 hm0)
  obtain ⟨x, h7, h8⟩ :=
    (h6.and (hU self_mem_nhdsWithin : ∀ᶠ l in (U : Filter ℂ), l ∈ ball (0 : ℂ) 1)).exists
  have h9 := hζ x h8
  have h10 := h7 (by rw [← e]; exact h9.fix)
  have h11 : d ∣ p * q := by
    rw [← h9.per]
    exact Function.IsPeriodicPt.minimalPeriod_dvd h10
  exact Nat.dvd_antisymm h11 ⟨m, e⟩

/-- **The parameter as a function of the multiplier**, near a primitive parabolic parameter
-/
theorem prim_local (hF : RootMap.Flower) (C : IsCycle r p y 1) :
    ∃ (κ : ℂ → ℂ) (ρ : ℝ),
      0 < ρ ∧
        (∀ l ∈ ball (1 : ℂ) ρ, DifferentiableAt ℂ κ l ∧ ∃ z, IsCycle (κ l) p z l) ∧
          ∀ᶠ x : ℂ × ℂ in 𝓝 (r, y), ∀ l, IsCycle x.1 p x.2 l → κ l = x.1 :=
  by
  obtain ⟨a, ha, hO⟩ :=
    hF.leauFatou.nondeg C.pos one_pos C.per IsPrimitiveRoot.one
      (C.hasDerivAt one_ne_zero (C.mem 0))
  simp only [mul_one, one_add_one_eq_two] at hO
  have hd2 := RootP.ms_deriv (RootP.coeff_q one_pos hO)
  obtain ⟨e, he, hde⟩ := Trv.transverse C
  let G : ℂ × ℂ → ℂ × ℂ := fun x => ((f x.1)^[p] x.2 - x.2, RootP.Ms p x)
  have a1 : AnalyticAt ℂ (fun x : ℂ × ℂ => (f x.1)^[p] x.2 - x.2) (r, y) :=
    (iter_an p (r, y)).sub analyticAt_snd
  have a2 := RootP.ms_an p (r, y)
  have hGa : ContDiffAt ℂ ⊤ G (r, y) := a1.contDiffAt.prodMk a2.contDiffAt
  set L := fderiv ℂ (fun x : ℂ × ℂ => (f x.1)^[p] x.2 - x.2) (r, y) with hL
  set L' := fderiv ℂ (RootP.Ms p) (r, y) with hL'
  have b1 : HasFDerivAt (fun x : ℂ × ℂ => (f x.1)^[p] x.2 - x.2) L (r, y) :=
    a1.differentiableAt.hasFDerivAt
  have b2 : HasFDerivAt (RootP.Ms p) L' (r, y) := a2.differentiableAt.hasFDerivAt
  have c1 : L (0, 1) = 0 := by
    rw [snd_deriv b1 ((iter_hd p r y).sub (hasDerivAt_id y)), C.mult, sub_self]
  have c2 : L' (0, 1) = 2 * a := snd_deriv b2 hd2
  have c3 : L (1, 0) = e :=
    by
    have h1 := (b1.comp r (hasFDerivAt_prodMk_left r y)).hasDerivAt
    have h2 : HasDerivAt (fun x => (f x)^[p] y - y) e r := hde.sub_const y
    have := h1.unique h2
    simpa using this
  have hinj : Function.Injective (L.prod L') :=
    by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, v⟩ h
    have e1 : ((u, v) : ℂ × ℂ) = u • ((1, 0) : ℂ × ℂ) + v • ((0, 1) : ℂ × ℂ) := by
      ext <;> simp
    have h1 : L (u, v) = 0 := congrArg Prod.fst h
    have h2 : L' (u, v) = 0 := congrArg Prod.snd h
    rw [e1, map_add, map_smul, map_smul, c1, c3, smul_zero, add_zero, smul_eq_mul] at h1
    have hu : u = 0 := (mul_eq_zero.1 h1).resolve_right he
    rw [e1, hu, zero_smul, zero_add, map_smul, c2, smul_eq_mul] at h2
    rw [hu, (mul_eq_zero.1 h2).resolve_right (mul_ne_zero two_ne_zero ha)]; rfl
  let E : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
    (LinearEquiv.ofInjectiveEndo (L.prod L' : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ))
        hinj).toContinuousLinearEquiv
  have hE : (E : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) = L.prod L' := by ext <;> rfl
  have hG : HasFDerivAt G (E : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (r, y) := by rw [hE]; exact b1.prodMk b2
  set g := hGa.localInverse hG (by simp) with hg
  have hG0 : G (r, y) = (0, 0) := by
    simp only [G, RootP.Ms]
    rw [C.fix, C.mult, sub_self, sub_self]
  have g0 : g (0, 0) = (r, y) := by rw [← hG0]; exact hGa.localInverse_apply_image hG (by simp)
  have gan : AnalyticAt ℂ g (0, 0) := by
    rw [← hG0]
    exact (hGa.to_localInverse hG (by simp)).analyticAt
  have hs := hGa.hasStrictFDerivAt hG (by simp)
  have r1 : ∀ᶠ q in 𝓝 ((0, 0) : ℂ × ℂ), G (g q) = q := by
    rw [← hG0]
    exact hs.eventually_right_inverse
  have r2 : ∀ᶠ x in 𝓝 (r, y), g (G x) = x := hs.eventually_left_inverse
  have hgt : Tendsto g (𝓝 (0, 0)) (𝓝 (r, y)) := by
    have hg := gan.continuousAt.tendsto
    rwa [g0] at hg
  have hline : Tendsto (fun l : ℂ => ((0 : ℂ), l - 1)) (𝓝 1) (𝓝 (0, 0)) :=
    by
    have : Continuous fun l : ℂ => ((0 : ℂ), l - 1) := by fun_prop
    have := this.tendsto 1; rwa [sub_self] at this
  have h1 :=
    hline.eventually
      (gan.eventually_analyticAt.and (r1.and (hgt.eventually (per_near C.per C.pos))))
  obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨fun l => (g (0, l - 1)).1, ρ, hρ, fun l hl => ?_, ?_⟩
  · obtain ⟨k1, k2, k3⟩ := h2 l hl
    refine ⟨?_, (g (0, l - 1)).2, C.pos, k3 (sub_eq_zero.1 (congrArg Prod.fst k2)), ?_⟩
    · have : DifferentiableAt ℂ (fun l : ℂ => ((0 : ℂ), l - 1)) l := by fun_prop
      exact differentiableAt_fst.comp l (k1.differentiableAt.comp l this)
    · have : RootP.Ms p (g (0, l - 1)) = l - 1 := congrArg Prod.snd k2
      exact sub_left_injective this
  · filter_upwards [r2] with x hx l hl
    have : G x = (0, l - 1) := by simp only [G, RootP.Ms]; rw [hl.fix, hl.mult, sub_self]
    rw [this] at hx
    exact congrArg Prod.fst hx

/-- **The root determines the component.** -/
theorem root_unique [NeZero d] (hRM : Ident.RiemannMapping) (hF : RootMap.Flower)
    (hU : Cusp.Uniformization) (hS : Near.Schottky) {ψ₁ ψ₂ : ℂ → ℂ} (h1 : MultChart d ψ₁)
    (h2 : MultChart d ψ₂) (hr1 : MapClusterPt r (𝓝[ball (0 : ℂ) 1] 1) ψ₁)
    (hr2 : MapClusterPt r (𝓝[ball (0 : ℂ) 1] 1) ψ₂) : EqOn ψ₁ ψ₂ (ball 0 1) :=
  by
  obtain ⟨p, q, y, l, C, hq, hl, rfl⟩ := root_period hRM h1 hr1
  rcases (by omega : q = 1 ∨ 2 ≤ q) with rfl | hq2
  · have hl1 : l = 1 := by have := hl.pow_eq_one; rwa [pow_one] at this
    subst hl1
    have : NeZero p := ⟨C.pos.ne'⟩
    simp only [mul_one] at h1 h2
    obtain ⟨κ, ρ, hρ, k1, k2⟩ := prim_local hF C
    set L := ball (0 : ℂ) 1 ∩ ball 1 ρ
    have hLo : IsOpen L := isOpen_ball.inter isOpen_ball
    have hLc : IsPreconnected L :=
      ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have key :
      ∀ ψ : ℂ → ℂ,
        MultChart p ψ → MapClusterPt r (𝓝[ball (0 : ℂ) 1] 1) ψ → EqOn ψ κ L ∧ L.Nonempty :=
      fun ψ h hr =>
      by
      obtain ⟨y', U, ζ, hU, hUr, hy, hζ, h3, h4⟩ := cluster_cyc hRM h hr
      obtain ⟨i, hi⟩ :=
        RootMap.oneCycle hF r y' 1 p 1
          ⟨C.pos, by
            obtain ⟨p', q', l', C', hq', hl'⟩ := cyc_of_one C.pos h3 h4
            obtain ⟨j, hj⟩ :=
              RootMap.oneCycle hF r y 1 p 1 C one_pos IsPrimitiveRoot.one y' p C.pos h3
                (by rw [h4, norm_one])
            rw [hj]; exact (SatRoot.isCycle_shift C j).per, h4⟩
          one_pos IsPrimitiveRoot.one y p C.pos C.fix (by rw [C.mult, norm_one])
      have h5 : Tendsto (fun l => (ψ l, (f (ψ l))^[i] (ζ l))) U (𝓝 (r, y)) :=
        by
        rw [hi]
        exact
          hUr.prodMk_nhds
            ((iter_an i (r, y')).continuousAt.tendsto.comp (hUr.prodMk_nhds hy))
      have hin : ∀ᶠ l in (U : Filter ℂ), l ∈ L :=
        Filter.Eventually.and
          (hU self_mem_nhdsWithin : ∀ᶠ l in (U : Filter ℂ), l ∈ ball (0 : ℂ) 1)
          ((hU.trans nhdsWithin_le_nhds) (ball_mem_nhds 1 hρ))
      obtain ⟨x, h6, h7⟩ := ((h5.eventually k2).and hin).exists
      exact
        ⟨charts_agree hLo hLc inter_subset_left (h.diff.mono inter_subset_left)
            (fun l hl => (k1 l hl.2).1.differentiableWithinAt)
            (fun l hl => ⟨ζ l, hζ l hl.1⟩) (fun l hl => (k1 l hl.2).2) h7
            (h6 x (SatRoot.isCycle_shift (hζ x h7.1) i)).symm,
          x, h7⟩
    obtain ⟨e1, x, hx⟩ := key ψ₁ h1 (by simpa using hr1)
    obtain ⟨e2, -⟩ := key ψ₂ h2 (by simpa using hr2)
    have a1 := h1.diff.analyticOnNhd isOpen_ball
    have a2 := h2.diff.analyticOnNhd isOpen_ball
    exact
      a1.eqOn_of_preconnected_of_eventuallyEq a2 (convex_ball _ _).isPreconnected hx.1
        (by filter_upwards [hLo.mem_nhds hx] with w hw using (e1 hw).trans (e2 hw).symm)
  · obtain ⟨Ψ, e1, hΨ, hdΨ, hG⟩ :=
      exists_sheet hU hS Qch.charts C (hl.norm'_eq_one hq.ne') (hl.ne_one (by omega))
    refine
        (exists_attached hF.leauFatou Qch.charts hq2 hl hΨ hdΨ hG).2 _ _ ⟨h1, ?_⟩
          ⟨h2, ?_⟩ <;>
      rwa [e1]

end MLC.MilS
