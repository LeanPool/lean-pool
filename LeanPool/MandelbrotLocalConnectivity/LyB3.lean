/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LyB2

/-! # Boundary parameters, II: mating with nearby parameters, facts for one map

Paper proof: `notes-review/Lyubich99-plan.md`, section 3, P6. For a homeomorphism `E` as in `Dt`
and the map `G = E ∘ f_y' ∘ E⁻¹`:
* `gm_crit`: `0` is a critical point; `kf_gm`: the filled Julia set of `G`; `gm_gl`: the class of
  `G`;
* `pole`, `bc_inf`: the conformal conjugacy at infinity;
* `lev`: the images of small levels of the potential converge into any neighborhood of the limit. -/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace MLC.Ly
open MLC.HC MLC.TnE MLC.Gehr MLC.BersR MLC.Mr MLC.Str MLC.Lit NoWanderingDomains
open MLC.FinOrb (Gr)

variable {y y' : ℂ} {K : ℝ}

lemma fj_conn (hy : y ∈ M) : IsConnected (FJ y) := by
  have h4 : (0 : ℂ) ∈ FJ y := hy
  refine ⟨⟨0, h4⟩, ?_⟩
  rw [FJ_eq] at h4 ⊢; exact McL.K_conn h4

/-- `0` is a critical point of the conjugate map -/
lemma gm_crit {E : ℂ ≃ₜ ℂ} (h0 : E 0 = 0) (hG : AnalyticAt ℂ (Gm y' E) 0) :
    deriv (Gm y' E) 0 = 0 := by
  by_contra hd
  have h1 := hG.hasStrictDerivAt.eventually_left_inverse hd
  have h2 : Tendsto E (𝓝 0) (𝓝 0) := by simpa [h0] using E.continuous.tendsto 0
  have h3 : Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℂ)).tendsto 0
  have h4 : ∀ᶠ z : ℂ in 𝓝 0, z = 0 :=
    by
    filter_upwards [h2.eventually h1, (h2.comp h3).eventually h1] with z a1 a2
    have e : Gm y' E (E z) = Gm y' E (E (-z)) := by
      simp only [Gm, E.symm_apply_apply, f, neg_sq]
    simp only [Function.comp] at a2
    rw [← e, a1] at a2
    have := E.injective a2
    exact self_eq_neg.1 this
  obtain ⟨z, hz, hz0⟩ :=
    ((h4.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ))).exists
  exact hz0 hz

lemma gm_iter (E : ℂ ≃ₜ ℂ) (n : ℕ) (w : ℂ) :
    (Gm y' E)^[n] (E w) = E ((f y')^[n] w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih];
    simp only [Gm, E.symm_apply_apply]

/-- **the filled Julia set of the conjugate map** -/
lemma kf_gm {E : ℂ ≃ₜ ℂ} {S : Set ℂ} (hS : Bornology.IsBounded S) (h : E '' FJ y' ⊆ S) :
    Kf (Gm y' E) S = E '' FJ y' :=
  by
  have hinv : ∀ n : ℕ, ∀ w ∈ FJ y', (f y')^[n] w ∈ FJ y' := fun n => by
    induction n with
    | zero => exact fun w hw => hw
    | succ n ih =>
      exact fun w hw => by rw [Function.iterate_succ_apply]; exact ih _ (fj_iff.2 hw)
  ext z; constructor
  · intro hz
    refine ⟨E.symm z, ?_, E.apply_symm_apply z⟩
    have h1 : IsCompact (E.symm '' closure S) :=
      hS.isCompact_closure.image E.symm.continuous
    refine h1.isBounded.subset ?_
    rintro _ ⟨n, rfl⟩
    refine ⟨(Gm y' E)^[n] z, subset_closure (hz n), ?_⟩
    dsimp only
    rw [show (Gm y' E)^[n] z = (Gm y' E)^[n] (E (E.symm z)) by rw [E.apply_symm_apply],
      gm_iter, E.symm_apply_apply]
  · rintro ⟨w, hw, rfl⟩ n
    rw [gm_iter]; exact h (mem_image_of_mem E (hinv n w hw))

/-- **the class of the conjugate map** -/
lemma gm_gl {H E : ℂ ≃ₜ ℂ} {S P : Set ℂ} (hE : Dt y y' H E K) (hQ : QL (Gm y' E) S P)
    (h : E '' FJ y' ⊆ S) : Gl (Gm y' E) S y' E.symm S :=
  by
  have hS : Bornology.IsBounded S := hQ.2.1.isBounded.subset subset_closure
  have hk := kf_gm hS h
  refine
    ⟨⟨K, symm_geometric hE.qc⟩, hQ.isOpen, by rw [hk]; exact h, Subset.rfl, fun z _ => by
      rw [Gm, E.symm_apply_apply], ?_, by rw [Homeomorph.symm_apply_eq, hE.zero], ?_⟩
  · rw [hk, image_image]; simp only [E.symm_apply_apply, image_id']
  · have h1 : ∀ᵐ w, w ∈ FJ y' → ∃ d, HasDerivAt E.symm d (E w) :=
      by
      filter_upwards [hE.hol, ae_det hE.qc] with w b1 b2 hw
      have b3 := hol_of_dz b2.1 (b1 hw)
      exact
        ⟨_,
          HasDerivAt.of_local_left_inverse E.symm.continuous.continuousAt
            (by rw [E.symm_apply_apply]; exact b3.hasDerivAt) (deriv_ne b3 b2.2)
            (Eventually.of_forall E.apply_symm_apply)⟩
    filter_upwards [ae_symm hE.qc h1] with z hz hzK
    rw [hk] at hzK
    obtain ⟨w, hw, rfl⟩ := hzK
    rw [E.symm_apply_apply] at hz
    exact (hz hw).choose_spec.differentiableAt

lemma gm_cls {H E : ℂ ≃ₜ ℂ} {S P : Set ℂ} (hy' : y' ∈ M) (hE : Dt y y' H E K)
    (hQ : QL (Gm y' E) S P) (h : E '' FJ y' ⊆ S) : Cls y' (Gm y' E) S :=
  by
  have hk := kf_gm (hQ.2.1.isBounded.subset subset_closure) h
  have h0 : (0 : ℂ) ∈ FJ y' := hy'
  refine ⟨?_, ?_, (gm_gl hE hQ h).hyb hQ⟩
  · rw [hk]
    exact ⟨0, h0, hE.zero⟩
  · rw [hk]
    exact (fj_conn hy').image _ E.continuous.continuousOn

/-! ## at infinity -/

/-- a univalent map near infinity has a simple pole there -/
lemma pole {I : ℂ → ℂ} {C : Set ℂ} (hC : IsCompact C) (hd : DifferentiableOn ℂ I Cᶜ)
    (hi : InjOn I Cᶜ) (ht : Tendsto I (cocompact ℂ) (cocompact ℂ)) :
    ∃ a, Tendsto (fun z => I z / z) (cocompact ℂ) (𝓝 a) :=
  by
  have hCo : IsOpen Cᶜ := hC.isClosed.isOpen_compl
  have t1 : Tendsto (fun z : ℂ => z⁻¹) (𝓝[≠] 0) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact]; exact tendsto_inv₀_nhdsNE_zero
  have t2 : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]; exact tendsto_inv₀_cobounded
  have hne : ∀ᶠ z in cocompact ℂ, z ∈ Cᶜ ∧ I z ≠ 0 :=
    Filter.Eventually.and hC.compl_mem_cocompact
      (ht.eventually (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact)
  set J : ℂ → ℂ := Function.update (fun ζ => (I ζ⁻¹)⁻¹) 0 0 with hJ
  have hJ0 : J 0 = 0 := by rw [hJ, Function.update_self]
  have hJn : ∀ {ζ}, ζ ≠ 0 → J ζ = (I ζ⁻¹)⁻¹ := fun h => by rw [hJ, Function.update_of_ne h]
  have hev := t1.eventually hne
  have hJc : ContinuousAt J 0 :=
    by
    rw [continuousAt_iff_punctured_nhds, hJ0]
    refine (t2.comp (ht.comp t1)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ζ hζ using (hJn hζ).symm
  have hJa : AnalyticAt ℂ J 0 :=
    by
    refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hJc
    filter_upwards [hev, self_mem_nhdsWithin] with ζ h1 (hζ : ζ ≠ 0)
    have h2 : DifferentiableAt ℂ (fun ζ => (I ζ⁻¹)⁻¹) ζ :=
      (DifferentiableAt.comp (g := I) ζ (hd.differentiableAt (hCo.mem_nhds h1.1))
            (differentiableAt_inv hζ)).inv
        h1.2
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hζ] with u hu using hJn hu
  obtain ⟨r, hr, hB⟩ :=
    Metric.mem_nhds_iff.1 (hJa.eventually_analyticAt.and (eventually_nhdsWithin_iff.1 hev))
  have hinj : InjOn J (ball 0 r) := fun a ha b hb e =>
    by
    have key : ∀ {c}, c ∈ ball (0 : ℂ) r → c ≠ 0 → J c ≠ 0 := fun {c} hc hc0 => by
      rw [hJn hc0]; exact inv_ne_zero ((hB hc).2 hc0).2
    by_cases ha0 : a = 0
    · by_contra hne
      exact key hb (fun h => hne (by rw [ha0, h])) (by rw [← e, ha0, hJ0])
    · by_cases hb0 : b = 0
      · exact absurd (by rw [e, hb0, hJ0]) (key ha ha0)
      · rw [hJn ha0, hJn hb0] at e
        exact inv_injective (hi ((hB ha).2 ha0).1 ((hB hb).2 hb0).1 (inv_injective e))
  have hJ' : deriv J 0 ≠ 0 :=
    Koebe.deriv_ne_zero_of_injOn isOpen_ball
      (fun z hz => (hB hz).1.differentiableAt.differentiableWithinAt) hinj
      (mem_ball_self hr)
  have h5 := (hasDerivAt_iff_tendsto_slope.1 hJa.differentiableAt.hasDerivAt).inv₀ hJ'
  have t3 : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝[≠] 0) :=
    by
    refine tendsto_nhdsWithin_iff.2 ⟨t2, ?_⟩
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z
      hz using inv_ne_zero hz
  refine ⟨_, (h5.comp t3).congr' ?_⟩
  filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact, hne] with z hz
    h1
  have hz : z ≠ 0 := hz
  have h2 := h1.2
  simp only [Function.comp]
  rw [slope_def_field, hJ0, hJn (inv_ne_zero hz), inv_inv, sub_zero, sub_zero, inv_div]
  field_simp

lemma bc_inf (hy : y ∈ M) (hy' : y' ∈ M) : Tendsto (Bc y y') (cocompact ℂ) (cocompact ℂ) := by
  refine (hasBasis_cocompact.tendsto_right_iff).2 fun C hC => ?_
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn (Delay.Gr_continuous y').continuousOn
  have h1 := (Btt.level_bdd y B).isCompact_closure.compl_mem_cocompact
  filter_upwards [h1, (RootActual.Kf_compact y).compl_mem_cocompact] with z a1 a2 hz
  refine a1 (subset_closure ?_)
  have := hB _ hz
  rw [bc_gr hy hy' a2] at this
  exact (le_abs_self _).trans this

/-! ## levels -/

lemma lev_bdd : ∃ R : ℝ, ∀ c ∈ M, ∀ w, Gr c w ≤ 1 → w ∈ closedBall (0 : ℂ) R :=
  by
  refine
    ⟨Real.exp (1 + Real.log 3), fun c hc w hw =>
      mem_closedBall_zero_iff.2
        ((CoverFacts.norm_le_exp_Lp w).trans
          (Real.exp_le_exp.2
            ((CoverFacts.Lp_le c w).trans
              (add_le_add hw (Real.log_le_log (by positivity) ?_)))))⟩
  linarith [Btt.M_bdd hc]

/-- **the images of small levels converge** -/
lemma lev {E' : ℕ → ℂ ≃ₜ ℂ} {E : ℂ ≃ₜ ℂ} {p : ℕ → ℂ} {Q : Set ℂ} {δ : ℝ}
    (hpM : ∀ n, p n ∈ M) (hp : Tendsto p atTop (𝓝 y)) (h : ∀ z, Jt (fun n => E' n) E z)
    (hQ : IsOpen Q) (hδ : δ ≤ 1) (hE : ∀ w, Gr y w ≤ δ → E w ∈ Q) :
    ∀ᶠ n in atTop, ∀ w, Gr (p n) w ≤ δ → E' n w ∈ Q :=
  by
  obtain ⟨R, hR⟩ := lev_bdd
  have h1 :=
    tube (l := atTop) (isCompact_closedBall (0 : ℂ) R) (P := fun n w =>
      Gr (p n) w ≤ δ → E' n w ∈ Q) fun w _ =>
      by
      by_cases hw : Gr y w ≤ δ
      · have h2 : Tendsto (fun u : ℕ × ℂ => E' u.1 u.2) (atTop ×ˢ 𝓝 w) (𝓝 (E w)) := h w
        filter_upwards [h2.eventually (hQ.mem_nhds (hE w hw))] with u hu _ using hu
      · have h0 : IsOpen {x : ℂ × ℂ | δ < Gr x.1 x.2} :=
          isOpen_lt continuous_const LitRen.Gr_joint
        have h2 : Tendsto (fun u : ℕ × ℂ => (p u.1, u.2)) (atTop ×ˢ 𝓝 w) (𝓝 (y, w)) :=
          (hp.comp tendsto_fst).prodMk_nhds tendsto_snd
        filter_upwards [h2.eventually
            (h0.mem_nhds
              (show (y, w) ∈ {x : ℂ × ℂ | δ < Gr x.1 x.2} from not_le.1 hw))] with
          u hu hu'
        exact absurd hu' (not_le.2 hu)
  filter_upwards [h1] with n hn w hw using hn w (hR _ (hpM n) w (hw.trans hδ)) hw

end MLC.Ly
