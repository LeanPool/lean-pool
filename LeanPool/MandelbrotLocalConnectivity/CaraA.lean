/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Topology.ExtendFrom
public import LeanPool.MandelbrotLocalConnectivity.Contain
public import LeanPool.MandelbrotLocalConnectivity.KahnTreeB

/-!
# Carathéodory's theorem: continuous extension of the exterior Riemann map

`caraExt : KahnTreeB.CaraExt`, without hypotheses. Let `φ` be the Riemann map of the complement of
the locally connected continuum `K`, and `|v| = 1`. By the length-area estimate
(`Contain.length_area`) the
image of some small circular crosscut at `v` is short; it has end points `a`, `b` in `K`
(`arc_ends`), and `a`, `b` lie in a small connected subset `L` of `K` (`small_conn`). Let `p = φ
z`, with `z` inside
the crosscut, be far from `a`. The function `x - p` has a continuous logarithm on `K` (`log_push`:
move `p` to infinity in the complement of `K`), and on a small disk about `a`. The logarithms
differ on `L` by a
constant, so they fit to a logarithm on the union of `K` and the crosscut. So the component of `p`
in the complement of this union is unbounded (`Sides.unbounded_of_log`); but it is in the image of
the bounded
region inside the crosscut (`small_image`).
-/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal

namespace MLC.Cara
open MLC.Annul MLC.Contain

/-! ## 1. Plane topology -/

lemma log_near {K : Set ℂ} {a b : ℂ} (h : ∀ z ∈ K, ‖a - b‖ < ‖z - a‖) {l : ℂ → ℂ}
    (hl : ContinuousOn l K) (he : ∀ z ∈ K, exp (l z) = z - a) :
    ∃ l' : ℂ → ℂ, ContinuousOn l' K ∧ ∀ z ∈ K, exp (l' z) = z - b :=
  by
  have h0 : ∀ z ∈ K, z - a ≠ 0 := fun z hz =>
    norm_pos_iff.1 ((norm_nonneg _).trans_lt (h z hz))
  have h1 : ∀ z ∈ K, 1 + (a - b) / (z - a) ∈ slitPlane := fun z hz =>
    by
    refine mem_slitPlane_of_norm_lt_one ?_
    rw [norm_div, div_lt_one (norm_pos_iff.2 (h0 z hz))]; exact h z hz
  refine
    ⟨fun z => l z + log (1 + (a - b) / (z - a)), hl.add (ContinuousOn.clog ?_ h1),
      fun z hz => ?_⟩
  · have e1 : ContinuousOn (fun z : ℂ => z - a) K := by fun_prop
    have e2 : ContinuousOn (fun z : ℂ => (a - b) / (z - a)) K :=
      ContinuousOn.div (f := fun _ => a - b) (g := fun z => z - a) continuousOn_const e1 h0
    exact
      ContinuousOn.add (f := fun _ => 1) (g := fun z => (a - b) / (z - a))
        continuousOn_const e2
  · rw [exp_add, he z hz, exp_log (slitPlane_ne_zero (h1 z hz))]
    have := h0 z hz
    field_simp; ring

lemma log_far {K : Set ℂ} {b c : ℂ} {R : ℝ} (hK : ∀ z ∈ K, ‖z - c‖ < R) (hb : R ≤ ‖b - c‖) :
    ∃ l : ℂ → ℂ, ContinuousOn l K ∧ ∀ z ∈ K, exp (l z) = z - b :=
  by
  have h2 : ∀ z ∈ K, c - b ≠ 0 ∧ ‖(z - c) / (c - b)‖ < 1 := fun z hz =>
    by
    have h3 : 0 < ‖c - b‖ := by
      rw [norm_sub_rev]
      exact ((norm_nonneg _).trans_lt (hK z hz)).trans_le hb
    refine ⟨norm_pos_iff.1 h3, ?_⟩
    rw [norm_div, div_lt_one h3, norm_sub_rev c b]; exact (hK z hz).trans_le hb
  have h1 : ∀ z ∈ K, 1 + (z - c) / (c - b) ∈ slitPlane := fun z hz =>
    mem_slitPlane_of_norm_lt_one (h2 z hz).2
  refine
    ⟨fun z => log (c - b) + log (1 + (z - c) / (c - b)),
      continuousOn_const.add (ContinuousOn.clog (by fun_prop) h1), fun z hz => ?_⟩
  have := (h2 z hz).1
  rw [exp_add, exp_log this, exp_log (slitPlane_ne_zero (h1 z hz))]
  field_simp; ring

/--
a point that can be moved to infinity outside `K` is not separated from infinity by `K`, in the
form of a logarithm
-/
lemma log_push {K : Set ℂ} (hK : IsCompact K) {c : ℝ → ℂ} (hc : Continuous c)
    (hcK : ∀ t, c t ∉ K) (htop : Tendsto (fun t => ‖c t‖) atTop atTop) :
    ∃ l : ℂ → ℂ, ContinuousOn l K ∧ ∀ z ∈ K, exp (l z) = z - c 0 :=
  by
  rcases K.eq_empty_or_nonempty with rfl | hKn
  · exact ⟨0, continuousOn_empty _, by simp⟩
  let P : ℝ → Prop := fun t => ∃ l : ℂ → ℂ, ContinuousOn l K ∧ ∀ z ∈ K, exp (l z) = z - c t
  have h1 : IsLocallyConstant P :=
    by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    have hd : 0 < infDist (c s) K := (hK.isClosed.notMem_iff_infDist_pos hKn).1 (hcK s)
    have h2 : ∀ᶠ t in 𝓝 s, dist (c t) (c s) < infDist (c s) K / 2 :=
      hc.continuousAt.eventually (ball_mem_nhds _ (half_pos hd))
    filter_upwards [h2] with t ht
    have h3 : ∀ z ∈ K, infDist (c s) K ≤ ‖z - c s‖ := fun z hz => by
      rw [← dist_eq_norm, dist_comm]; exact infDist_le_dist_of_mem hz
    rw [dist_eq_norm] at ht
    refine
      propext
        ⟨fun ⟨l, k1, k2⟩ => log_near (fun z hz => ?_) k1 k2, fun ⟨l, k1, k2⟩ =>
          log_near (fun z hz => ?_) k1 k2⟩
    · have := norm_sub_norm_le (z - c s) (c t - c s)
      rw [sub_sub_sub_cancel_right] at this
      linarith [h3 z hz]
    · rw [norm_sub_rev]; linarith [h3 z hz]
  obtain ⟨R, -, hR⟩ := hK.isBounded.exists_pos_norm_lt
  obtain ⟨t, ht⟩ := (htop.eventually (eventually_ge_atTop R)).exists
  have h2 : P t :=
    log_far (c := 0) (R := R) (fun z hz => by rw [sub_zero]; exact hR z hz)
      (by rwa [sub_zero])
  have h3 := h1.apply_eq_of_preconnectedSpace t 0
  exact h3.mp h2

/-- uniform local connectedness -/
lemma small_conn {K : Set ℂ} (hK : IsCompact K) (hl : LocallyConnectedSpace K) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ η > 0,
      ∀ a ∈ K,
        ∀ b ∈ K,
          ‖b - a‖ < η → ∃ L ⊆ K, IsPreconnected L ∧ a ∈ L ∧ b ∈ L ∧ ∀ z ∈ L, ‖z - a‖ < ρ :=
  by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨η, hη, h⟩ :=
    lebesgue_number_lemma_of_metric (s := (univ : Set K)) isCompact_univ (c := fun x : K =>
      connectedComponentIn (ball x (ρ / 2)) x) (fun x => isOpen_ball.connectedComponentIn)
      fun x _ => mem_iUnion.2 ⟨x, mem_connectedComponentIn (mem_ball_self (half_pos hρ))⟩
  refine ⟨η, hη, fun a ha b hb hab => ?_⟩
  obtain ⟨x, hx⟩ := h ⟨a, ha⟩ (mem_univ _)
  have hxa := hx (mem_ball_self hη)
  have hsub : Subtype.val '' connectedComponentIn (ball x (ρ / 2)) x ⊆ K := by
    rintro _ ⟨y, -, rfl⟩
    exact y.property
  refine ⟨Subtype.val '' connectedComponentIn (ball x (ρ / 2)) x, hsub,
      isPreconnected_connectedComponentIn.image _ continuous_subtypeVal.continuousOn,
      ⟨_, hxa, rfl⟩,
      ⟨⟨b, hb⟩, hx (by rw [mem_ball, Subtype.dist_eq, dist_eq_norm]; exact hab), rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have h1 := mem_ball.1 (connectedComponentIn_subset _ _ hy)
  have h2 := mem_ball.1 (connectedComponentIn_subset _ _ hxa)
  have h3 := dist_triangle_right y ⟨a, ha⟩ x
  rw [Subtype.dist_eq, dist_eq_norm] at h3
  change ‖(y : ℂ) - a‖ ≤ _ at h3
  linarith

/-! ## 2. The end points of a short crosscut -/

lemma Ar_eq {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ A, 0 < A ∧ Ar r = Ioo (-A) A ∧ ‖1 + cp r A‖ ≤ 1 ∧ ‖1 + cp r (-A)‖ ≤ 1 :=
  by
  have h1 : Real.cos (Real.arccos (-(r / 2))) = -(r / 2) :=
    Real.cos_arccos (by linarith) (by linarith)
  have hA0 := Real.arccos_nonneg (-(r / 2))
  have hA1 := Real.arccos_le_pi (-(r / 2))
  set A := Real.arccos (-(r / 2)) with hA
  clear_value A
  have hAp : A < π := lt_of_le_of_ne hA1 fun h => by rw [h, Real.cos_pi] at h1; linarith
  refine ⟨A, lt_of_le_of_ne hA0 fun h => ?_, ?_, not_lt.1 fun h => ?_, not_lt.1 fun h => ?_⟩
  · rw [← h, Real.cos_zero] at h1; linarith
  · ext θ
    have key : |θ| ≤ π → (1 < ‖1 + cp r θ‖ ↔ |θ| < A) := fun h =>
      by
      rw [one_lt_cp hr, ← h1, ← Real.cos_abs θ]
      exact Real.strictAntiOn_cos.lt_iff_gt ⟨hA0, hA1⟩ ⟨abs_nonneg _, h⟩
    constructor
    · rintro ⟨h, h2⟩; exact abs_lt.1 ((key (abs_le.2 ⟨h.1.le, h.2.le⟩)).1 h2)
    · intro h
      have h2 := abs_lt.2 h
      exact ⟨abs_lt.1 (h2.trans hAp), (key (h2.trans hAp).le).2 h2⟩
  · rw [one_lt_cp hr, h1] at h; exact lt_irrefl _ h
  · rw [one_lt_cp hr, Real.cos_neg, h1] at h; exact lt_irrefl _ h

/-- a curve of finite length extends to the ends of the crosscut -/
lemma arc_ends {K : Set ℂ} {φ Θ : ℂ → ℂ} (X : Ext K φ Θ) {v : ℂ} (hv : ‖v‖ = 1)
    {r ε : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hl :
      ∫⁻ θ in Ar r,
          ENNReal.ofReal (r * dn (fun z => φ (v * (1 + z))) (cp r θ)) <
        ENNReal.ofReal ε) :
    ∃ Ψ : ℝ → ℂ,
      Continuous Ψ ∧
        (∀ θ ∈ Ar r, Ψ θ = φ (v * (1 + cp r θ))) ∧
          ∀ B ∈ closure (Ar r), ‖1 + cp r B‖ ≤ 1 → Ψ B ∈ K :=
  by
  set ψ : ℂ → ℂ := fun z => φ (v * (1 + z)) with hψ'
  have hψ : DifferentiableOn ℂ ψ Os := out_diff X hv
  have hO : ∀ θ ∈ Ar r, cp r θ ∈ Os := fun θ hθ => hθ.2
  have hcc : Continuous fun θ : ℝ => cp r θ := by unfold cp; fun_prop
  have hcp : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => cp r θ) (cp r θ * I) θ :=
    fun θ =>
    by
    have h1 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * I) (1 * I) θ :=
      (ofRealCLM.hasDerivAt (x := θ)).mul_const I
    have h2 :=
      (HasDerivAt.comp θ (Complex.hasDerivAt_exp _) h1).const_mul (r : ℂ)
    rw [one_mul, ← mul_assoc] at h2; exact h2
  have hd :
    ∀ θ ∈ Ar r,
      HasDerivAt (fun θ : ℝ => ψ (cp r θ)) (deriv ψ (cp r θ) * (cp r θ * I))
        θ :=
    fun θ hθ =>
    HasDerivAt.comp (h₂ := ψ) θ
      (hψ.differentiableAt (Os_open.mem_nhds (hO θ hθ))).hasDerivAt (hcp θ)
  have hdc :
    ContinuousOn (fun θ : ℝ => deriv ψ (cp r θ) * (cp r θ * I)) (Ar r) :=
    ((hψ.deriv Os_open).continuousOn.comp hcc.continuousOn hO).mul
      (hcc.mul continuous_const).continuousOn
  have hm := (Ar_open r).measurableSet
  have hint :
    IntegrableOn (fun θ : ℝ => deriv ψ (cp r θ) * (cp r θ * I)) (Ar r) :=
    by
    refine ⟨hdc.aestronglyMeasurable hm, ?_⟩
    refine
      lt_of_le_of_lt (le_of_eq (setLIntegral_congr_fun hm fun θ hθ => ?_))
        (hl.trans ENNReal.ofReal_lt_top)
    rw [← ofReal_norm, norm_mul, norm_mul, norm_cp hr.le, norm_I, mul_one, dn,
      ite_eq_left (hO θ hθ), mul_comm]
  have h0 : (0 : ℝ) ∈ Ar r :=
    ⟨⟨by linarith [Real.pi_pos], Real.pi_pos⟩, by
      rw [one_lt_cp hr, Real.cos_zero]; linarith⟩
  set G : ℝ → ℂ :=
    (Ar r).indicator fun θ : ℝ => deriv ψ (cp r θ) * (cp r θ * I) with hG
  have hGi : Integrable G := (integrable_indicator_iff hm).2 hint
  have hcont : Continuous fun θ => ψ (cp r 0) + ∫ t in (0 : ℝ)..θ, G t :=
    continuous_const.add (hGi.continuous_primitive 0)
  have heq :
    ∀ θ ∈ Ar r, ψ (cp r 0) + ∫ t in (0 : ℝ)..θ, G t = φ (v * (1 + cp r θ)) :=
    fun θ hθ =>
    by
    have hsub : uIcc 0 θ ⊆ Ar r := (Ar_conn hr).uIcc_subset h0 hθ
    rw [intervalIntegral.integral_congr (g := fun θ : ℝ =>
        deriv ψ (cp r θ) * (cp r θ * I)) fun t ht =>
        indicator_of_mem (hsub ht) _,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hd t (hsub ht)) (hdc.mono hsub).intervalIntegrable]
    simp [hψ']
  refine ⟨_, hcont, heq, fun B hB hB1 => ?_⟩
  by_contra hK
  have := mem_closure_iff_nhdsWithin_neBot.1 hB
  have h1 :=
    ((X.Θ_cont hK).tendsto.comp (hcont.tendsto B)).mono_left
      (nhdsWithin_le_nhds (s := Ar r))
  have h2 :
    Tendsto (fun θ => v * (1 + cp r θ)) (𝓝[Ar r] B) (𝓝 (v * (1 + cp r B))) :=
    ((by fun_prop : Continuous fun θ => v * (1 + cp r θ)).tendsto B).mono_left
      nhdsWithin_le_nhds
  have h3 :=
    tendsto_nhds_unique
      (h1.congr'
        (by
          filter_upwards [self_mem_nhdsWithin] with θ hθ
          simp only [Function.comp]
          rw [heq θ hθ, X.Θ_φ _ (by rw [mul_one_add_norm hv]; exact hθ.2)]))
      h2
  have h4 := X.Θ_norm _ hK
  rw [h3, mul_one_add_norm hv] at h4; linarith

/-! ## 3. The region inside a short crosscut has a small image -/

theorem small_image {K : Set ℂ} {φ Θ : ℂ → ℂ} (hK : IsCompact K) (X : Ext K φ Θ) (hlc :
    LocallyConnectedSpace K) {v : ℂ} (hv : ‖v‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ a : ℂ, ∃ δ > 0, ∀ z : ℂ, 1 < ‖z‖ → ‖z - v‖ < δ → ‖φ z - a‖ < ρ := by
  obtain ⟨η, hη, hL⟩ := small_conn hK hlc hρ
  obtain ⟨M, hM⟩ := X.bdd 3
  have hd := out_diff X hv
  set ε := min η ρ / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; exact half_pos (lt_min hη hρ)
  have hεη : ε < η := by have := min_le_left η ρ; have := lt_min hη hρ; linarith
  have hερ : ε < ρ := by have := min_le_right η ρ; have := lt_min hη hρ; linarith
  obtain ⟨r, hr, hr1, hl⟩ := length_area hd (out_inj X hv) one_pos (M := M) (fun z hz h => hM _
      (by rw [mul_one_add_norm hv]; exact hz) (by
    rw [mul_one_add_norm hv]
    have := norm_add_le 1 z
    rw [norm_one] at this
    linarith)) hε0
  obtain ⟨Ψ, p1, p2, p3⟩ := arc_ends X hv hr hr1 hl
  obtain ⟨A, hA, hAr, hA1, hA2⟩ := Ar_eq hr hr1
  have hcl : closure (Ar r) = Icc (-A) A := by rw [hAr]; exact closure_Ioo (by linarith)
  have hmA : A ∈ closure (Ar r) := by rw [hcl]; exact ⟨by linarith, le_rfl⟩
  have hmA' : -A ∈ closure (Ar r) := by rw [hcl]; exact ⟨le_rfl, by linarith⟩
  have haK := p3 (-A) hmA' hA2
  have hbK := p3 A hmA hA1
  have hdist : ∀ x ∈ closure (Ar r), ‖Ψ x - Ψ (-A)‖ ≤ ε := fun x hx => by
    have h1 : ∀ p ∈ Ar r ×ˢ Ar r, ‖Ψ p.1 - Ψ p.2‖ ≤ ε :=
      fun p hp => by rw [p2 _ hp.1, p2 _ hp.2]; exact arc_dist hd hr hε0 hl hp.1 hp.2
    have h2 : IsClosed {p : ℝ × ℝ | ‖Ψ p.1 - Ψ p.2‖ ≤ ε} := isClosed_le (by fun_prop)
        continuous_const
    exact closure_minimal (show Ar r ×ˢ Ar r ⊆ {p : ℝ × ℝ | ‖Ψ p.1 - Ψ p.2‖ ≤ ε} from h1)
        h2 (by rw [closure_prod_eq]; exact ⟨hx, hmA'⟩ : (x, -A) ∈ closure (Ar r ×ˢ Ar r))
  set a := Ψ (-A) with ha
  obtain ⟨L, hLK, hLc, haL, hbL, hLs⟩ := hL a haK (Ψ A) hbK ((hdist A hmA).trans_lt hεη)
  refine ⟨a, r, hr, fun z₁ hz₁ hz₁r => ?_⟩
  by_contra! hfar
  set p := φ z₁ with hp
  set C := Ψ '' Icc (-A) A with hC
  have hCc : IsCompact C := isCompact_Icc.image p1
  -- the points of the crosscut
  have hCK : ∀ x ∈ C, x ∈ K → x ∈ L := by
    rintro _ ⟨θ, hθ, rfl⟩ hx
    rcases hθ.1.eq_or_lt with rfl | h1
    · exact haL
    rcases hθ.2.eq_or_lt with rfl | h2
    · exact hbL
    have h3 : θ ∈ Ar r := by rw [hAr]; exact ⟨h1, h2⟩
    rw [p2 θ h3] at hx
    exact absurd hx (X.φ_notMem _ (by rw [mul_one_add_norm hv]; exact h3.2))
  have hpK : p ∉ K := X.φ_notMem _ hz₁
  have hpC : p ∉ C := by
    rintro ⟨θ, hθ, hx⟩
    by_cases h3 : θ ∈ Ar r
    · rw [p2 θ h3] at hx
      have h4 := X.inj (show 1 < ‖v * (1 + cp r θ)‖ by rw [mul_one_add_norm hv]; exact h3.2) hz₁ hx
      have h5 : z₁ - v = v * cp r θ := by rw [← h4]; ring
      rw [h5, norm_mul, hv, one_mul, norm_cp hr.le] at hz₁r; exact lt_irrefl _ hz₁r
    · rw [hAr, mem_Ioo, not_and_or, not_lt, not_lt] at h3
      refine hpK (hx ▸ ?_)
      rcases h3 with h3 | h3
      · rw [le_antisymm h3 hθ.1]; exact haK
      · rw [le_antisymm hθ.2 h3]; exact hbK
  -- the two logarithms
  have hn : ∀ t : ℝ, ‖((Real.exp (max t 0) : ℝ) : ℂ) * z₁‖ = Real.exp (max t 0) * ‖z₁‖ :=
      fun t => by rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hn1 : ∀ t : ℝ, 1 < ‖((Real.exp (max t 0) : ℝ) : ℂ) * z₁‖ := fun t => by
    rw [hn]; have := Real.one_le_exp (le_max_right t 0); nlinarith
  obtain ⟨l₁, l1, l2⟩ := log_push hK (c := fun t => φ (((Real.exp (max t 0) : ℝ) : ℂ) * z₁))
      (X.φ_diff.continuousOn.comp_continuous (by fun_prop) hn1) (fun t => X.φ_notMem _ (hn1 t)) (by
    refine tendsto_norm_cobounded_atTop.comp (X.φ_inf.comp (tendsto_norm_atTop_iff_cobounded.1
        (tendsto_atTop_mono (fun t => ?_) tendsto_id)))
    rw [hn]
    have h1 := Real.add_one_le_exp (max t 0)
    have h2 := le_max_left t 0
    have h3 := Real.exp_pos (max t 0)
    change t ≤ _
    nlinarith)
  simp only [max_self, Real.exp_zero, ofReal_one, one_mul, ← hp] at l2
  obtain ⟨l₂, m1, m2⟩ := log_far (K := ball a ρ) (c := a) (R := ρ) (b := p) (fun z hz => by rwa
      [mem_ball, dist_eq_norm] at hz) hfar
  have hLb : L ⊆ ball a ρ := fun z hz => by rw [mem_ball, dist_eq_norm]; exact hLs z hz
  have hCb : C ⊆ ball a ρ := by rintro _ ⟨θ, hθ, rfl⟩; rw [mem_ball, dist_eq_norm]; exact
      (hdist θ (by rwa [hcl])).trans_lt hερ
  have hsub : ∀ z ∈ ball a ρ, z - p ≠ 0 := fun z hz h => exp_ne_zero _ ((m2 z hz).trans h)
  have hone : ∀ z ∈ L, exp (l₁ z - l₂ z) = 1 := fun z hz => by rw [exp_sub, l2 z (hLK hz),
      m2 z (hLb hz), div_self (hsub z (hLb hz))]
  have hconst : ∀ x ∈ L, ∀ y ∈ L, l₁ x - l₂ x = l₁ y - l₂ y := fun x hx y hy =>
      Harnack.const_of_exp_eq_one (f := fun z => l₁ z - l₂ z) hLc ((l1.mono hLK).sub (m1.mono
      hLb)) hone hx hy
  classical
  have hF : ∃ l : ℂ → ℂ, ContinuousOn l (K ∪ C) ∧ ∀ z ∈ K ∪ C, exp (l z) = z - p := by
    have e2 : EqOn (fun z => if z ∈ K then l₁ z else l₂ z + (l₁ a - l₂ a)) (fun z => l₂ z + (l₁ a
        - l₂ a)) C := fun z hz => by
      by_cases h : z ∈ K
      · beta_reduce; rw [ite_eq_left h]
        have := hconst z (hCK z hz h) a haL
        linear_combination this
      · exact ite_eq_right h
    refine ⟨fun z => if z ∈ K then l₁ z else l₂ z + (l₁ a - l₂ a), ContinuousOn.union_of_isClosed
        (l1.congr fun z hz => ite_eq_left hz) (ContinuousOn.congr ((m1.mono hCb).add
        continuousOn_const) e2)
      hK.isClosed hCc.isClosed, fun z hz => ?_⟩
    by_cases h : z ∈ K
    · beta_reduce; rw [ite_eq_left h]; exact l2 z h
    · beta_reduce; rw [ite_eq_right h, exp_add, hone a haL, mul_one]; exact m2 z (hCb
        (hz.resolve_left h))
  obtain ⟨l, k1, k2⟩ := hF
  have hpF : p ∉ K ∪ C := fun h => h.elim hpK hpC
  refine Sides.unbounded_of_log (hK.union hCc) hpF k1 k2 ?_
  -- the component is in the image of the region inside the crosscut
  set W := connectedComponentIn (K ∪ C)ᶜ p with hW
  have hWK : ∀ w ∈ W, w ∉ K := fun w hw h => connectedComponentIn_subset _ _ hw (Or.inl h)
  have hWr : ∀ w ∈ W, ‖Θ w - v‖ < r := by
    by_contra! hc
    obtain ⟨w, hw, hwr⟩ := hc
    have h1 : ContinuousOn (fun w => ‖Θ w - v‖) W := ((X.Θ_contOn.mono fun w hw => hWK w hw).sub
        continuousOn_const).norm
    obtain ⟨w', hw', h2⟩ := isPreconnected_connectedComponentIn.intermediate_value
      (mem_connectedComponentIn hpF) hw h1 (show r ∈ Icc _ _ from ⟨by rw [hp, X.Θ_φ _ hz₁]; exact
      hz₁r.le, hwr⟩)
    obtain ⟨θ, hθ, h3⟩ := Contain.exists_angle hv hr hr1 (X.Θ_norm w' (hWK w' hw')) h2
    refine connectedComponentIn_subset _ _ hw' (Or.inr ⟨θ, by rw [← hcl]; exact subset_closure hθ,
        ?_⟩)
    rw [p2 θ hθ, ← h3, X.φ_Θ w' (hWK w' hw')]
  refine isBounded_iff_forall_norm_le.2 ⟨M, fun w hw => ?_⟩
  have h1 := hM (Θ w) (X.Θ_norm w (hWK w hw)) (by
    have := norm_le_norm_add_norm_sub' (Θ w) v
    linarith [hWr w hw])
  rwa [X.φ_Θ w (hWK w hw)] at h1

lemma mem_cl_ext {w : ℂ} (hw : 1 ≤ ‖w‖) : w ∈ closure {w : ℂ | 1 < ‖w‖} :=
  by
  have h : {w : ℂ | 1 < ‖w‖} = (closedBall 0 1)ᶜ := by ext z; simp
  rw [h, closure_compl, interior_closedBall _ one_ne_zero, mem_compl_iff,
    mem_ball_zero_iff];
  exact not_lt.2 hw

/-- the limits at the circle exist -/
theorem exists_lim {K : Set ℂ} {φ Θ : ℂ → ℂ} (hK : IsCompact K) (X : Ext K φ Θ)
    (hlc : LocallyConnectedSpace K) {v : ℂ} (hv : 1 ≤ ‖v‖) :
    ∃ y, Tendsto φ (𝓝[{w | 1 < ‖w‖}] v) (𝓝 y) :=
  by
  rcases hv.eq_or_lt with hv | hv
  · have := mem_closure_iff_nhdsWithin_neBot.1 (mem_cl_ext hv.le)
    refine CompleteSpace.complete (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
    obtain ⟨a, δ, hδ, h⟩ := small_image hK X hlc hv.symm (half_pos hε)
    refine ⟨ball a (ε / 2), ?_, fun x hx y hy => ?_⟩
    · rw [mem_map]
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (ball_mem_nhds v hδ)] with z h1 h2
      rw [mem_ball, dist_eq_norm] at h2
      change φ z ∈ ball a (ε / 2)
      rw [mem_ball, dist_eq_norm]; exact h z h1 h2
    · have := dist_triangle_right x y a
      rw [mem_ball] at hx hy; linarith
  · exact ⟨φ v, (X.φ_diff.continuousOn v hv)⟩

/--
**Carathéodory's theorem**: the Riemann map of the complement of a full locally connected
continuum extends continuously to the circle.
-/
theorem caraExt : KahnTreeB.CaraExt := fun _ φ _ hK X hlc =>
  ⟨extendFrom {w | 1 < ‖w‖} φ,
    continuousOn_extendFrom (fun _ hw => mem_cl_ext hw) fun _ hv => exists_lim hK X hlc hv,
    fun w hw => extendFrom_eq (mem_cl_ext hw.le) (X.φ_diff.continuousOn w hw)⟩

end MLC.Cara
