/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FiniteOrbit
public import LeanPool.MandelbrotLocalConnectivity.CoverA
public import LeanPool.MandelbrotLocalConnectivity.Moving

/-! ## 5. Coverings from the lifting of disks -/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.PlaneRest
open MLC.Annul MLC.Harnack MLC.CoverFacts MLC.Cusp
open MLC.ArmLoop (lift_eq mem_ball1)

/--
A locally injective map, defined on an open subset of the plane, through which the embeddings of
disks lift, is a covering.
-/
theorem covOn {T : Type*} [TopologicalSpace T] {ι₀ : T → ℂ} (hι : IsOpenEmbedding ι₀)
    {P : ℂ → ℂ} {Y : Set ℂ} (hP : ContinuousOn P (range ι₀)) (hY : IsOpen Y)
    (hinj : ∀ z ∈ range ι₀, ∃ V, IsOpen V ∧ z ∈ V ∧ InjOn P V)
    (hsurj : ∀ y ∈ Y, ∃ z ∈ range ι₀, P z = y)
    (hlift :
      ∀ y r,
        0 < r →
          ball y r ⊆ Y →
            ∀ y₀ ∈ ball y r,
              ∀ a ∈ range ι₀,
                P a = y₀ →
                  ∃ G : ℂ → ℂ,
                    ContinuousOn G (ball y r) ∧
                      MapsTo G (ball y r) (range ι₀) ∧
                        (∀ v ∈ ball y r, P (G v) = v) ∧ G y₀ = a) :
    IsCoveringMapOn (fun t => P (ι₀ t)) Y := by
  classical
  intro y hy
  obtain ⟨r, hr, hrY⟩ := Metric.isOpen_iff.1 hY y hy
  let ι := { t : T // P (ι₀ t) = y }
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have hyb : y ∈ ball y r := mem_ball_self hr
  have hbc : IsPreconnected (ball y r) := (convex_ball y r).isPreconnected
  obtain ⟨_, ⟨t₀, rfl⟩, ht₀⟩ := hsurj y hy
  have hne : Nonempty ι := ⟨⟨t₀, ht₀⟩⟩
  have hE1 : Nonempty T :=
    ⟨t₀⟩
      -- continuous lifts to `T`
  have hl :
    ∀ y₀ ∈ ball y r,
      ∀ a : T,
        P (ι₀ a) = y₀ →
          ∃ G : ℂ → T,
            ContinuousOn G (ball y r) ∧ (∀ v ∈ ball y r, P (ι₀ (G v)) = v) ∧ G y₀ = a :=
    fun y₀ hy₀ a ha =>
    by
    obtain ⟨G, h1, h2, h3, h4⟩ := hlift y r hr hrY y₀ hy₀ (ι₀ a) ⟨a, rfl⟩ ha
    have k : ∀ v ∈ ball y r, ι₀ (invFun ι₀ (G v)) = G v := fun v hv => invFun_eq (h2 hv)
    refine
      ⟨fun v => invFun ι₀ (G v), ?_, fun v hv => by rw [k v hv, h3 v hv],
        hι.injective (by rw [k y₀ hy₀, h4])⟩
    rw [hι.isEmbedding.continuousOn_iff]; exact h1.congr k
  have huniq :
    ∀ {G G' : ℂ → T},
      ContinuousOn G (ball y r) →
        ContinuousOn G' (ball y r) →
          (∀ v ∈ ball y r, P (ι₀ (G v)) = v) →
            (∀ v ∈ ball y r, P (ι₀ (G' v)) = v) →
              ∀ v₀ ∈ ball y r, G v₀ = G' v₀ → ∀ v ∈ ball y r, G v = G' v :=
    fun {G G'} c c' e e' v₀ hv₀ h v hv =>
    hι.injective
      (lift_eq hbc (hι.continuous.comp_continuousOn c) (hι.continuous.comp_continuousOn c')
        (fun t _ => hinj _ ⟨_, rfl⟩)
        (fun t ht => by rw [comp_apply, comp_apply, e t ht, e' t ht]) hv₀ (congrArg ι₀ h) v
        hv)
  choose G g1 g3 g4 using fun i : ι => hl y hyb i.val i.property
  let f : T → ℂ := fun t => P (ι₀ t)
  have hfc : Continuous f := hP.comp_continuous hι.continuous fun t => ⟨t, rfl⟩
  let U : ι → Set T := fun i => {e | f e ∈ ball y r ∧ G i (f e) = e}
  have hUo : ∀ i, IsOpen (U i) := fun i =>
    isOpen_iff_mem_nhds.2 fun e he =>
      by
      obtain ⟨W, w1, w2, w3⟩ := hinj (ι₀ e) ⟨e, rfl⟩
      have h1 : ∀ᶠ e' in 𝓝 e, f e' ∈ ball y r :=
        hfc.continuousAt.eventually_mem (isOpen_ball.mem_nhds he.1)
      have h2 : ContinuousAt (fun e => ι₀ (G i (f e))) e :=
        hι.continuous.continuousAt.comp
          (ContinuousAt.comp (g := G i) (f := f)
            ((g1 i).continuousAt (isOpen_ball.mem_nhds he.1)) hfc.continuousAt)
      have h3 : ∀ᶠ e' in 𝓝 e, ι₀ (G i (f e')) ∈ W :=
        h2.eventually_mem (w1.mem_nhds (by rw [he.2]; exact w2))
      have h4 : ∀ᶠ e' in 𝓝 e, ι₀ e' ∈ W :=
        hι.continuous.continuousAt.eventually_mem (w1.mem_nhds w2)
      filter_upwards [h1, h3, h4] with e' k1 k3 k4 using
        ⟨k1, hι.injective (w3 k3 k4 (g3 i _ k1))⟩
  have hGU : ∀ i, ∀ v ∈ ball y r, G i v ∈ U i := fun i v hv =>
    by
    have : f (G i v) = v := g3 i v hv
    exact ⟨by rw [this]; exact hv, by rw [this]⟩
  refine
    (IsEvenlyCovered.of_trivialization (I := ι) (t :=
        IsOpen.trivializationDiscrete (f := f) U (ball y r) isOpen_ball
          (fun i W hW => ⟨fun hWo => ?_, fun hWo => ?_⟩) (fun i e he e' he' hee => ?_)
          (fun i v hv => ?_) (fun i j hij => ?_) (fun e he => ?_))
        ?_).to_isEvenlyCovered_preimage
  · exact (hWo.preimage hfc).inter (hUo i)
  · have h1 := (g1 i).isOpen_inter_preimage isOpen_ball hWo
    convert h1 using 1
    ext v; constructor
    · intro hv
      exact
        ⟨hW hv, by change f _ ∈ W; rw [show f (G i v) = v from g3 i v (hW hv)]; exact hv,
          hGU i v (hW hv)⟩
    · rintro ⟨hv, h2, -⟩
      have h2 : f (G i v) ∈ W := h2
      rwa [show f (G i v) = v from g3 i v hv] at h2
  · rw [← he.2, ← he'.2, hee]
  · exact ⟨G i v, hGU i v hv, g3 i v hv⟩
  · rw [Function.onFun, disjoint_left]
    intro e he he'
    refine hij (Subtype.ext ?_)
    have := huniq (g1 i) (g1 j) (g3 i) (g3 j) _ he.1 (he.2.trans he'.2.symm) y hyb
    rw [g4, g4] at this; exact this
  · obtain ⟨H, h1, h3, h4⟩ := hl (f e) he e rfl
    have h5 := huniq (g1 ⟨H y, h3 y hyb⟩) h1 (g3 _) h3 y hyb (g4 _)
    exact mem_iUnion.2 ⟨⟨H y, h3 y hyb⟩, he, by rw [h5 _ he, h4]⟩
  · exact hyb

/-- **`Moving.Uniformization`** from `PlaneUnif` -/
theorem movingUniformization (hU : PlaneUnif) : Moving.Uniformization :=
  by
  intro W α hW hα
  have hYo : IsOpen (W : Set ℂ)ᶜ := W.finite_toSet.isClosed.isOpen_compl
  have hYc : IsConnected (W : Set ℂ)ᶜ :=
    W.finite_toSet.countable.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)
  obtain ⟨P, hP⟩ :=
    hU _ hYo hYc (by rw [compl_compl]; exact Finset.one_lt_card_iff_nontrivial.1 hW)
  obtain ⟨z₀, hz₀, e0⟩ := hP.surj hYo hYc.isPreconnected α (by simpa using hα)
  have hz₁ : ‖z₀‖ < 1 := mem_ball_zero_iff.1 hz₀
  have hz₁' : ‖-z₀‖ < 1 := by rwa [norm_neg]
  have A : MLC.Ident.Aut (Pick.φ (-z₀)) (Pick.φ z₀) :=
    by
    have h1 := fun z hz => MLC.Pick.φ_neg hz₁' (z := z) (mem_ball_zero_iff.1 hz)
    rw [neg_neg] at h1
    exact
      ⟨MLC.Pick.φ_diff hz₁', fun z hz =>
        mem_ball_zero_iff.2 (MLC.Pick.φ_lt hz₁' (mem_ball_zero_iff.1 hz)),
        MLC.Pick.φ_diff hz₁, fun z hz =>
        mem_ball_zero_iff.2 (MLC.Pick.φ_lt hz₁ (mem_ball_zero_iff.1 hz)), h1, fun z hz =>
        MLC.Pick.φ_neg hz₁ (mem_ball_zero_iff.1 hz)⟩
  have hr : range (Subtype.val : ball (0 : ℂ) 1 → ℂ) = ball 0 1 := Subtype.range_val
  have hd : DifferentiableOn ℂ (fun z => P (Pick.φ (-z₀) z)) (ball 0 1) :=
    hP.diff.comp A.diff A.maps
  refine ⟨fun z => P (Pick.φ (-z₀) z), hd, ?_, fun u hu => hP.maps (A.maps hu), ?_⟩
  · refine
      covOn (isOpen_ball.isOpenEmbedding_subtypeVal) (P := fun z => P (Pick.φ (-z₀) z))
        (by rw [hr]; exact hd.continuousOn) hYo ?_ ?_ ?_
    · rw [hr]; intro z hz
      obtain ⟨V, v1, v2, v3⟩ := hP.inj_near (mem_ball_zero_iff.1 (A.maps hz))
      refine
        ⟨ball 0 1 ∩ Pick.φ (-z₀) ⁻¹' V,
          A.diff.continuousOn.isOpen_inter_preimage isOpen_ball v1, ⟨hz, v2⟩,
          fun a ha b hb h => ?_⟩
      rw [← A.left a ha.1, ← A.left b hb.1, v3 ha.2 hb.2 h]
    · rw [hr]; intro y hy
      obtain ⟨x, hx, rfl⟩ := hP.surj hYo hYc.isPreconnected y hy
      exact ⟨_, A.maps' hx, by rw [A.right x hx]⟩
    · rw [hr]; intro y r _ hb y₀ hy₀ a ha h
      obtain ⟨G, k1, k2, k3, k4⟩ :=
        hP.lift_convex hYo (convex_ball y r) (g := fun v => v) continuousOn_id hb hy₀
          (mem_ball_zero_iff.1 (A.maps ha)) h
      have k2 : ∀ v ∈ ball y r, G v ∈ ball (0 : ℂ) 1 := fun v hv =>
        mem_ball_zero_iff.2 (k2 v hv)
      exact
        ⟨fun v => Pick.φ z₀ (G v), A.diff'.continuousOn.comp k1 k2, fun v hv =>
          A.maps' (k2 v hv), fun v hv => by beta_reduce; rw [A.right _ (k2 v hv), k3 v hv],
          by beta_reduce; rw [k4, A.left a ha]⟩
  · rw [Ident.Pick_φ_zero, neg_neg, e0]

/-! ## 6. The covering at a puncture -/

/-- the half-plane of the variable `ζ`, with `v = e^{-ζ}` -/
def Hp : Set ℂ := {ζ | 0 < ζ.re}

lemma Hp_open : IsOpen Hp := isOpen_lt continuous_const continuous_re
lemma Hp_convex : Convex ℝ Hp := convex_halfSpace_re_gt 0
lemma Hp_add {ζ : ℂ} (h : ζ ∈ Hp) (n : ℤ) : ζ + n * (2 * π * I) ∈ Hp := by
  unfold Hp at *; simpa using h
lemma Hp_exp {ζ : ℂ} (h : ζ ∈ Hp) : exp (-ζ) ∈ ball (0 : ℂ) 1 \ {0} :=
  ⟨by rw [mem_ball_zero_iff, Complex.norm_exp, neg_re]; exact Real.exp_lt_one_iff.2 (neg_lt_zero.2
      h), exp_ne_zero _⟩
lemma Hp_log {v : ℂ} (h : v ∈ ball (0 : ℂ) 1 \ {0}) : -log v ∈ Hp ∧ exp (-(-log v)) = v := by
  have h0 : v ≠ 0 := h.2
  refine ⟨?_, by rw [neg_neg, exp_log h0]⟩
  change 0 < (-log v).re
  rw [neg_re, log_re, neg_pos]; exact Real.log_neg (norm_pos_iff.2 h0) (mem_ball_zero_iff.1 h.1)
lemma exp_neg_eq {ζ ζ' : ℂ} (h : exp (-ζ) = exp (-ζ')) : ∃ n : ℤ, ζ = ζ' + n * (2 * π * I) := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
  exact ⟨-n, by push_cast; linear_combination -hn⟩

/-- a periodic function of the half-plane is a function of `e^{-ζ}` -/
lemma descend {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Hp)
    (hp : ∀ ζ ∈ Hp, f (ζ + 2 * π * I) = f ζ) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1 \ {0}) ∧ ∀ ζ ∈ Hp, F (exp (-ζ)) = f ζ :=
  by
  have hint : ∀ ζ ∈ Hp, ∀ n : ℤ, f (ζ + n * (2 * π * I)) = f ζ :=
    by
    have hnat : ∀ n : ℕ, ∀ ζ ∈ Hp, f (ζ + ((n : ℤ) : ℂ) * (2 * π * I)) = f ζ := fun n => by
      induction n with
      | zero => intro ζ _; simp
      | succ n ih =>
        intro ζ hζ
        rw [← ih ζ hζ, ← hp _ (Hp_add hζ n)]; congr 1; push_cast; ring
    intro ζ hζ n
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · exact hnat k ζ hζ
    · rw [← hnat k _ (Hp_add hζ (-k))]; congr 1; push_cast; ring
  have key : ∀ ζ ∈ Hp, f (-log (exp (-ζ))) = f ζ := fun ζ hζ =>
    by
    obtain ⟨n, hn⟩ := exp_neg_eq (Hp_log (Hp_exp hζ)).2
    rw [hn, hint ζ hζ n]
  refine ⟨fun v => f (-log v), fun v hv => ?_, key⟩
  obtain ⟨h1, h2⟩ := Hp_log hv
  have hv0 : v ≠ 0 :=
    hv.2
      -- a branch of the logarithm near `v`
  set b : ℂ → ℂ := fun u => -log v - log (u / v) with hb
  have hvv : v / v ∈ slitPlane := by rw [div_self hv0]; exact one_mem_slitPlane
  have hbd : DifferentiableAt ℂ b v := by
    refine (differentiableAt_const _).sub (DifferentiableAt.clog (by fun_prop) hvv)
  have hbv : b v = -log v := by simp only [hb]; rw [div_self hv0, log_one, sub_zero]
  have hD : DifferentiableAt ℂ (fun u => f (b u)) v :=
    DifferentiableAt.comp (g := f) (f := b) v
      (hf.differentiableAt (Hp_open.mem_nhds (by rw [hbv]; exact h1))) hbd
  refine (hD.congr_of_eventuallyEq ?_).differentiableWithinAt
  have h3 : ∀ᶠ u in 𝓝 v, b u ∈ Hp :=
    hbd.continuousAt.eventually_mem (Hp_open.mem_nhds (by rw [hbv]; exact h1))
  filter_upwards [h3, isOpen_ne.mem_nhds hv0] with u k1 k2
  have k3 : exp (-b u) = u := by
    simp only [hb]; rw [neg_sub, sub_neg_eq_add, exp_add, exp_log (div_ne_zero k2 hv0), exp_log hv0,
      div_mul_cancel₀ _ hv0]
  rw [← key _ k1, k3]

/-- and extends to the disk if it is bounded -/
lemma descend' {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Hp)
    (hp : ∀ ζ ∈ Hp, f (ζ + 2 * π * I) = f ζ) (hb : ∀ ζ ∈ Hp, ‖f ζ‖ ≤ 1) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧ ∀ ζ ∈ Hp, F (exp (-ζ)) = f ζ :=
  by
  obtain ⟨F, h1, h2⟩ := descend hf hp
  refine
    ⟨_,
      Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds 0 one_pos) h1
        ⟨1, ?_⟩,
      fun ζ hζ => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨k1, k2⟩ := Hp_log hv
    rw [comp_apply, ← k2, h2 _ k1]; exact hb _ k1
  · rw [update_of_ne (exp_ne_zero _), h2 ζ hζ]

/-- the order of the zero is the winding number -/
lemma order_eq {F k : ℂ → ℂ} {σ : ℤ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hk : ContinuousOn k Hp) (hp : ∀ ζ ∈ Hp, k (ζ + 2 * π * I) = k ζ)
    (he : ∀ ζ ∈ Hp, F (exp (-ζ)) = exp (-(σ * ζ) + k ζ)) :
    ∃ (m : ℕ) (g : ℂ → ℂ),
      (m : ℤ) = σ ∧ AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧ ∀ᶠ v in 𝓝 0, F v = v ^ m * g v :=
  by
  have hFa : AnalyticAt ℂ F 0 := hF.analyticAt (ball_mem_nhds 0 one_pos)
  have hne : ¬∀ᶠ v in 𝓝 0, F v = 0 := fun h =>
    by
    obtain ⟨ε, hε, h'⟩ := Metric.eventually_nhds_iff_ball.1 h
    have hm : 0 < min ε 1 := lt_min hε one_pos
    have h3 : ((min ε 1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) (min ε 1) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)];
      linarith
    obtain ⟨k1, k2⟩ :=
      Hp_log (v := ((min ε 1 / 2 : ℝ) : ℂ))
        ⟨ball_subset_ball (min_le_right _ _) h3, by simpa using hm.ne'⟩
    have h4 := h' _ (ball_subset_ball (min_le_left _ _) h3)
    rw [← k2, he _ k1] at h4; exact exp_ne_zero _ h4
  obtain ⟨m, g, g1, g2, g3⟩ := hFa.exists_eventuallyEq_pow_smul_ne_zero_iff.2 hne
  simp only [sub_zero, smul_eq_mul] at g3
  refine
    ⟨m, g, ?_, g1, g2, g3⟩
      -- a logarithm of `g`
  have h1 : ∀ᶠ v in 𝓝 0, g v / g 0 ∈ slitPlane :=
    (g1.continuousAt.div_const _).eventually_mem
      (isOpen_slitPlane.mem_nhds (by rw [div_self g2]; exact one_mem_slitPlane))
  obtain ⟨ε, hε, h2⟩ :=
    Metric.eventually_nhds_iff_ball.1 (g3.and (h1.and g1.eventually_analyticAt))
  set R := max (-Real.log ε) 0 with hR
  have hR0 : 0 ≤ R := le_max_right _ _
  have hsmall : ∀ ζ : ℂ, R < ζ.re → exp (-ζ) ∈ ball (0 : ℂ) ε := fun ζ hζ => by
    rw [mem_ball_zero_iff, Complex.norm_exp, neg_re, ← Real.lt_log_iff_exp_lt hε];
    linarith [(le_max_left _ _).trans_lt hζ]
  set f : ℂ → ℂ := fun ζ =>
    ((m : ℂ) - σ) * ζ + k ζ - (log (g (exp (-ζ)) / g 0) + log (g 0)) with hf
  have hfc : ContinuousOn f {ζ : ℂ | R < ζ.re} :=
    by
    refine
      ((by fun_prop : Continuous fun ζ : ℂ => ((m : ℂ) - σ) * ζ).continuousOn.add
            (hk.mono (t := {ζ : ℂ | R < ζ.re}) fun ζ (hζ : R < ζ.re) =>
              (hR0.trans_lt hζ : 0 < ζ.re))).sub
        (ContinuousOn.add ?_ continuousOn_const)
    refine
      ContinuousOn.clog (ContinuousOn.div_const (fun ζ hζ => ?_) _) fun ζ hζ =>
        (h2 _ (hsmall ζ hζ)).2.1
    exact
      (ContinuousAt.comp (g := g) (f := fun ζ => exp (-ζ))
          (h2 _ (hsmall ζ hζ)).2.2.continuousAt (by fun_prop)).continuousWithinAt
  have hfe : ∀ ζ ∈ {ζ : ℂ | R < ζ.re}, exp (f ζ) = 1 := fun ζ hζ =>
    by
    obtain ⟨k1, k2, -⟩ := h2 _ (hsmall ζ hζ)
    have k3 := he ζ (hR0.trans_lt hζ)
    have k4 : g (exp (-ζ)) ≠ 0 := fun h => by
      rw [h, zero_div] at k2
      exact zero_notMem_slitPlane k2
    rw [k1, ← exp_natCast_mul] at k3
    have k5 : exp (((m : ℂ) - σ) * ζ + k ζ) = exp (-(σ * ζ) + k ζ) * exp (m * ζ) := by
      rw [← exp_add]; congr 1; ring
    simp only [hf]
    rw [exp_sub, exp_add (log _), exp_log (slitPlane_ne_zero k2), exp_log g2,
      div_mul_cancel₀ _ g2, k5, ← k3, mul_right_comm, ← exp_add, mul_neg, neg_add_cancel,
      exp_zero, one_mul, div_self k4]
  have hζ₀ : ((R + 1 : ℝ) : ℂ) ∈ {ζ : ℂ | R < ζ.re} := by simp
  have hζ₁ : ((R + 1 : ℝ) : ℂ) + 2 * π * I ∈ {ζ : ℂ | R < ζ.re} := by simp
  have h5 := const_of_exp_eq_one (convex_halfSpace_re_gt R).isPreconnected hfc hfe hζ₀ hζ₁
  have h6 : exp (-(((R + 1 : ℝ) : ℂ) + 2 * π * I)) = exp (-((R + 1 : ℝ) : ℂ)) := by
    rw [neg_add, exp_add, exp_neg (2 * π * I), exp_two_pi_mul_I, inv_one, mul_one]
  have h6' :=
    hp ((R + 1 : ℝ) : ℂ) (by change 0 < (((R + 1 : ℝ) : ℂ)).re; rw [ofReal_re]; linarith)
  simp only [hf, h6, h6'] at h5
  have h7 : ((m : ℂ) - σ) * (2 * π * I) = 0 := by
    first
    | linear_combination h5
    | linear_combination -h5
  have h8 := (mul_eq_zero.1 h7).resolve_right two_pi_I_ne_zero
  have h9 : ((m : ℤ) : ℂ) = (σ : ℂ) := by push_cast; exact sub_eq_zero.1 h8
  exact_mod_cast h9

/--
**The covering at a puncture `w`**: `q` on the half-plane is a universal covering of `Y`, and
`q(s) = pe(e^{-s})` with a chart `pe` at `w`
-/
structure CuspF (Y : Set ℂ) (w : ℂ) (q pe : ℂ → ℂ) : Prop where
  qd : DifferentiableOn ℂ q Hp
  maps : MapsTo q Hp Y
  surj : ∀ y ∈ Y, ∃ s ∈ Hp, q s = y
  inj : ∀ s ∈ Hp, ∃ V, IsOpen V ∧ s ∈ V ∧ InjOn q V
  lift :
    ∀ y r,
      ball y r ⊆ Y →
        ∀ y₀ ∈ ball y r,
          ∀ a ∈ Hp,
            q a = y₀ →
              ∃ G : ℂ → ℂ,
                ContinuousOn G (ball y r) ∧
                  MapsTo G (ball y r) Hp ∧ (∀ v ∈ ball y r, q (G v) = v) ∧ G y₀ = a
  diff : DifferentiableOn ℂ pe (ball 0 1)
  zero : pe 0 = w
  deriv_ne : deriv pe 0 ≠ 0
  eq : ∀ s ∈ Hp, pe (exp (-s)) = q s

private lemma deck_no_fixed_point {Y : Set ℂ} {w : ℂ} {r : ℝ} {P Φ T : ℂ → ℂ}
    (hP : Univ Y P) (hw : w ∉ Y) (fd : DifferentiableOn ℂ Φ Hp)
    (f2 : MapsTo Φ Hp (ball 0 1)) (f3 : ∀ ζ ∈ Hp, P (Φ ζ) = w + r * exp (-ζ))
    (k1 : DifferentiableOn ℂ T (ball 0 1)) (k2 : MapsTo T (ball 0 1) (ball 0 1))
    (k3 : ∀ z ∈ ball (0 : ℂ) 1, P (T z) = P z)
    (hT : ∀ ζ ∈ Hp, Φ (ζ + 2 * π * I) = T (Φ ζ)) :
    ∀ z ∈ ball (0 : ℂ) 1, T z ≠ z := fun z hz h => by
  have hid : EqOn T (fun z => z) (ball 0 1) := hP.lift_unique k1 differentiableOn_id k2 k3 hz h
  obtain ⟨F, F1, F2⟩ := descend' fd (fun ζ hζ => by rw [hT ζ hζ, hid (f2 hζ)]) fun ζ hζ =>
      (mem_ball_zero_iff.1 (f2 hζ)).le
  have F3 : ∀ v ∈ ball (0 : ℂ) 1 \ {0}, F v ∈ ball (0 : ℂ) 1 ∧ P (F v) = w + r * v :=
      fun v hv => by
    obtain ⟨e1, e2⟩ := Hp_log hv
    have e3 := F2 _ e1
    rw [e2] at e3
    rw [e3]; exact ⟨f2 e1, by rw [f3 _ e1]; rw [e2]⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hpb : ball (0 : ℂ) 1 \ {0} ∈ 𝓝[≠] (0 : ℂ) :=
    by rw [sdiff_eq, inter_comm]; exact inter_mem_nhdsWithin _ (ball_mem_nhds 0 one_pos)
  have F0c := (F1.differentiableAt (ball_mem_nhds 0 one_pos)).continuousAt
  have F0 : F 0 ∈ ball (0 : ℂ) 1 := by
    have h3 : ‖F 0‖ ≤ 1 := by
      refine le_of_tendsto (F0c.norm.tendsto.mono_left nhdsWithin_le_nhds : Tendsto (fun v => ‖F
          v‖) (𝓝[≠] 0) _) ?_
      filter_upwards [hpb] with v hv using (mem_ball_zero_iff.1 (F3 v hv).1).le
    rcases h3.lt_or_eq with h3 | h3
    · exact mem_ball_zero_iff.2 h3
    have hmax : IsMaxOn (norm ∘ F) (ball 0 1) 0 := fun v hv => by
      change ‖F v‖ ≤ ‖F 0‖
      rcases eq_or_ne v 0 with rfl | hne
      · exact le_rfl
      · rw [h3]; exact (mem_ball_zero_iff.1 (F3 v ⟨hv, hne⟩).1).le
    have h4 := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ)
        1).isPreconnected isOpen_ball F1 h0 hmax
    have h5 : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 \ {0} :=
      ⟨by rw [mem_ball_zero_iff, Complex.norm_real]; norm_num, by simp⟩
    have h6 := mem_ball_zero_iff.1 (F3 _ h5).1
    rw [h4 h5.1, const_apply, h3] at h6; exact absurd h6 (lt_irrefl _)
  refine hw ?_
  have hPc := (hP.diff.analyticAt (isOpen_ball.mem_nhds F0)).continuousAt
  have h7 : Tendsto (fun v => P (F v)) (𝓝[≠] 0) (𝓝 (P (F 0))) :=
    (hPc.comp F0c).tendsto.mono_left nhdsWithin_le_nhds
  have h8 : Tendsto (fun v : ℂ => w + r * v) (𝓝[≠] 0) (𝓝 w) := by
    have : Tendsto (fun v : ℂ => w + r * v) (𝓝 0) (𝓝 (w + r * 0)) := (by fun_prop : Continuous
        fun v : ℂ => w + r * v).tendsto 0
    rw [mul_zero, add_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  rw [← tendsto_nhds_unique (h7.congr' (by filter_upwards [hpb] with v hv using (F3 v hv).2)) h8]
  exact hP.maps F0

theorem exists_cuspF (hU : PlaneUnif) {Y : Set ℂ} {w : ℂ} (hYo : IsOpen Y) (hYc : IsConnected Y)
    (hw : w ∉ Y) (hpu : ∀ᶠ z in 𝓝[≠] w, z ∈ Y) (hb : ∃ b, b ≠ w ∧ b ∉ Y) :
    ∃ q pe, CuspF Y w q pe := by
  obtain ⟨b, hbw, hbY⟩ := hb
  obtain ⟨P, hP⟩ := hU Y hYo hYc ⟨b, hbY, w, hw, hbw⟩
  obtain ⟨r, hr, hrY⟩ : ∃ r > 0, ∀ z ∈ ball w (2 * r), z ≠ w → z ∈ Y := by
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hpu)
    exact ⟨ε / 2, by positivity, fun z hz => h z (by rwa [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
        at hz)⟩
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h2 : (2 * π * I : ℂ) = ((1 : ℤ) : ℂ) * (2 * π * I) := by push_cast; ring
  have hadd : ∀ ζ ∈ Hp, ζ + 2 * π * I ∈ Hp := fun ζ hζ => by have := Hp_add hζ 1; rwa [← h2] at this
  have hexp : ∀ ζ : ℂ, exp (-(ζ + 2 * π * I)) = exp (-ζ) := fun ζ => by rw [neg_add, exp_add,
      exp_neg (2 * π * I), exp_two_pi_mul_I, inv_one, mul_one]
  -- the punctured disk and its lift
  set g : ℂ → ℂ := fun ζ => w + r * exp (-ζ) with hg
  have hgm : MapsTo g Hp Y := fun ζ hζ => by
    have h3 := Hp_exp hζ
    refine hrY _ ?_ fun h => ?_
    · rw [mem_ball_iff_norm]; simp only [hg]; rw [add_sub_cancel_left, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hr.le]
      have := mem_ball_zero_iff.1 h3.1; nlinarith
    · simp only [hg] at h; exact mul_ne_zero hrc h3.2 (by simpa using h)
  have hgd : Differentiable ℂ g := by fun_prop
  have h1p : (1 : ℂ) ∈ Hp := by change (0 : ℝ) < (1 : ℂ).re; rw [one_re]; exact one_pos
  obtain ⟨a, ha, hPa⟩ := hP.surj hYo hYc.isPreconnected _ (hgm h1p)
  obtain ⟨Φ, f1, f2, f3, -⟩ := hP.lift_convex hYo Hp_convex hgd.continuous.continuousOn hgm h1p
      (mem_ball1.1 ha) hPa
  have f2 : MapsTo Φ Hp (ball 0 1) := fun ζ hζ => mem_ball1.2 (f2 ζ hζ)
  have hPs : ∀ z ∈ ball (0 : ℂ) 1, HasStrictDerivAt P (deriv P z) z := fun z hz =>
      (hP.diff.analyticAt (isOpen_ball.mem_nhds hz)).hasStrictDerivAt
  have fd : DifferentiableOn ℂ Φ Hp := differentiableOn_of_lift (p := P) (f := g)
      Hp_open hgd.differentiableOn f1 f3 fun ζ hζ => ⟨_, hP.deriv_ne _ (f2 hζ), hPs _ (f2 hζ)⟩
  have h1p' := hadd 1 h1p
  have hab : P (Φ (1 + 2 * π * I)) = P (Φ 1) := by rw [f3 _ h1p', f3 _ h1p]; simp only [hg]; rw
      [hexp]
  obtain ⟨T, k1, k2, k3, k4⟩ := hP.lift P hP.diff hP.maps _ (f2 h1p) _ (f2 h1p') hab
  obtain ⟨S', l1, l2, l3, l4⟩ := hP.lift P hP.diff hP.maps _ (f2 h1p') _ (f2 h1p) hab.symm
  have hA : MLC.Ident.Aut T S' := by
    refine ⟨k1, k2, l1, l2, ?_, ?_⟩
    · exact hP.lift_unique (F := fun z => S' (T z)) (G := fun z => z) (l1.comp k1 k2)
        differentiableOn_id (fun z hz => l2 (k2 hz))
        (fun z hz => by rw [l3 _ (k2 hz), k3 z hz]) (f2 h1p) (by simp only [k4, l4])
    · exact hP.lift_unique (F := fun z => T (S' z)) (G := fun z => z) (k1.comp l1 l2)
        differentiableOn_id (fun z hz => k2 (l2 hz))
        (fun z hz => by rw [k3 _ (l2 hz), l3 z hz]) (f2 h1p') (by simp only [k4, l4])
  have hT : ∀ ζ ∈ Hp, Φ (ζ + 2 * π * I) = T (Φ ζ) := by
    refine lift_eq (S := Hp) Hp_convex.isPreconnected (q := P) (f1.comp (by fun_prop) hadd)
        (k1.continuousOn.comp f1 f2) (fun ζ hζ => hP.inj_near (mem_ball1.1 (f2 (hadd ζ hζ))))
        (fun ζ hζ => ?_) h1p k4.symm
    rw [f3 _ (hadd ζ hζ), k3 _ (f2 hζ), f3 ζ hζ]; simp only [hg]; rw [hexp]
  have hfix := deck_no_fixed_point hP hw fd f2 f3 k1 k2 k3 hT
  -- the strip
  obtain ⟨J, hJ, χ, ξ, a1, a2, a3, a4, a5, a6, a7, -⟩ := exists_strip hA hfix
  have haddJ : ∀ s ∈ re ⁻¹' J, s + 2 * π * I ∈ re ⁻¹' J := fun s hs => by
    have : (s + 2 * π * I).re = s.re := by simp
    rw [mem_preimage, this]; exact hs
  have hξT : ∀ z ∈ ball (0 : ℂ) 1, ξ (T z) = ξ z + 2 * π * I := fun z hz => by
    have h1 := a7 _ (a4 hz)
    rw [a6 z hz] at h1
    rw [← h1, a5 _ (haddJ _ (a4 hz))]
  set ψ : ℂ → ℂ := fun ζ => ξ (Φ ζ) with hψ
  have ψd : DifferentiableOn ℂ ψ Hp := a3.comp fd f2
  have ψm : ∀ ζ ∈ Hp, (ψ ζ).re ∈ J := fun ζ hζ => a4 (f2 hζ)
  have ψp : ∀ ζ ∈ Hp, ψ (ζ + 2 * π * I) = ψ ζ + 2 * π * I := fun ζ hζ => by simp only [hψ]; rw [hT
      ζ hζ, hξT _ (f2 hζ)]
  have hE : ∀ ζ ∈ Hp, exp (-ψ (ζ + 2 * π * I)) = exp (-ψ ζ) := fun ζ hζ => by rw [ψp ζ hζ, hexp]
  -- the exponential of the lift, if the strip is on the right
  have hright : J ⊆ Ioi 0 → ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧ (∀ ζ ∈ Hp, F (exp (-ζ))
      = exp (-ψ ζ)) ∧ F 0 = 0 ∧ deriv F 0 ≠ 0 := fun hJ0 => by
    obtain ⟨F, F1, F2⟩ := descend' (f := fun ζ => exp (-ψ ζ)) ψd.neg.cexp hE fun ζ hζ => by
      rw [Complex.norm_exp, neg_re]; exact (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (hJ0 (ψm ζ
          hζ)))).le
    obtain ⟨m, g', m1, m2, m3, m4⟩ := order_eq (σ := 1) (k := fun ζ => ζ - ψ ζ) F1
        (continuousOn_id.sub ψd.continuousOn) (fun ζ hζ => by rw [ψp ζ hζ]; ring)
      fun ζ hζ => by rw [F2 ζ hζ]; congr 1; push_cast; ring
    obtain rfl : m = 1 := by exact_mod_cast m1
    have m5 : F =ᶠ[𝓝 0] fun v => v * g' v := by filter_upwards [m4] with v hv; rw [hv, pow_one]
    refine ⟨F, F1, F2, by rw [m5.eq_of_nhds, zero_mul], ?_⟩
    have h3 := (hasDerivAt_id (0 : ℂ)).mul m2.differentiableAt.hasDerivAt
    have h4 := (h3.congr_of_eventuallyEq m5).deriv
    rw [h4]; simpa using m3
  obtain rfl : J = Ioi 0 := by
    rcases hJ with ⟨h, h0, rfl⟩ | rfl | rfl
    · exfalso
      obtain ⟨F, F1, F2, F3, -⟩ := hright Ioo_subset_Ioi_self
      have h3 : Real.exp (-h) ≤ ‖F 0‖ := by
        refine ge_of_tendsto ((F1.differentiableAt (ball_mem_nhds 0
            one_pos)).continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds : Tendsto (fun v =>
            ‖F v‖) (𝓝[≠] 0) _) ?_
        have hpb : ball (0 : ℂ) 1 \ {0} ∈ 𝓝[≠] (0 : ℂ) :=
          by rw [sdiff_eq, inter_comm]; exact inter_mem_nhdsWithin _ (ball_mem_nhds 0 one_pos)
        filter_upwards [hpb] with v hv
        obtain ⟨e1, e2⟩ := Hp_log hv
        rw [← e2, F2 _ e1, Complex.norm_exp, neg_re]
        exact Real.exp_le_exp.2 (neg_le_neg (ψm _ e1).2.le)
      rw [F3, norm_zero] at h3; exact absurd (Real.exp_pos (-h)) (not_lt.2 h3)
    · rfl
    · exfalso
      obtain ⟨F, F1, F2⟩ := descend' (f := fun ζ => exp (ψ ζ)) ψd.cexp (fun ζ hζ => by rw [ψp ζ
          hζ, exp_add, exp_two_pi_mul_I, mul_one]) fun ζ hζ => by
        rw [Complex.norm_exp]; exact (Real.exp_lt_one_iff.2 (ψm ζ hζ)).le
      obtain ⟨m, -, m1, -⟩ := order_eq (σ := -1) (k := fun ζ => ψ ζ - ζ) F1 (ψd.continuousOn.sub
          continuousOn_id) (fun ζ hζ => by rw [ψp ζ hζ]; ring)
        fun ζ hζ => by rw [F2 ζ hζ]; congr 1; push_cast; ring
      omega
  obtain ⟨F, F1, F2, F3, F4⟩ := hright subset_rfl
  have hJH : (re ⁻¹' Ioi 0 : Set ℂ) = Hp := rfl
  rw [hJH] at a1 a2 a4 a5 a7
  -- the covering
  set q : ℂ → ℂ := fun s => P (χ s) with hq
  have qd : DifferentiableOn ℂ q Hp := hP.diff.comp a1 a2
  have qp : ∀ s ∈ Hp, q (s + 2 * π * I) = q s := fun s hs => by simp only [hq]; rw [a7 s hs,
      k3 _ (a2 hs)]
  have qψ : ∀ ζ ∈ Hp, q (ψ ζ) = w + r * exp (-ζ) := fun ζ hζ => by simp only [hq, hψ]; rw [a6 _ (f2
    hζ), f3 ζ hζ]
  have qinj : ∀ s ∈ Hp, ∃ V, IsOpen V ∧ s ∈ V ∧ InjOn q V := fun s hs => by
    obtain ⟨V, v1, v2, v3⟩ := hP.inj_near (mem_ball_zero_iff.1 (a2 hs))
    refine ⟨Hp ∩ χ ⁻¹' V, a1.continuousOn.isOpen_inter_preimage Hp_open v1, ⟨hs, v2⟩,
        fun a ha b hb h => ?_⟩
    rw [← a5 a ha.1, ← a5 b hb.1, v3 ha.2 hb.2 h]
  obtain ⟨p₀, p1, p2⟩ := descend qd qp
  -- the chart near the puncture
  have hFs : HasStrictDerivAt F (deriv F 0) 0 := (F1.analyticAt (ball_mem_nhds 0
      one_pos)).hasStrictDerivAt
  have hFm : map F (𝓝 0) = 𝓝 0 := by have := hFs.map_nhds_eq F4; rwa [F3] at this
  have hpF : ∀ v ∈ ball (0 : ℂ) 1 \ {0}, p₀ (F v) = w + r * v := fun v hv => by
    obtain ⟨e1, e2⟩ := Hp_log hv
    rw [← e2, F2 _ e1, p2 _ (ψm _ e1), qψ _ e1]
  have hlim : Tendsto (update p₀ 0 w) (𝓝 0) (𝓝 w) := by
    rw [← hFm, tendsto_map'_iff]
    have h3 : Tendsto (fun v : ℂ => w + r * v) (𝓝 0) (𝓝 w) := by
      have : Tendsto (fun v : ℂ => w + r * v) (𝓝 0) (𝓝 (w + r * 0)) := (by fun_prop : Continuous
          fun v : ℂ => w + r * v).tendsto 0
      rwa [mul_zero, add_zero] at this
    refine h3.congr' ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with v hv
    rcases eq_or_ne v 0 with rfl | hne
    · rw [comp_apply, F3, update_self, mul_zero, add_zero]
    · obtain ⟨e1, e2⟩ := Hp_log ⟨hv, hne⟩
      have : F v ≠ 0 := by rw [← e2, F2 _ e1]; exact exp_ne_zero _
      rw [comp_apply, update_of_ne this, hpF v ⟨hv, hne⟩]
  have hpd : DifferentiableOn ℂ (update p₀ 0 w) (ball 0 1) := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds 0
        one_pos)).1 ⟨p1.congr fun v hv => update_of_ne hv.2 _ _, ?_⟩
    rw [ContinuousAt, update_self]; exact hlim
  refine ⟨q, update p₀ 0 w, qd, fun s hs => hP.maps (a2 hs), fun y hy => ?_, qinj,
      fun y ρ hb y₀ hy₀ a ha h => ?_, hpd, update_self _ _ _, fun h => ?_, fun s hs => by rw
      [update_of_ne (exp_ne_zero _), p2 s hs]⟩
  · obtain ⟨x, hx, rfl⟩ := hP.surj hYo hYc.isPreconnected y hy
    exact ⟨_, a4 hx, by simp only [hq]; rw [a6 x hx]⟩
  · obtain ⟨G, k1, k2, k3, k4⟩ := hP.lift_convex hYo (convex_ball y ρ) (g := fun v => v)
      continuousOn_id hb hy₀ (mem_ball_zero_iff.1 (a2 ha)) h
    have k2 : ∀ v ∈ ball y ρ, G v ∈ ball (0 : ℂ) 1 := fun v hv => mem_ball_zero_iff.2 (k2 v hv)
    exact ⟨fun v => ξ (G v), a3.continuousOn.comp k1 k2, fun v hv => a4 (k2 v hv),
        fun v hv => by simp only [hq]; rw [a6 _ (k2 v hv), k3 v hv], by beta_reduce; rw [k4,
        a5 a ha]⟩
  · have h3 := (hpd.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt
    rw [h] at h3
    have h4 := HasDerivAt.comp (h₂ := update p₀ 0 w) 0 (by rw [F3]; exact h3) hFs.hasDerivAt
    have h5 : HasDerivAt (fun v : ℂ => w + r * v) (r * 1) 0 := ((hasDerivAt_id (0 : ℂ)).const_mul
        (r : ℂ)).const_add w
    have h6 : (fun v : ℂ => w + r * v) =ᶠ[𝓝 0] update p₀ 0 w ∘ F := by
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with v hv
      rcases eq_or_ne v 0 with rfl | hne
      · rw [comp_apply, F3, update_self, mul_zero, add_zero]
      · obtain ⟨e1, e2⟩ := Hp_log ⟨hv, hne⟩
        have : F v ≠ 0 := by rw [← e2, F2 _ e1]; exact exp_ne_zero _
        rw [comp_apply, update_of_ne this, hpF v ⟨hv, hne⟩]
    have h7 := (h4.congr_of_eventuallyEq h6).unique h5
    rw [zero_mul, mul_one] at h7; exact hrc h7.symm

/-- **The field `chart` of `Cusp.Uniformization`** from `PlaneUnif` -/
theorem cuspChart (hU : PlaneUnif) :
    ∀ E : Set ℂ, E.Finite → E.Nontrivial → ∀ e ∈ E, ∃ pe, CuspChart E e pe :=
  by
  intro E hE hEn e he
  have hYo : IsOpen Eᶜ := hE.isClosed.isOpen_compl
  have hYc : IsConnected Eᶜ :=
    hE.countable.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)
  have hpu : ∀ᶠ z in 𝓝[≠] e, z ∈ Eᶜ :=
    by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [(hE.subset sdiff_subset :
            (E \ { e }).Finite).isClosed.isOpen_compl.mem_nhds
        (fun h => h.2 rfl)] with
      z hz hne h using hz ⟨h, hne⟩
  obtain ⟨b, hb, hbe⟩ := hEn.exists_ne e
  obtain ⟨q, pe, C⟩ := exists_cuspF hU hYo hYc (fun h => h he) hpu ⟨b, hbe, fun h => h hb⟩
  have hDo : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hr : range (Subtype.val : ↥(ball (0 : ℂ) 1 \ {0}) → ℂ) = ball 0 1 \ {0} :=
    Subtype.range_val
  refine ⟨pe, C.diff, C.zero, C.deriv_ne, fun t ht h0 => ?_, ?_⟩
  · obtain ⟨e1, e2⟩ := Hp_log ⟨ht, h0⟩
    rw [← e2, C.eq _ e1]; exact C.maps e1
  refine
    covOn (hDo.isOpenEmbedding_subtypeVal) (P := pe)
      (by rw [hr]; exact C.diff.continuousOn.mono sdiff_subset) hYo ?_ ?_ ?_
  · rw [hr]; intro t ht
    obtain ⟨e1, e2⟩ := Hp_log ht
    have h1 := (C.diff.analyticAt (isOpen_ball.mem_nhds ht.1)).hasStrictDerivAt
    have h2 : deriv pe t ≠ 0 := fun h =>
      by
      obtain ⟨V, v1, v2, v3⟩ := C.inj _ e1
      have h3 :=
        MLC.Koebe.deriv_ne_zero_of_injOn (v1.inter Hp_open) (C.qd.mono inter_subset_right)
          (v3.mono inter_subset_left) ⟨v2, e1⟩
      have h4 : HasDerivAt (fun s : ℂ => exp (-s)) (exp (-(-log t)) * -1) (-log t) :=
        (hasDerivAt_neg (-log t)).cexp
      have h5 := HasDerivAt.comp (h₂ := pe) (-log t) (by rw [e2]; exact h1.hasDerivAt) h4
      rw [h, zero_mul] at h5
      exact
        h3
          (h5.congr_of_eventuallyEq
              (by
                filter_upwards [Hp_open.mem_nhds e1] with s hs using
                  (C.eq s hs).symm)).deriv
    have h3 := h1.hasStrictFDerivAt_equiv h2
    exact
      ⟨_, (h3.toOpenPartialHomeomorph pe).open_source,
        h3.mem_toOpenPartialHomeomorph_source, (h3.toOpenPartialHomeomorph pe).injOn⟩
  · rw [hr]; intro y hy
    obtain ⟨s, hs, rfl⟩ := C.surj y hy
    exact ⟨_, Hp_exp hs, C.eq s hs⟩
  · rw [hr]; intro y ρ _ hb y₀ hy₀ a ha h
    obtain ⟨e1, e2⟩ := Hp_log ha
    obtain ⟨G, k1, k2, k3, k4⟩ := C.lift y ρ hb y₀ hy₀ _ e1 (by rw [← C.eq _ e1, e2, h])
    exact
      ⟨fun v => exp (-G v), k1.neg.cexp, fun v hv => Hp_exp (k2 hv), fun v hv => by
        rw [C.eq _ (k2 hv), k3 v hv], by beta_reduce; rw [k4, e2]⟩

/-- **`FinOrb.CuspUniformization`** from `PlaneUnif` -/
theorem cuspUniformization (hU : PlaneUnif) : FinOrb.CuspUniformization :=
  by
  intro Y w hYo hYc hw hpu hb
  obtain ⟨q, pe, C⟩ := exists_cuspF hU hYo hYc hw hpu hb
  have hn : (-(2 * π * I) : ℂ) ≠ 0 := neg_ne_zero.2 two_pi_I_ne_zero
  have hre : ∀ z : ℂ, (-(2 * π * I) * z).re = 2 * π * z.im := fun z => by simp
  have hm : ∀ z : ℂ, 0 < z.im → -(2 * π * I) * z ∈ Hp := fun z hz => by
    change 0 < (_ : ℂ).re; rw [hre]; positivity
  have hm' : ∀ s ∈ Hp, 0 < (s / -(2 * π * I)).im := fun s hs =>
    by
    have h1 := hre (s / -(2 * π * I))
    rw [mul_div_cancel₀ _ hn] at h1
    have hs : 0 < s.re := hs
    rw [h1] at hs; exact pos_of_mul_pos_right hs (by positivity)
  have hr : range ((↑) : UpperHalfPlane → ℂ) = {z : ℂ | 0 < z.im} :=
    by
    ext z; constructor
    · rintro ⟨τ, rfl⟩; exact τ.im_pos
    · exact fun hz => ⟨⟨z, hz⟩, rfl⟩
  have hQd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ (fun z => q (-(2 * π * I) * z)) z :=
    fun z hz =>
    DifferentiableAt.comp (g := q) (f := fun z => -(2 * π * I) * z) z
      (C.qd.differentiableAt (Hp_open.mem_nhds (hm z hz))) (by fun_prop)
  refine
    ⟨fun τ => q (-(2 * π * I) * τ),
      ⟨FinOrb.hol_of (g := fun z => q (-(2 * π * I) * z)) (fun τ => hQd τ τ.im_pos) fun _ =>
          rfl,
        ?_, fun τ => C.maps (hm τ τ.im_pos), fun y hy => ?_⟩,
      pe, C.diff, C.zero, C.deriv_ne, fun τ => ?_⟩
  · refine
      covOn UpperHalfPlane.isOpenEmbedding_coe (P := fun z => q (-(2 * π * I) * z))
        (by rw [hr]; exact fun z hz => (hQd z hz).continuousAt.continuousWithinAt) hYo ?_ ?_
        ?_
    · rw [hr]; intro z hz
      obtain ⟨V, v1, v2, v3⟩ := C.inj _ (hm z hz)
      exact
        ⟨(fun z => -(2 * π * I) * z) ⁻¹' V, v1.preimage (by fun_prop), v2,
          fun a ha b hb h => mul_left_cancel₀ hn (v3 ha hb h)⟩
    · rw [hr]; intro y hy
      obtain ⟨s, hs, rfl⟩ := C.surj y hy
      exact ⟨_, hm' s hs, by rw [mul_div_cancel₀ _ hn]⟩
    · rw [hr]; intro y ρ _ hb y₀ hy₀ a ha h
      obtain ⟨G, k1, k2, k3, k4⟩ := C.lift y ρ hb y₀ hy₀ _ (hm a ha) h
      exact
        ⟨fun v => G v / -(2 * π * I), k1.div_const _, fun v hv => hm' _ (k2 hv), fun v hv =>
          by beta_reduce; rw [mul_div_cancel₀ _ hn, k3 v hv], by beta_reduce; rw [k4,
              mul_div_cancel_left₀ _ hn]⟩
  · obtain ⟨s, hs, rfl⟩ := C.surj y hy
    exact ⟨⟨_, hm' s hs⟩, by rw [UpperHalfPlane.coe_mk, mul_div_cancel₀ _ hn]⟩
  · rw [← C.eq _ (hm τ τ.im_pos)]; congr 1; unfold FinOrb.ee; congr 1; ring

end MLC.PlaneRest
