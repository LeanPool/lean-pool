/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.YzT
public import LeanPool.MandelbrotLocalConnectivity.HybridCharts

/-! # Tools for the transversality at a primitive copy (`Ly.TransverseB`)

Paper proof: `notes-review/Lyubich99-plan.md`, P11.
* `simple_lim`: a bounded pointwise limit of functions with at most one zero, which is simple, has
  a simple zero if the zero is isolated (Hurwitz, with multiplicity);
* `fin_words`, `near_word`: finitely many words have a given period; near a point of a copy only
  this copy has its period;
* `iter_zero`: a quadratic-like map of the class of a center has a periodic critical point;
* `orb`: a perturbation of second order does not change the derivative of the critical orbit. -/

public section

open Set Filter Topology Metric

noncomputable section
namespace MLC.Ly
open MLC.HC

/-! ## Limits of functions with one simple zero -/

/-- **Hurwitz with multiplicity**, for a bounded pointwise limit -/
lemma simple_lim {F : ℕ → ℂ → ℂ} {F₀ : ℂ → ℂ} {C : ℝ}
    (hF : ∀ n, DifferentiableOn ℂ (F n) (ball 0 1)) (hF₀ : DifferentiableOn ℂ F₀ (ball 0 1))
    (hC : ∀ n, ∀ u ∈ ball (0 : ℂ) 1, ‖F n u‖ ≤ C)
    (hl : ∀ u ∈ ball (0 : ℂ) 1, Tendsto (fun n => F n u) atTop (𝓝 (F₀ u)))
    (h1 :
      ∀ᶠ n in atTop,
        Yoc.One (F n) (ball 0 1) ∧ ∀ u ∈ ball (0 : ℂ) 1, F n u = 0 → ‖u‖ < 1 / 2)
    (h2 : ∀ u ∈ ball (0 : ℂ) 1, F₀ u = 0 → u = 0) (h0 : F₀ 0 = 0) : deriv F₀ 0 ≠ 0 :=
  by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0 (mem_ball_self one_pos))
  have hlip :
    ∀ n,
      ∀ u ∈ ball (0 : ℂ) (3 / 4),
        ∀ v ∈ ball (0 : ℂ) (3 / 4), ‖F n u - F n v‖ ≤ 4 * C * ‖u - v‖ :=
    fun n u hu v hv =>
    by
    have hs : ball (0 : ℂ) (3 / 4) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
    refine
      (convex_ball (0 : ℂ) (3 / 4)).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => (hF n).differentiableAt (isOpen_ball.mem_nhds (hs hz)))
        (fun z hz => ?_) hv hu
    have hz' := mem_ball_zero_iff.1 hz
    have hsub : closedBall z (1 / 4) ⊆ ball 0 1 := fun w hw =>
      by
      rw [mem_closedBall_iff_norm] at hw; rw [mem_ball_zero_iff]
      have := norm_add_le (w - z) z; rw [sub_add_cancel] at this; linarith
    have :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := F n) (c := z)
        (by norm_num : (0 : ℝ) < 1 / 4) (((hF n).mono hsub).diffContOnCl_ball subset_rfl)
        (fun w hw => hC n w (hsub (sphere_subset_closedBall hw)))
    linarith [this, show C / (1 / 4) = 4 * C by ring]
  have hlip0 :
    ∀ u ∈ ball (0 : ℂ) (3 / 4),
      ∀ v ∈ ball (0 : ℂ) (3 / 4), ‖F₀ u - F₀ v‖ ≤ 4 * C * ‖u - v‖ :=
    fun u hu v hv =>
    le_of_tendsto
      ((hl u (ball_subset_ball (by norm_num) hu)).sub
          (hl v (ball_subset_ball (by norm_num) hv))).norm
      (Eventually.of_forall fun n => hlip n u hu v hv)
  have hsp : sphere (0 : ℂ) (1 / 2) ⊆ ball 0 (3 / 4) := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz; rw [mem_ball_zero_iff, hz]; norm_num
  have hu : TendstoUniformlyOn F F₀ atTop (sphere 0 (1 / 2)) :=
    by
    rw [←
      tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_sphere _ _),
      Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε z hz
    have hK : 0 < 4 * C + 1 := by linarith
    refine
      ⟨ball z (ε / 3 / (4 * C + 1)) ∩ sphere 0 (1 / 2),
        inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity)))
          self_mem_nhdsWithin,
        ?_⟩
    filter_upwards [Metric.tendsto_nhds.1 (hl z (ball_subset_ball (by norm_num) (hsp hz)))
        (ε / 3) (by positivity)] with
      n hn w hw
    have a1 := hlip n w (hsp hw.2) z (hsp hz)
    have a2 := hlip0 w (hsp hw.2) z (hsp hz)
    have a3 : 4 * C * ‖w - z‖ ≤ ε / 3 :=
      by
      have := (mem_ball_iff_norm.1 hw.1).le
      rw [le_div_iff₀ hK] at this
      nlinarith [norm_nonneg (w - z)]
    rw [dist_eq_norm] at hn ⊢
    have e : F₀ w - F n w = (F₀ w - F₀ z) - (F n w - F n z) - (F n z - F₀ z) := by ring
    rw [e]
    have b1 := norm_sub_le ((F₀ w - F₀ z) - (F n w - F n z)) (F n z - F₀ z)
    have b2 := norm_sub_le (F₀ w - F₀ z) (F n w - F n z)
    linarith
  have hsub : closedBall (0 : ℂ) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have z0 : ∀ u ∈ ball (0 : ℂ) 1, F₀ u = 0 → ‖u‖ < 1 / 2 := fun u hu h => by
    rw [h2 u hu h, norm_zero]; norm_num
  have h3 :=
    TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq
      ((hF₀.analyticOnNhd isOpen_ball).mono hsub)
      (Eventually.of_forall fun n => ((hF n).analyticOnNhd isOpen_ball).mono hsub) hu
      (fun z hz h4 => by
        have := z0 z (hsub (sphere_subset_closedBall hz)) h4
        rw [mem_sphere_zero_iff_norm.1 hz] at this; exact lt_irrefl _ this)
  obtain ⟨n, ⟨h4, h5⟩, h6⟩ := (h1.and h3).exists
  have h7 := (Yoc.cnt_one (by norm_num) (by norm_num) (hF n) h5).2 h4
  rw [Yoc.cnt_eq (by norm_num) h5, h6, ← Yoc.cnt_eq (by norm_num) z0] at h7
  exact
    ((Yoc.cnt_one (by norm_num) (by norm_num) hF₀ z0).1 h7).2 0 (mem_ball_self one_pos) h0

/-! ## Words of a given period -/

section
variable {T : TuningData}

/-- finitely many words have a given period -/
lemma fin_words (hF : ∀ n, {i : T.P | T.period i = n}.Finite) (p : ℕ) :
    {v : List T.P | T.wordPeriod v = p}.Finite := by
  induction p using Nat.strong_induction_on with
  | _ p
    ih =>
    have hS : {i : T.P | T.period i ≤ p}.Finite :=
      by
      refine ((Set.finite_Iic p).biUnion fun n _ => hF n).subset fun i hi => ?_
      simp only [mem_iUnion]; exact ⟨T.period i, hi, rfl⟩
    refine
      ((finite_singleton []).union
            (hS.biUnion (t := fun i =>
              (List.cons i) '' {v | T.wordPeriod v = p / T.period i ∧ p / T.period i < p})
              fun i _ => ?_)).subset
        fun v hv => ?_
    · by_cases h : p / T.period i < p
      · exact Set.Finite.image _ ((ih _ h).subset fun v hv => hv.1)
      · exact Set.Finite.image _ (finite_empty.subset fun v hv => h hv.2)
    · cases v with
      | nil => exact .inl rfl
      | cons i v =>
        right
        have hv : T.wordPeriod (i :: v) = p := hv
        have e : T.wordPeriod (i :: v) = T.period i * T.wordPeriod v := by
          simp [TuningData.wordPeriod]
        have h2 := T.two_le_period i
        have h3 := T.one_le_wordPeriod v
        have h4 : p / T.period i = T.wordPeriod v :=
          by rw [← hv, e]; exact Nat.mul_div_cancel_left _ (by omega)
        simp only [mem_iUnion]
        refine ⟨i, ?_, v, ⟨h4.symm, ?_⟩, rfl⟩
        · change T.period i ≤ p
          rw [← hv, e]; nlinarith
        · rw [h4, ← hv, e]; nlinarith

/-- two copies of equal period with a common point are equal -/
lemma word_eq' {v v' : List T.P} {m : M} (hp : T.wordPeriod v = T.wordPeriod v')
    (h : m ∈ T.copy v) (h' : m ∈ T.copy v') : v = v' :=
  by
  have key : ∀ {v v' : List T.P}, T.wordPeriod v = T.wordPeriod v' → v <+: v' → v = v' :=
    by
    rintro v _ h ⟨t, rfl⟩
    cases t with
    | nil => simp
    | cons j t =>
      exfalso
      have h1 :
        T.wordPeriod (v ++ j :: t) = T.wordPeriod v * (T.period j * T.wordPeriod t) := by
        simp [TuningData.wordPeriod]
      have h2 := T.two_le_period j
      have h3 := T.one_le_wordPeriod t
      have h4 := T.one_le_wordPeriod v
      have h5 : 2 ≤ T.period j * T.wordPeriod t := by nlinarith
      rw [h1] at h; nlinarith
  rcases T.prefix_or_prefix h h' with h | h
  · exact key hp h
  · exact (key hp.symm h).symm

/-- **near a point of a copy only this copy has its period** -/
lemma near_word (hF : ∀ n, {i : T.P | T.period i = n}.Finite) (w : List T.P) (i : T.P)
    (y₀ : M) :
    ∀ᶠ c in 𝓝 (pt T w i y₀),
      ∀ (w' : List T.P) (i' : T.P) (y : M),
        per T w' i' = per T w i → c = pt T w' i' y → c = pt T w i y :=
  by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  have h1 :
    ∀ v ∈ {v : List T.P | T.wordPeriod v = per T w i},
      ∀ᶠ c in 𝓝 (pt T w i y₀), c ∈ Subtype.val '' T.copy v → v = w ++ [i] :=
    fun v hv => by
    by_cases h : v = w ++ [i]
    · exact Eventually.of_forall fun _ _ => h
    · have hc : IsClosed (Subtype.val '' T.copy v : Set ℂ) :=
        ((isCompact_range (T.continuous_comp v)).image continuous_subtype_val).isClosed
      refine
        (hc.isOpen_compl.mem_nhds ?_ |> fun k =>
              (show ∀ᶠ c in 𝓝 (pt T w i y₀), c ∈ (Subtype.val '' T.copy v : Set ℂ)ᶜ from
                k)).mono
          fun c hc h2 => absurd h2 hc
      rintro ⟨m, hm, e⟩
      have e : m = T.comp (w ++ [i]) y₀ := Subtype.ext e
      exact h (word_eq' hv hm (e ▸ mem_range_self _))
  filter_upwards [(fin_words hF (per T w i)).eventually_all.2 h1] with c hc w' i' y hp he
  have := hc (w' ++ [i']) hp ⟨_, mem_range_self y, he.symm⟩
  rw [he, pt, this]; rfl

end

/-! ## The class of a center -/

/-- the conjugacy maps the critical point to the critical point -/
lemma conj_zero {g h : ℂ → ℂ} {U' U N : Set ℂ} {y : ℂ} (hq : QL g U' U) (hN : IsOpen N)
    (h0 : (0 : ℂ) ∈ N) (hg0 : g 0 ∈ N) (hc : ContinuousOn h N) (hi : InjOn h N)
    (he : ∀ z ∈ N, g z ∈ N → h (g z) = f y (h z)) : h 0 = 0 :=
  by
  have hgc : ContinuousAt g 0 :=
    (hq.diff.differentiableAt (hq.isOpen.mem_nhds hq.zero_mem)).continuousAt
  obtain ⟨⟨ψ, φ, hψ, hφ, hψφ⟩, -⟩ := hq
  have hψc : ContinuousAt ψ 0 :=
    (hψ.diff.differentiableAt (ball_mem_nhds 0 one_pos)).continuousAt
  have hhc : ContinuousAt h (ψ 0) := by rw [hψ.zero]; exact hc.continuousAt (hN.mem_nhds h0)
  have hgc' : ContinuousAt g (ψ 0) := by rwa [hψ.zero]
  have e1 : ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ ball (0 : ℂ) 1 ∧ ψ t ∈ N ∧ g (ψ t) ∈ N := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos,
      hψc.eventually_mem (hN.mem_nhds (by rwa [hψ.zero])),
      (hgc'.comp hψc).eventually_mem
        (hN.mem_nhds (by rwa [Function.comp_apply, hψ.zero]))] with
      t a b c using ⟨a, b, c⟩
  have hneg : Tendsto (fun t : ℂ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℂ)).tendsto 0
  have e3 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), h (ψ t) = -h (ψ (-t)) :=
    by
    filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds (hneg.eventually e1),
      self_mem_nhdsWithin] with t ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ ht
    have e : g (ψ t) = g (ψ (-t)) := by rw [hψφ t a1, hψφ _ a2, neg_sq]
    have h8 := he _ b1 c1
    rw [e, he _ b2 c2] at h8
    simp only [f, add_left_inj] at h8
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h8 with h9 | h9
    · have := hψ.inj a2 a1 (hi b2 b1 h9)
      exact absurd (self_eq_neg.1 this.symm) ht
    · rw [h9, neg_neg]
  have t1 : Tendsto (fun t => h (ψ t)) (𝓝 0) (𝓝 (h 0)) := by have := (hhc.comp hψc).tendsto; rwa
      [Function.comp_apply, hψ.zero] at this
  have h3 :=
    tendsto_nhds_unique (t1.mono_left nhdsWithin_le_nhds)
      (((t1.comp hneg).neg.mono_left nhdsWithin_le_nhds).congr'
        (e3.mono fun t ht => ht.symm))
  exact self_eq_neg.1 h3

/-- a quadratic-like map of the class of a center has a periodic critical point -/
lemma iter_zero {g : ℂ → ℂ} {U' U : Set ℂ} {y : ℂ} (hq : QL g U' U) (h : Cls y g U') {n : ℕ}
    (hn : (f y)^[n] 0 = 0) : g^[n] 0 = 0 :=
  by
  obtain ⟨hK, -, N, h, H, h1, h2, h3, h4, -, -, h7, -, -⟩ := h
  have hK' : ∀ k, g^[k] 0 ∈ Kf g U' := fun k => by
    induction k with
    | zero => exact hK
    | succ k ih => rw [Function.iterate_succ_apply']; exact Kf_maps ih
  have h0 := conj_zero hq h1 (h2 hK) (h2 (hK' 1)) h3 h4 h7
  have key : ∀ k, h (g^[k] 0) = (f y)^[k] 0 := fun k => by
    induction k with
    | zero => exact h0
    | succ k ih =>
      have := hK' (k + 1)
      rw [Function.iterate_succ_apply'] at this ⊢
      rw [h7 _ (h2 (hK' k)) (h2 this), ih, Function.iterate_succ_apply']
  exact h4 (h2 (hK' n)) (h2 hK) (by rw [key, hn, h0])

/-! ## Critical orbits -/

/-- a perturbation of second order does not change the derivative of the critical orbit -/
lemma orb {R : ℂ → ℂ → ℂ} {φ e : ℂ → ℂ} {c₁ : ℂ} (h0 : φ c₁ = 0) (h1 : HasDerivAt φ 0 c₁)
    (hR : ∀ k, DifferentiableAt ℂ (fun q : ℂ × ℂ => R q.1 q.2) (c₁, (R c₁)^[k] 0))
    (he : ∀ k, DifferentiableAt ℂ e ((R c₁)^[k] 0)) (k : ℕ) :
    (fun z => R c₁ z + φ c₁ * e z)^[k] 0 = (R c₁)^[k] 0 ∧
      ∃ d,
        HasDerivAt (fun c => (fun z => R c z + φ c * e z)^[k] 0) d c₁ ∧
          HasDerivAt (fun c => (R c)^[k] 0) d c₁ :=
  by
  induction k with
  | zero => exact ⟨rfl, 0, hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  | succ k ih =>
    obtain ⟨e1, d, d1, d2⟩ := ih
    refine
      ⟨by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e1, h0, zero_mul,
          add_zero],
        ?_⟩
    obtain ⟨L, hL⟩ := hR k
    refine ⟨L (1, d), ?_, ?_⟩
    · simp only [Function.iterate_succ_apply']
      have a1 := ((hasDerivAt_id c₁).prodMk d1)
      have a2 :
        HasDerivAt (fun c => R c ((fun z => R c z + φ c * e z)^[k] 0)) (L (1, d)) c₁ :=
        HasFDerivAt.comp_hasDerivAt (l := fun q : ℂ × ℂ => R q.1 q.2) c₁
          (by simp only [id]; rw [e1]; exact hL) a1
      have a3 : DifferentiableAt ℂ (fun c => e ((fun z => R c z + φ c * e z)^[k] 0)) c₁ :=
        DifferentiableAt.comp (g := e) c₁ (by rw [e1]; exact he k) d1.differentiableAt
      exact (a2.add (h1.mul a3.hasDerivAt)).congr_deriv (by simp [h0])
    · simp only [Function.iterate_succ_apply']
      exact
        HasFDerivAt.comp_hasDerivAt (l := fun q : ℂ × ℂ => R q.1 q.2) c₁ hL
          ((hasDerivAt_id c₁).prodMk d2)

end MLC.Ly
