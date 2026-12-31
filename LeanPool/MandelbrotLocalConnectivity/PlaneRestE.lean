/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PrimModel

/-! ## 8. Locally connected compact sets are locally path connected -/

@[expose] public section

open Set Filter Topology Complex Metric Function

namespace MLC.PlaneRest

/-- `δ`-fine polygonal paths with vertices in `K` -/
inductive Fine (K : Set ℂ) (δ : ℝ) : ∀ {a b : ℂ}, Path a b → Prop
  |
  seg {a b : ℂ} (p : Path a b) (ha : a ∈ K) (hb : b ∈ K) (hd : dist a b < δ)
    (hp : ∀ t, dist (p t) a < δ) : Fine K δ p
  |
  trans {a b c : ℂ} {p : Path a b} {q : Path b c} (hp : Fine K δ p) (hq : Fine K δ q) :
    Fine K δ (p.trans q)

lemma trans_mem {a b c : ℂ} (p : Path a b) (q : Path b c) (t : unitInterval) :
    (∃ s, p.trans q t = p s) ∨ ∃ s, p.trans q t = q s :=
  by
  rw [Path.trans_apply]; split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

lemma Fine.near {K : Set ℂ} {δ : ℝ} {a b : ℂ} {p : Path a b} (h : Fine K δ p) :
    ∀ t, ∃ x ∈ K, dist (p t) x < δ := by
  induction h with
  | seg p ha hb hd hp => exact fun t => ⟨_, ha, hp t⟩
  | trans hp hq h1 h2 =>
    intro t
    rcases trans_mem _ _ t with ⟨s, h⟩ | ⟨s, h⟩ <;> rw [h]
    · exact h1 s
    · exact h2 s

/-- a segment -/
lemma exists_seg {a b : ℂ} {δ : ℝ} (h : dist a b < δ) : ∃ p : Path a b, ∀ t, dist (p t) a < δ := by
  refine ⟨⟨⟨fun t => a + (t : ℝ) * (b - a), by fun_prop⟩, by simp, by simp⟩, fun t => ?_⟩
  change dist (a + ((t : ℝ) : ℂ) * (b - a)) a < δ
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg t.property.1]
  rw [dist_comm, dist_eq_norm] at h
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) t.property.2) h

/-- a connected set contains fine chains -/
lemma chain_of_conn {K S : Set ℂ} (hSK : S ⊆ K) (hS : IsPreconnected S) {δ ε : ℝ}
    (hδ : 0 < δ) {o a b : ℂ} (ho : S ⊆ ball o ε) (ha : a ∈ S) (hb : b ∈ S) :
    ∃ p : Path a b, Fine K δ p ∧ ∀ t, dist (p t) o < ε + δ :=
  by
  let P : ℂ → ℂ → Prop := fun u v => ∃ p : Path u v, Fine K δ p ∧ ∀ t, dist (p t) o < ε + δ
  let Q : ℂ → ℂ → Prop := fun u v => P u v ∧ P v u
  have tr : ∀ {u v w}, P u v → P v w → P u w :=
    by
    rintro u v w ⟨p, p1, p2⟩ ⟨q, q1, q2⟩
    refine ⟨p.trans q, p1.trans q1, fun t => ?_⟩
    rcases trans_mem p q t with ⟨s, h⟩ | ⟨s, h⟩ <;> rw [h]
    · exact p2 s
    · exact q2 s
  have st : ∀ u ∈ S, ∀ v ∈ S, dist u v < δ → P u v := fun u hu v hv h =>
    by
    obtain ⟨p, hp⟩ := exists_seg h
    exact
      ⟨p, .seg p (hSK hu) (hSK hv) h hp, fun t =>
        (dist_triangle _ u _).trans_lt (by linarith [hp t, mem_ball.1 (ho hu)])⟩
  have : Q a b :=
    by
    refine
      hS.induction₂ Q (fun u hu => ?_)
        (fun u v w _ _ _ h1 h2 => ⟨tr h1.1 h2.1, tr h2.2 h1.2⟩)
        (fun u v _ _ h => ⟨h.2, h.1⟩) ha hb
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds u hδ)] with v hv
      h
    exact ⟨st u hu v hv (by rw [dist_comm]; exact h), st v hv u hu h⟩
  exact this.1

/-- uniform local connectivity -/
lemma unif_lc {K : Set ℂ} (hK : IsCompact K) (hL : LocallyConnectedSpace K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0,
      ∀ a ∈ K,
        ∀ b ∈ K, dist a b < δ → ∃ S ⊆ K, IsPreconnected S ∧ a ∈ S ∧ b ∈ S ∧ S ⊆ ball a ε :=
  by
  have h1 :
    ∀ x : K,
      ∃ O : Set ℂ,
        IsOpen O ∧
          (x : ℂ) ∈ O ∧ ∃ S ⊆ K, IsPreconnected S ∧ K ∩ O ⊆ S ∧ S ⊆ ball (x : ℂ) (ε / 2) :=
    fun x =>
    by
    obtain ⟨V, hV, v1, v2, v3⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 hL x
        (Subtype.val ⁻¹' ball (x : ℂ) (ε / 2))
        (continuous_subtypeVal.continuousAt.preimage_mem_nhds
          (ball_mem_nhds _ (by positivity)))
    obtain ⟨O, o1, rfl⟩ := isOpen_induced_iff.1 v1
    exact
      ⟨O, o1, v2, Subtype.val '' (Subtype.val ⁻¹' O), by rintro _ ⟨y, -, rfl⟩; exact y.property,
        v3.isPreconnected.image _ continuous_subtypeVal.continuousOn, fun y hy =>
        ⟨⟨y, hy.1⟩, hy.2, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hV hy⟩
  choose O o1 o2 S s1 s2 s3 s4 using h1
  obtain ⟨δ, hδ, h⟩ :=
    lebesgue_number_lemma_of_metric hK o1 fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, o2 _⟩
  refine ⟨δ, hδ, fun a ha b hb hab => ?_⟩
  obtain ⟨i, hi⟩ := h a ha
  have haS := s3 i ⟨ha, hi (mem_ball_self hδ)⟩
  refine
    ⟨S i, s1 i, s2 i, haS, s3 i ⟨hb, hi (by rw [mem_ball, dist_comm]; exact hab)⟩,
      fun y hy => ?_⟩
  have h2 := mem_ball.1 (s4 i hy); have h3 := mem_ball.1 (s4 i haS)
  rw [mem_ball]; linarith [dist_triangle_right y a (i : ℂ)]

lemma dist_trans_le {a b c : ℂ} {p p' : Path a b} {q q' : Path b c} {ε : ℝ}
    (h1 : ∀ t, dist (p t) (p' t) ≤ ε) (h2 : ∀ t, dist (q t) (q' t) ≤ ε) (t : unitInterval) :
    dist (p.trans q t) (p'.trans q' t) ≤ ε :=
  by
  rw [Path.trans_apply, Path.trans_apply]; split_ifs
  · exact h1 _
  · exact h2 _

theorem loc_path {K : Set ℂ} (hK : IsCompact K) (hL : LocallyConnectedSpace K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ K, ∀ b ∈ K, dist a b < δ → JoinedIn (K ∩ closedBall a ε) a b := by
  set e : ℕ → ℝ := fun n => ε / 8 / 2 ^ n with he
  have he0 : ∀ n, 0 < e n := fun n => by positivity
  choose δ' d1 d2 using fun n => unif_lc hK hL (he0 n)
  set δ : ℕ → ℝ := fun n => min (δ' n) (e n) with hδ
  have hδ0 : ∀ n, 0 < δ n := fun n => lt_min (d1 n) (he0 n)
  -- refinement
  have ref : ∀ n, ∀ {a b : ℂ} {p : Path a b}, Fine K (δ n) p → ∃ p' : Path a b, Fine K (δ (n + 1))
      p' ∧ ∀ t, dist (p t) (p' t) ≤ 3 * e n := fun n a b p h => by
    induction h with
    | @seg a b p ha hb hd hp =>
      obtain ⟨S, s1, s2, s3, s4, s5⟩ := d2 n a ha b hb (hd.trans_le (min_le_left _ _))
      obtain ⟨p', q1, q2⟩ := chain_of_conn s1 s2 (hδ0 (n + 1)) s5 s3 s4
      refine ⟨p', q1, fun t => (dist_triangle_right _ _ a).trans ?_⟩
      have h1 : e (n + 1) ≤ e n := by simp only [he]; gcongr <;> norm_num
      have h2 := (hp t).trans_le (min_le_right _ _)
      have h3 := (q2 t).trans_le (add_le_add_right (min_le_right (δ' (n + 1)) (e (n + 1))) (e n))
      linarith
    | trans hp hq h1 h2 =>
      obtain ⟨p', a1, a2⟩ := h1
      obtain ⟨q', b1, b2⟩ := h2
      exact ⟨p'.trans q', a1.trans b1, dist_trans_le a2 b2⟩
  refine ⟨δ 0, hδ0 0, fun a ha b hb hab => ?_⟩
  obtain ⟨p₀, hp₀⟩ := exists_seg hab
  let next : ∀ n, {p : Path a b // Fine K (δ n) p} → {p : Path a b // Fine K (δ (n + 1)) p} :=
      fun n p => ⟨(ref n p.property).choose, (ref n p.property).choose_spec.1⟩
  let s : ∀ n, {p : Path a b // Fine K (δ n) p} := fun n => Nat.rec ⟨p₀, .seg p₀ ha hb hab hp₀⟩
      next n
  have hs : ∀ n t, dist ((s n).val t) ((s (n + 1)).val t) ≤ 3 * e n := fun n t => (ref n (s
      n).property).choose_spec.2 t
  -- the limit
  let F : ℕ → C(unitInterval, ℂ) := fun n => (s n).val.toContinuousMap
  have hF : ∀ n, dist (F n) (F (n + 1)) ≤ 3 * ε / 4 / 2 / 2 ^ n := fun n => by
    rw [ContinuousMap.dist_le (by positivity)]
    intro t; refine (hs n t).trans (le_of_eq ?_); simp only [he]; ring
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hF)
  have hGt : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (G t)) := fun t => ((continuous_eval_const
      t).tendsto G).comp hG
  have hd0 : dist (F 0) G ≤ 3 * ε / 4 := dist_le_of_le_geometric_two_of_tendsto₀ hF hG
  have h0 : G 0 = a := tendsto_nhds_unique (hGt 0) (tendsto_const_nhds.congr fun n => ((s
      n).val.source).symm)
  have h1 : G 1 = b := tendsto_nhds_unique (hGt 1) (tendsto_const_nhds.congr fun n => ((s
      n).val.target).symm)
  have hez : Tendsto e atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul (ε / 8)
    rw [mul_zero] at this; refine this.congr fun n => ?_
    simp only [he, one_div, inv_pow]; rfl
  refine ⟨⟨G, h0, h1⟩, fun t => ⟨?_, ?_⟩⟩
  · change G t ∈ K
    rw [← hK.isClosed.closure_eq, Metric.mem_closure_iff]
    intro η hη
    obtain ⟨n, n1, n2⟩ := ((Metric.tendsto_nhds.1 (hGt t) (η / 2) (by positivity)).and
        (hez.eventually_lt_const (show 0 < η / 2 by positivity))).exists
    obtain ⟨x, hx, hxd⟩ := (s n).property.near t
    have hxd : dist (F n t) x < δ n := hxd
    refine ⟨x, hx, (dist_triangle_left _ _ (F n t)).trans_lt ?_⟩
    linarith [min_le_right (δ' n) (e n)]
  · change G t ∈ _
    rw [mem_closedBall]
    have k1 : dist (F 0 t) (G t) ≤ 3 * ε / 4 := (ContinuousMap.dist_apply_le_dist t).trans hd0
    have k2 : dist (F 0 t) a < δ 0 := hp₀ t
    have k3 : δ 0 ≤ ε / 8 := (min_le_right _ _).trans (by simp [he])
    linarith [dist_triangle_left (G t) a (F 0 t)]

/-- relatively open connected subsets are path connected -/
theorem path_conn {K O : Set ℂ} (hK : IsCompact K) (hL : LocallyConnectedSpace K)
    (hO : IsOpen O) (hc : IsPreconnected (K ∩ O)) {x z : ℂ} (hx : x ∈ K ∩ O)
    (hz : z ∈ K ∩ O) : JoinedIn (K ∩ O) x z :=
  by
  refine
    hc.induction₂ (JoinedIn (K ∩ O)) (fun u hu => ?_) (fun u v w _ _ _ h1 h2 => h1.trans h2)
      (fun u v _ _ h => h.symm) hx hz
  obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hu.2)
  obtain ⟨δ, hδ, h⟩ := loc_path hK hL hε
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds u hδ)] with v hv hd
  exact (h u hu.1 v hv.1 (by rw [dist_comm]; exact hd)).mono (inter_subset_inter_right _ hb)

/-! ## 9. Paths contain arcs -/

/-- the closed sets of parameters such that `γ` has equal values at the ends of the gaps -/
structure Gap (γ : ℝ → ℂ) (C : Set ℝ) : Prop where
  closed : IsClosed C
  sub : C ⊆ Icc 0 1
  zero : (0 : ℝ) ∈ C
  one : (1 : ℝ) ∈ C
  eq : ∀ a ∈ C, ∀ b ∈ C, a < b → (∀ c ∈ C, c ∉ Ioo a b) → γ a = γ b

lemma exists_min {γ : ℝ → ℂ} (hγ : Continuous γ) :
    ∃ C, Gap γ C ∧ ∀ a ∈ C, ∀ b ∈ C, a < b → γ a = γ b → ∀ c ∈ C, c ∉ Ioo a b :=
  by
  have H :
    ∀ c ⊆ {C | Gap γ C},
      IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ {C | Gap γ C}, ∀ s ∈ c, lb ⊆ s :=
    fun c hc hch hne => by
    obtain ⟨C₀, hC₀⟩ := hne
    refine
      ⟨⋂₀ c,
        ⟨isClosed_sInter fun C hC => (hc hC).closed,
          (sInter_subset_of_mem hC₀).trans (hc hC₀).sub, fun C hC => (hc hC).zero,
          fun C hC => (hc hC).one, fun a ha b hb hab h => ?_⟩,
        fun s hs => sInter_subset_of_mem hs⟩
    by_contra hne
    have hD : 0 < dist (γ a) (γ b) := dist_pos.2 hne
    obtain ⟨η₁, e1, e1'⟩ := Metric.continuous_iff.1 hγ a _ (half_pos hD)
    obtain ⟨η₂, e2, e2'⟩ := Metric.continuous_iff.1 hγ b _ (half_pos hD)
    set η := min (min η₁ η₂) (b - a) / 3 with hη
    have h0 : 0 < min (min η₁ η₂) (b - a) := lt_min (lt_min e1 e2) (by linarith)
    have h1 := (min_le_left (min η₁ η₂) (b - a)).trans (min_le_left _ _)
    have h2 := (min_le_left (min η₁ η₂) (b - a)).trans (min_le_right _ _)
    have h3 := min_le_right (min η₁ η₂) (b - a)
    have hη0 : 0 < η := by positivity
    have : Nonempty c := ⟨⟨C₀, hC₀⟩⟩
    obtain ⟨⟨C, hC⟩, hCe⟩ :=
      (isCompact_Icc (a := a + η) (b := b - η)).elim_directed_family_closed
        (fun C : c => (C : Set ℝ)) (fun C => (hc C.property).closed)
        (by
          rw [← sInter_eq_iInter, disjoint_left]
          exact fun t ht h' => h t h' ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (fun C C' =>
          (hch.total C.property C'.property).elim (fun h => ⟨C, subset_rfl, h⟩) fun h =>
            ⟨C', h, subset_rfl⟩)
    have g := hc hC
    obtain ⟨a', ⟨a1, a2⟩, a3⟩ :=
      (isCompact_Icc.inter_left g.closed : IsCompact (C ∩ Icc a (a + η))).exists_isGreatest
        ⟨a, ha C hC, by constructor <;> linarith⟩
    obtain ⟨b', ⟨b1, b2⟩, b3⟩ :=
      (isCompact_Icc.inter_left g.closed : IsCompact (C ∩ Icc (b - η) b)).exists_isLeast
        ⟨b, hb C hC, by constructor <;> linarith⟩
    have h4 :=
      g.eq a' a1 b' b1 (by linarith [a2.2, b2.1]) fun t ht htm =>
        by
        by_cases k1 : t ≤ a + η
        · linarith [a3 ⟨ht, by linarith [a2.1, htm.1], k1⟩, htm.1]
        by_cases k2 : b - η ≤ t
        · linarith [b3 ⟨ht, k2, by linarith [b2.2, htm.2]⟩, htm.2]
        · exact
            disjoint_left.1 hCe (⟨by linarith, by linarith⟩ : t ∈ Icc (a + η) (b - η)) ht
    have h5 :=
      e1' a' (by rw [Real.dist_eq, abs_of_nonneg (by linarith [a2.1])]; linarith [a2.2])
    have h6 :=
      e2' b' (by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [b2.2])]
        linarith [b2.1])
    rw [h4] at h5
    linarith [dist_triangle_left (γ a) (γ b) (γ b')]
  obtain ⟨C, -, hC, hmin⟩ :=
    zorn_superset_nonempty {C | Gap γ C} H (Icc 0 1)
      ⟨isClosed_Icc, subset_rfl, by simp, by simp, fun a ha b hb hab h =>
        absurd (⟨by linarith, by linarith⟩ : (a + b) / 2 ∈ Ioo a b)
          (h _ ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩)⟩
  refine ⟨C, hC, fun a ha b hb hab he c hc hcm => ?_⟩
  have h1 : Gap γ (C \ Ioo a b) :=
    by
    refine
      ⟨hC.closed.sdiff isOpen_Ioo, sdiff_subset.trans hC.sub,
        ⟨hC.zero, fun h => by linarith [(hC.sub ha).1, h.1]⟩,
        ⟨hC.one, fun h => by linarith [(hC.sub hb).2, h.2]⟩, fun a' ha' b' hb' hab' h => ?_⟩
    by_cases hd : ∀ c ∈ C, c ∉ Ioo a' b'
    · exact hC.eq a' ha'.1 b' hb'.1 hab' hd
    · push Not at hd
      obtain ⟨d, hd, hdm⟩ := hd
      have hd2 : d ∈ Ioo a b := by_contra fun h' => h d ⟨hd, h'⟩ hdm
      have e1 : a ≤ a' := by
        by_contra! h'
        exact h a ⟨ha, fun h => lt_irrefl _ h.1⟩ ⟨h', hd2.1.trans hdm.2⟩
      have e2 : b' ≤ b := by
        by_contra! h'
        exact h b ⟨hb, fun h => lt_irrefl _ h.2⟩ ⟨hdm.1.trans hd2.2, h'⟩
      have e3 : a' = a :=
        e1.antisymm' (by by_contra! h'; exact ha'.2 ⟨h', hdm.1.trans hd2.2⟩)
      have e4 : b' = b :=
        e2.antisymm (by by_contra! h'; exact hb'.2 ⟨hd2.1.trans hdm.2, h'⟩)
      rw [e3, e4, he]
  exact (hmin h1 sdiff_subset hc).2 hcm

/-- **a path contains a path whose fibers are intervals** -/
lemma exists_mono {γ : ℝ → ℂ} (hγ : Continuous γ) : ∃ g : ℝ → ℂ, ContinuousOn g (Icc 0 1) ∧ g 0 =
    γ 0 ∧ g 1 = γ 1 ∧ g '' Icc 0 1 ⊆ γ '' Icc 0 1 ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → g s = g t → ∀ u ∈ Icc s t, g u = g s := by
  obtain ⟨C, hC, hm⟩ := exists_min hγ
  -- the last point of `C` before `t`, the first point after `t`
  have hr : ∀ t : ℝ, ∃ r, t ∈ Icc (0 : ℝ) 1 → IsGreatest (C ∩ Icc 0 t) r := fun t => by
    by_cases h : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨r, hr⟩ := (isCompact_Icc.inter_left hC.closed : IsCompact (C ∩ Icc 0
        t)).exists_isGreatest ⟨0, hC.zero, le_rfl, h.1⟩
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose r hr using hr
  have hrC : ∀ t ∈ C, r t = t := fun t ht => (hr t (hC.sub ht)).unique ⟨⟨ht, (hC.sub ht).1,
      le_rfl⟩, fun s hs => hs.2.2⟩
  have hnext : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ C, t ≤ v → ∃ t' ∈ C, t ≤ t' ∧ t' ≤ v ∧ γ t' = γ (r t) :=
      fun t ht v hv htv => by
    by_cases h : t ∈ C
    · exact ⟨t, h, le_rfl, htv, by rw [hrC t h]⟩
    obtain ⟨t', ⟨a1, a2⟩, a3⟩ := (isCompact_Icc.inter_left hC.closed : IsCompact (C ∩ Icc t
        1)).exists_isLeast ⟨1, hC.one, ht.2, le_rfl⟩
    obtain ⟨⟨b1, b2⟩, b3⟩ := hr t ht
    have h1 : r t < t := lt_of_le_of_ne b2.2 fun h' => h (h' ▸ b1)
    refine ⟨t', a1, a2.1, a3 ⟨hv, htv, (hC.sub hv).2⟩, (hC.eq _ b1 _ a1 (h1.trans_le a2.1)
        fun c hc hcm => ?_).symm⟩
    rcases le_total c t with k | k
    · exact absurd (b3 ⟨hc, (hC.sub hc).1, k⟩) (not_le.2 hcm.1)
    · exact absurd (a3 ⟨hc, k, (hC.sub hc).2⟩) (not_le.2 hcm.2)
  have hmono : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → r s ≤ r t := fun s hs t ht hst =>
      (hr t ht).2 ⟨(hr s hs).1.1, (hr s hs).1.2.1, (hr s hs).1.2.2.trans hst⟩
  refine ⟨fun t => γ (r t), ?_, by beta_reduce; rw [hrC 0 hC.zero], by beta_reduce; rw [hrC 1
      hC.one], ?_, fun s hs t ht hst he u hu => ?_⟩
  · have huc : UniformContinuousOn γ (Icc 0 1) := isCompact_Icc.uniformContinuousOn_of_continuous
      hγ.continuousOn
    refine Metric.continuousOn_iff.2 fun t₀ ht₀ ε hε => ?_
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
    have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → t - s < δ → dist (γ (r s))
        (γ (r t)) < ε := fun s hs t ht hst hd => by
      obtain ⟨⟨b1, b2⟩, b3⟩ := hr t ht
      rcases le_or_gt s (r t) with k | k
      · obtain ⟨s', c1, c2, c3, c4⟩ := hnext s hs _ b1 k
        rw [← c4]
        refine h _ (hC.sub c1) _ (hC.sub b1) ?_
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith [b2.2]
      · have : r s = r t := (hmono s hs t ht hst).antisymm ((hr s hs).2 ⟨b1, b2.1, k.le⟩)
        rw [this, dist_self]; exact hε
    refine ⟨δ, hδ, fun t ht hd => ?_⟩
    rw [Real.dist_eq] at hd
    rcases le_total t t₀ with k | k
    · exact key t ht t₀ ht₀ k (by rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hd; exact hd)
    · rw [dist_comm]; exact key t₀ ht₀ t ht k (by rw [abs_of_nonneg (by linarith)] at hd; exact hd)
  · rintro _ ⟨t, ht, rfl⟩; exact ⟨r t, hC.sub (hr t ht).1.1, rfl⟩
  · have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
    have h1 := hmono s hs u hu' hu.1
    have h2 := hmono u hu' t ht hu.2
    beta_reduce at he ⊢
    rcases h1.eq_or_lt with h1 | h1
    · rw [h1]
    rcases h2.eq_or_lt with h2 | h2
    · rw [h2, he]
    · exact absurd ⟨h1, h2⟩ (hm _ (hr s hs).1.1 _ (hr t ht).1.1 (h1.trans h2) he _ (hr u hu').1.1)

/--
a function of the parameter that is constant exactly on the intervals where the path is constant
-/
lemma exists_param {g : ℝ → ℂ} (hg : Continuous g) (hb : ∃ B, ∀ t, ‖g t‖ ≤ B) :
    ∃ h : ℝ → ℝ,
      Continuous h ∧
        (∀ s t, s ≤ t → h s ≤ h t) ∧
          (∀ s t, s ≤ t → (∀ u ∈ Icc s t, g u = g s) → h s = h t) ∧
            ∀ s t, s ≤ t → h s = h t → g s = g t :=
  by
  obtain ⟨B, hB⟩ := hb
  set F : ℝ → ℝ → ℝ → ℝ := fun p t v => ‖g (p + v * max (t - p) 0) - g p‖ with hF
  set d : ℝ → ℝ → ℝ := fun p t => sSup (F p t '' Icc 0 1) with hd
  have hFc : ∀ p, Continuous fun x : ℝ × ℝ => F p x.1 x.2 := fun p => by
    simp only [hF]
    fun_prop
  have hdc : ∀ p, Continuous (d p) := fun p =>
    isCompact_Icc.continuous_sSup (f := F p) (hFc p)
  have hbd : ∀ p t, BddAbove (F p t '' Icc 0 1) := fun p t =>
    (isCompact_Icc.image ((hFc p).comp (Continuous.prodMk_right t))).bddAbove
  have hne : ∀ p t, (F p t '' Icc 0 1).Nonempty := fun p t => ⟨_, 0, by simp, rfl⟩
  have hle : ∀ p t u, p ≤ u → u ≤ t → ‖g u - g p‖ ≤ d p t := fun p t u h1 h2 =>
    by
    rcases (h1.trans h2).eq_or_lt with h | h
    · obtain rfl : u = p := by linarith
      rw [sub_self, norm_zero];
      exact (norm_nonneg _).trans (le_csSup (hbd u t) ⟨0, by simp, rfl⟩)
    · refine
        le_csSup (hbd p t)
          ⟨(u - p) / (t - p),
            ⟨div_nonneg (by linarith) (by linarith),
              (div_le_one (by linarith)).2 (by linarith)⟩,
            ?_⟩
      simp only [hF];
      rw [max_eq_left (by linarith), div_mul_cancel₀ _ (by linarith), add_sub_cancel]
  have hsup : ∀ p t M, (0 ≤ M) → (∀ u, p ≤ u → u ≤ t → ‖g u - g p‖ ≤ M) → d p t ≤ M :=
    fun p t M hM h => by
    refine csSup_le (hne p t) ?_
    rintro _ ⟨v, hv, rfl⟩
    rcases le_total t p with k | k
    · simp only [hF];
      rw [max_eq_right (by linarith), mul_zero, add_zero, sub_self, norm_zero]; exact hM
    · simp only [hF]; rw [max_eq_left (by linarith)];
      exact h _ (by nlinarith [hv.1]) (by nlinarith [hv.2])
  have hd0 : ∀ p t, 0 ≤ d p t := fun p t =>
    (norm_nonneg _).trans (le_csSup (hbd p t) ⟨0, by simp, rfl⟩)
  have hdB : ∀ p t, d p t ≤ 2 * B := fun p t =>
    hsup p t _ (by linarith [(norm_nonneg _).trans (hB 0)]) fun u _ _ =>
      (norm_sub_le _ _).trans (by linarith [hB u, hB p])
  have hdm : ∀ p s t, s ≤ t → d p s ≤ d p t := fun p s t hst =>
    hsup p s _ (hd0 p t) fun u h1 h2 => hle p t u h1 (h2.trans hst)
  let q : ℕ → ℝ := TopologicalSpace.denseSeq ℝ
  have hq : DenseRange q := TopologicalSpace.denseRange_denseSeq ℝ
  have hgs : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n * (2 * B) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hs : ∀ t, Summable fun n : ℕ => (1 / 2 : ℝ) ^ n * d (q n) t := fun t =>
    Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (hd0 _ _))
      (fun n => mul_le_mul_of_nonneg_left (hdB _ _) (by positivity)) hgs
  have hmon :
    ∀ s t, s ≤ t → ∀ n : ℕ, (1 / 2 : ℝ) ^ n * d (q n) s ≤ (1 / 2 : ℝ) ^ n * d (q n) t :=
    fun s t hst n => mul_le_mul_of_nonneg_left (hdm _ s t hst) (by positivity)
  refine
    ⟨fun t => ∑' n : ℕ, (1 / 2 : ℝ) ^ n * d (q n) t, ?_, fun s t hst =>
      (hs s).tsum_le_tsum (hmon s t hst) (hs t), fun s t hst hc => ?_, fun s t hst he => ?_⟩
  · refine continuous_tsum (fun n => continuous_const.mul (hdc _)) hgs fun n t => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hd0 _ _))];
    exact mul_le_mul_of_nonneg_left (hdB _ _) (by positivity)
  · refine tsum_congr fun n => ?_
    congr 1
    refine (hdm _ s t hst).antisymm (hsup _ _ _ (hd0 _ _) fun u h1 h2 => ?_)
    rcases le_total u s with k | k
    · exact hle _ _ u h1 k
    · rcases le_total (q n) s with k' | k'
      · rw [hc u ⟨k, h2⟩]; exact hle _ _ s k' le_rfl
      · rw [hc u ⟨k, h2⟩, hc (q n) ⟨k', h1.trans h2⟩, sub_self, norm_zero]; exact hd0 _ _
  · by_contra hne'
    have hst' : s < t := lt_of_le_of_ne hst fun h => hne' (by rw [h])
    have hN : IsOpen {p | g p ≠ g t} := isOpen_ne_fun hg continuous_const
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hN s hne'
    obtain ⟨n, hn⟩ :=
      hq.exists_mem_open (isOpen_Ioo (a := s) (b := min (s + ε) t))
        ⟨(s + min (s + ε) t) / 2, by
          have := lt_min (show s < s + ε by linarith) hst'
          constructor <;> linarith⟩
    have h1 : q n < t := hn.2.trans_le (min_le_right _ _)
    have h2 : g (q n) ≠ g t :=
      hb
        (by
          rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith [hn.1])]
          linarith [hn.2.trans_le (min_le_left _ _)])
    have h3 : d (q n) s ≤ 0 := hsup _ _ _ le_rfl fun u k1 k2 => by linarith [hn.1]
    have h4 : 0 < d (q n) t :=
      (norm_pos_iff.2 (sub_ne_zero.2 h2.symm)).trans_le (hle _ _ t h1.le le_rfl)
    refine absurd he (ne_of_lt ((hs s).tsum_lt_tsum (hmon s t hst) (i := n) ?_ (hs t)))
    exact mul_lt_mul_of_pos_left (h3.trans_lt h4) (by positivity)

/-- **A path contains an arc with the same ends** -/
theorem arc_of_path {X : Set ℂ} {x z : ℂ} (h : JoinedIn X x z) : ∃ A ⊆ X, Prim.Arc x z A :=
  by
  obtain ⟨p, hp⟩ := h
  have hγ : Continuous p.extend := p.continuous_extend
  obtain ⟨g₀, g1, g2, g3, g4, g5⟩ := exists_mono hγ
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  set g : ℝ → ℂ := IccExtend h01 ((Icc 0 1).domRestrict g₀) with hg
  have hgc : Continuous g := (continuousOn_iff_continuous_domRestrict.1 g1).Icc_extend'
  have ge : ∀ t ∈ Icc (0 : ℝ) 1, g t = g₀ t := fun t ht => IccExtend_of_mem _ _ ht
  have hB : ∃ B, ∀ t, ‖g t‖ ≤ B :=
    by
    obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn g1).isBounded.exists_norm_le
    exact ⟨B, fun t => hB _ ⟨_, (projIcc (0 : ℝ) 1 h01 t).property, rfl⟩⟩
  obtain ⟨h, h1, h2, h3, h4⟩ := exists_param hgc hB
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 h01
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 h01
  have him : h '' Icc 0 1 = Icc (h 0) (h 1) :=
    by
    refine Subset.antisymm ?_ (intermediate_value_Icc h01 h1.continuousOn)
    rintro _ ⟨t, ht, rfl⟩; exact ⟨h2 _ _ ht.1, h2 _ _ ht.2⟩
  have hgg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (h s = h t ↔ g s = g t) :=
    by
    have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → (h s = h t ↔ g s = g t) :=
      fun s hs t ht hst =>
      by
      refine ⟨h4 s t hst, fun he => h3 s t hst fun u hu => ?_⟩
      have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
      rw [ge s hs, ge t ht] at he
      rw [ge u hu', ge s hs]; exact g5 s hs t ht hst he u hu
    intro s hs t ht
    rcases le_total s t with k | k
    · exact key s hs t ht k
    · rw [eq_comm, key t ht s hs k, eq_comm]
  set i := invFunOn h (Icc 0 1) with hi
  have hiv : ∀ y ∈ Icc (h 0) (h 1), i y ∈ Icc (0 : ℝ) 1 ∧ h (i y) = y := fun y hy => by
    rw [← him] at hy; exact ⟨invFunOn_mem hy, invFunOn_eq hy⟩
  have hih : ∀ t ∈ Icc (0 : ℝ) 1, h t ∈ Icc (h 0) (h 1) ∧ g (i (h t)) = g t := fun t ht =>
    by
    have h5 : h t ∈ Icc (h 0) (h 1) := him ▸ mem_image_of_mem h ht
    exact ⟨h5, (hgg _ (hiv _ h5).1 _ ht).1 (hiv _ h5).2⟩
  refine
    ⟨(fun y => g (i y)) '' Icc (h 0) (h 1), ?_, fun y => g (i y), h 0, h 1, h2 0 1 h01, ?_,
      fun y hy y' hy' he => ?_, ?_, ?_, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨t, ht, he⟩ := g4 ⟨_, (hiv y hy).1, rfl⟩
    beta_reduce; rw [ge _ (hiv y hy).1, ← he, Path.extend_apply _ ht]; exact hp _
  · refine
      continuousOn_iff_isClosed.2 fun T hT =>
        ⟨h '' (Icc 0 1 ∩ g ⁻¹' T),
          ((isCompact_Icc.inter_right (hT.preimage hgc)).image h1).isClosed, ?_⟩
    ext y; constructor
    · rintro ⟨k1, k2⟩; exact ⟨⟨i y, ⟨(hiv y k2).1, k1⟩, (hiv y k2).2⟩, k2⟩
    · rintro ⟨⟨t, ⟨ht, k1⟩, rfl⟩, k2⟩;
      exact ⟨by change g (i (h t)) ∈ T; rw [(hih t ht).2]; exact k1, k2⟩
  · rw [← (hiv y hy).2, ← (hiv y' hy').2]; exact (hgg _ (hiv y hy).1 _ (hiv y' hy').1).2 he
  · beta_reduce; rw [(hih 0 h0m).2, ge 0 h0m, g2, Path.extend_zero]
  · beta_reduce; rw [(hih 1 h1m).2, ge 1 h1m, g3, Path.extend_one]

/-- **`Prim.ArcFact`** (Mazurkiewicz, Moore, Menger), proved without hypotheses -/
theorem arcFact : Prim.ArcFact := fun _ hK hL _ hO hc _ hx _ hz =>
  arc_of_path (path_conn hK hL hO hc hx hz)

end MLC.PlaneRest
