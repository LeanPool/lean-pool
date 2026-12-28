/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CenterData

/-! # Lemma A.5 and Lemma 6.5 of [Jas26b]

A deck transformation is described by the point to which it takes a given point: `Sep p x ρ` says
that every deck transformation of the
covering `p` other than the identity moves `x` by at least `ρ`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate UpperHalfPlane

namespace MLC.FinOrb

/-- every deck transformation of `p` other than the identity moves `x` by at least `ρ` -/
def Sep (p : ℍ → ℂ) (x : ℍ) (ρ : ℝ) : Prop := ∀ y, p y = p x → y ≠ x → ρ ≤ dist x y

section
variable {Y : Set ℂ} {p : ℍ → ℂ}

lemma Cov.deck (h : Cov Y p) {x y : ℍ} (hxy : p y = p x) :
    ∃ g k : ℍ → ℍ,
      Hol (up g) ∧
        Hol (up k) ∧
          (∀ z, p (g z) = p z) ∧
            (∀ z, p (k z) = p z) ∧
              g x = y ∧
                (∀ z, k (g z) = z) ∧
                  (∀ z, g (k z) = z) ∧
                    (∀ z w, dist (g z) (g w) = dist z w) ∧
                      ((∃ z, g z = z) → ∀ z, g z = z) :=
  by
  obtain ⟨g, k, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := h.exists_iso h (a := x) (b := y) hxy
  refine ⟨g, k, h1, h2, h3, h4, h5, h6, h7, h8, fun ⟨z, hz⟩ => ?_⟩
  exact
    congrFun
      (lift_unique (J := fun z => z) h.hol (h.dh_ne z) h1 hol_coe h3 (fun z => rfl) hz)

lemma Cov.finite_near (h : Cov Y p) (x : ℍ) (w : ℂ) (R : ℝ) :
    {y | y ∈ closedBall x R ∧ p y = w}.Finite :=
  by
  have h1 : ∀ v : ℍ, ∃ U ∈ 𝓝 v, InjOn p U := fun v => injOn_nhds_of_dh_ne h.hol (h.dh_ne v)
  choose U hU hUi using h1
  obtain ⟨t, -, ht⟩ := (isCompact_closedBall x R).elim_nhds_subcover U fun v _ => hU v
  refine
    Set.Finite.subset
      (t.finite_toSet.biUnion (t := fun v => {y | y ∈ U v ∧ p y = w}) fun v _ => ?_) ?_
  · refine
      Set.Subsingleton.finite fun y hy y' hy' => hUi v hy.1 hy'.1 (hy.2.trans hy'.2.symm)
  · rintro y ⟨hy1, hy2⟩
    have := ht hy1
    simp only [mem_iUnion] at this ⊢
    obtain ⟨v, hv, hyv⟩ := this
    exact ⟨v, hv, hyv, hy2⟩

/-- **Lemma A.5(a)**, with `κ = 1/10`. -/
theorem same_lift (h : Cov Y p) {P : ℂ → ℂ} (hP : Differentiable ℂ P) {J J' : ℍ → ℍ}
    (hJ : Hol (up J)) (hJ' : Hol (up J')) (h1 : ∀ z, P (p (J z)) = p z)
    (h1' : ∀ z, P (p (J' z)) = p z) {x : ℍ} (hs : Sep p x (1 / 10))
    (hm : ∀ z, dist z x ≤ 1 → dist z (J z) ≤ 1 / 200)
    (hm' : ∀ z, dist z x ≤ 1 → dist z (J' z) ≤ 1 / 200) : J = J' :=
  by
  obtain ⟨q, hq, hqx⟩ := exists_preimage hJ fun z hz => (hm z hz).trans (by norm_num)
  obtain ⟨q', hq', hqx'⟩ := exists_preimage hJ' fun z hz => (hm' z hz).trans (by norm_num)
  have h2 := hm q (hq.trans (by norm_num)); rw [hqx] at h2
  have h2' := hm' q' (hq'.trans (by norm_num)); rw [hqx'] at h2'
  have hpq : p q' = p q := by rw [← h1 q, hqx, ← h1' q', hqx']
  obtain ⟨g, k, -, -, g1, -, g2, -, -, g3, g4⟩ := h.deck hpq
  have h3 : dist x (g x) ≤ 3 / 200 :=
    by
    have e1 := dist_triangle4 x q' (g q) (g x)
    rw [g3, g2, dist_self, dist_comm x q'] at e1; linarith
  have h4 : g x = x := by
    by_contra hne
    have := hs _ (g1 x) hne; linarith
  have h5 : q' = q := by rw [← g2, g4 ⟨x, h4⟩]
  refine lift_unique (Q := P ∘ p) (h.hol.post fun z => hP _) (h.dh_ne q) hJ hJ' h1 h1' ?_
  rw [hqx, ← h5, hqx']

lemma conj_lift {P : ℂ → ℂ} {J g k : ℍ → ℍ} (h1 : ∀ z, P (p (J z)) = p z)
    (g1 : ∀ z, p (g z) = p z) (k1 : ∀ z, p (k z) = p z) :
    ∀ z, P (p ((g ∘ J ∘ k) z)) = p z := fun z => by
  simp only [Function.comp_apply]
  rw [g1, h1, k1]

/-- **Lemma A.5(b)**, first claim, along a path from the fixed point. -/
theorem sep_path (h : Cov Y p) {P : ℂ → ℂ} (hP : Differentiable ℂ P) {J : ℍ → ℍ} (hJ : Hol (up J))
    (h1 : ∀ z, P (p (J z)) = p z)
    (hfix : ∀ z w, J z = z → J w = w → z = w) {x : ℝ → ℍ} (hx : ContinuousOn x (Icc 0 1))
        (h0 : J (x 0) = x 0)
    (hs : Sep p (x 0) (1 / 10)) (hm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, dist z (x t) ≤ 2 → dist z (J z)
        ≤ 1 / 200) :
    ∀ t ∈ Icc (0 : ℝ) 1, Sep p (x t) (1 / 10) := by
  set S : Set ℝ := {t | Sep p (x t) (1 / 10)}
  refine fun t ht => IsClosed.Icc_subset_of_forall_mem_nhdsWithin (s := S) ?_ hs ?_ ht
  · refine isClosed_of_closure_subset fun t ht => ?_
    have ht1 : t ∈ Icc (0 : ℝ) 1 := isClosed_Icc.closure_subset_iff.2 inter_subset_right ht
    refine ⟨fun y hy hne => ?_, ht1⟩
    obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1 ht
    obtain ⟨g, k, hg, -, g1, -, g2, -, -, g3, g4⟩ := h.deck hy
    have h2 : Tendsto (fun n => x (u n)) atTop (𝓝 (x t)) :=
      (hx t ht1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hut, Eventually.of_forall fun n => (hu
          n).2⟩)
    have h3 : Tendsto (fun n => dist (x (u n)) (g (x (u n)))) atTop (𝓝 (dist (x t) (g (x t)))) :=
      h2.dist ((hg.upc.tendsto _).comp h2)
    rw [← g2]
    refine ge_of_tendsto h3 (Eventually.of_forall fun n => (hu n).1 _ (g1 _) fun he => hne ?_)
    rw [← g2, g4 ⟨_, he⟩]
  · rintro t ⟨hts, ht⟩
    have ht1 : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    -- strict separation
    have hstrict : ∀ y, p y = p (x t) → y ≠ x t → 1 / 10 < dist (x t) y := fun y hy hne => by
      refine lt_of_le_of_ne (hts y hy hne) fun he => ?_
      obtain ⟨g, k, hg, hk, g1, k1, g2, kg, gk, g3, g4⟩ := h.deck hy
      have h2 : J = g ∘ J ∘ k := by
        refine same_lift h hP hJ (hg.up_comp (hJ.up_comp hk)) h1 (conj_lift h1 g1 k1)
            hts (fun z hz => hm t ht1 z (by linarith)) fun z hz => ?_
        have e1 : dist (k (x t)) (x t) = 1 / 10 := by rw [← g3, gk, g2, he]
        have e2 : dist (k z) (k (x t)) = dist z (x t) := by rw [← g3, gk, gk]
        have e3 := dist_triangle (k z) (k (x t)) (x t)
        have e4 := hm t ht1 (k z) (by linarith)
        rw [← g3, gk] at e4; exact e4
      have h3 : J (g (x 0)) = g (x 0) := by
        have := congrFun h2 (g (x 0)); simp only [Function.comp_apply, kg, h0] at this; exact this
      have h4 := hfix _ _ h3 h0
      exact hne (by rw [← g2, g4 ⟨_, h4⟩])
    obtain ⟨m, hm1, hm2⟩ : ∃ m : ℝ, 1 / 10 < m ∧ ∀ y, p y = p (x t) → y ≠ x t → m ≤ dist (x t)
        y := by
      have hf := h.finite_near (x t) (p (x t)) 1
      set T := {y | y ∈ {y | y ∈ closedBall (x t) 1 ∧ p y = p (x t)} ∧ y ≠ x t} with hT
      have hTf : T.Finite := hf.subset fun y hy => hy.1
      rcases T.eq_empty_or_nonempty with he | hne
      · refine ⟨1, by norm_num, fun y hy hne => ?_⟩
        by_contra hcon
        have : y ∈ T := ⟨⟨by rw [mem_closedBall, dist_comm]; exact (not_le.1 hcon).le, hy⟩, hne⟩
        rw [he] at this; exact this
      · obtain ⟨y₀, hy₀, hmin⟩ := hTf.exists_minimalFor (fun y => dist (x t) y) T hne
        refine ⟨min 1 (dist (x t) y₀), lt_min (by norm_num) (hstrict _ hy₀.1.2 hy₀.2),
            fun y hy hyne => ?_⟩
        rcases le_total (dist (x t) y) 1 with h2 | h2
        · refine (min_le_right _ _).trans ?_
          have hyT : y ∈ T := ⟨⟨by rw [mem_closedBall, dist_comm]; exact h2, hy⟩, hyne⟩
          rcases le_total (dist (x t) y₀) (dist (x t) y) with h3 | h3
          · exact h3
          · exact hmin hyT h3
        · exact (min_le_left _ _).trans h2
    have hev : ∀ᶠ t' in 𝓝[>] t, dist (x t') (x t) < (m - 1 / 10) / 2 := by
      have h2 : Tendsto x (𝓝[>] t) (𝓝 (x t)) := (hx t ht1).mono_left (nhdsWithin_le_of_mem (by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds ht.2)] with s hs1 hs2
        exact ⟨ht.1.trans (le_of_lt hs1), hs2.le⟩))
      exact h2.eventually (ball_mem_nhds _ (by linarith))
    filter_upwards [hev] with t' ht' y hy hne
    obtain ⟨g, k, -, -, g1, -, g2, -, -, g3, g4⟩ := h.deck hy
    have h2 := hm2 (g (x t)) (g1 _) fun he => hne (by rw [← g2, g4 ⟨_, he⟩])
    have h3 := dist_triangle4 (x t) (x t') (g (x t')) (g (x t))
    rw [g3, g2, dist_comm (x t) (x t')] at h3
    linarith

/-- **Lemma A.5(b)**, second claim. -/
theorem fixed_match (h : Cov Y p) {P : ℂ → ℂ} (hP : Differentiable ℂ P) {J J' : ℍ → ℍ}
    (hJ : Hol (up J)) (hJ' : Hol (up J')) (h1 : ∀ z, P (p (J z)) = p z)
    (h1' : ∀ z, P (p (J' z)) = p z) (hfix : ∀ z w, J' z = z → J' w = w → z = w)
    {v v' x x' : ℍ} (hv : J v = v) (hv' : J' v' = v') (hs : Sep p x' (1 / 10))
    (hm : ∀ z, dist z x ≤ 1 → dist z (J z) ≤ 1 / 200)
    (hm' : ∀ z, dist z x' ≤ 1 → dist z (J' z) ≤ 1 / 200) (hxx : p x' = p x) :
    p v = p v' ∧ (v = v' → x = x') :=
  by
  obtain ⟨g, k, hg, hk, g1, k1, g2, kg, gk, g3, g4⟩ := h.deck hxx
  have h2 : J' = g ∘ J ∘ k :=
    by
    refine
      same_lift h hP hJ' (hg.up_comp (hJ.up_comp hk)) h1' (conj_lift h1 g1 k1) hs hm'
        fun z hz => ?_
    have e4 := hm (k z) (by rwa [← g3, gk, g2])
    rw [← g3, gk] at e4; exact e4
  have h3 : J' (g v) = g v := by rw [h2]; simp only [Function.comp_apply, kg, hv]
  have h4 := hfix _ _ h3 hv'
  refine ⟨by rw [← h4, g1], fun he => ?_⟩
  rw [← g2, g4 ⟨v, by rw [h4, he]⟩]

end

namespace Config
variable {C : ℝ}

lemma v_cycle (K : Config C) (i : ℤ) : IsCycle K.c K.nm (K.v i) K.μ := by
  have hit : ∀ m : ℕ, (f K.c)^[m] (K.v i) = K.v (i + m) := fun m => by
    have := K.v_iter (i + m) m; simpa using this
  refine ⟨K.nm_pos, Nat.dvd_antisymm ?_ ?_, (K.mult i).deriv⟩
  · refine Function.IsPeriodicPt.minimalPeriod_dvd ?_
    rw [Function.IsPeriodicPt, Function.IsFixedPt, hit, K.v_per]
  · have h1 := Function.iterate_minimalPeriod (f := f K.c) (x := K.v i)
    rw [hit] at h1
    have := K.v_inj _ _ h1
    rw [add_sub_cancel_left] at this; exact_mod_cast this

lemma v_mem (K : Config C) (i j : ℤ) : K.v j ∈ cyc K.c K.nm (K.v i) :=
  by
  have hn : (0 : ℤ) < K.nm := by exact_mod_cast K.nm_pos
  refine Finset.mem_image.2 ⟨((j - i) % K.nm).toNat, ?_, ?_⟩
  · rw [Finset.mem_range]; have := Int.emod_lt_of_pos (j - i) hn;
    have := Int.emod_nonneg (j - i) hn.ne'; omega
  · have h1 := K.v_iter (i + ((j - i) % K.nm).toNat) ((j - i) % K.nm).toNat
    rw [add_sub_cancel_right] at h1
    rw [h1]
    refine per K.v_per ?_
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne'), Int.emod_def];
    exact ⟨-((j - i) / K.nm), by ring⟩

lemma v_Y (K : Config C) (i : ℤ) : K.v i ∈ K.Y := K.mem_Y fun j => K.v_ne i j

/-- `|1 - μ^{-k}| ≤ C / k`, from (6.1) -/
lemma mult_k (hC : 1 ≤ C) (K : Config C) : ‖1 - (K.μ ^ K.k)⁻¹‖ ≤ C / K.k :=
  by
  have hk0 : (0 : ℝ) < K.k := by have := K.two_le; exact_mod_cast (by omega : 0 < K.k)
  have h1 : 1 / (C * K.k) ≤ 1 - ‖K.μ⁻¹‖ ^ K.k := K.der_k
  have h2 : ‖K.μ⁻¹‖ ≤ 1 := by
    by_contra hcon
    have := one_le_pow₀ (not_le.1 hcon).le (n := K.k)
    have h3 : 0 < 1 / (C * K.k) := by positivity
    linarith
  have hζ : ‖K.ζ‖ = 1 := K.prim.norm'_eq_one (by have := K.two_le; omega)
  have h3 : ‖K.ζ ^ K.k - (K.μ⁻¹) ^ K.k‖ ≤ K.k * ‖K.ζ - K.μ⁻¹‖ :=
    by
    have : ∀ m : ℕ, ‖K.ζ ^ m - (K.μ⁻¹) ^ m‖ ≤ m * ‖K.ζ - K.μ⁻¹‖ := fun m => by
      induction m with
      | zero => simp
      | succ m
        ih =>
        have e :
          K.ζ ^ (m + 1) - (K.μ⁻¹) ^ (m + 1) =
            (K.ζ ^ m - (K.μ⁻¹) ^ m) * K.ζ + (K.μ⁻¹) ^ m * (K.ζ - K.μ⁻¹) :=
          by ring
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, hζ, mul_one, norm_pow]
        have :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (n := m) (norm_nonneg _) h2)
            (norm_nonneg (K.ζ - K.μ⁻¹))
        push_cast; linarith
    exact this _
  rw [K.prim.pow_eq_one, inv_pow] at h3
  refine h3.trans ?_
  rw [norm_sub_rev]
  calc
    (K.k : ℝ) * ‖K.μ⁻¹ - K.ζ‖ ≤ K.k * (C / K.k ^ 2) := by gcongr; exact K.der
    _ = _ := by field_simp

/-- the return lift fixes the base point only -/
lemma fix_unique {K : Config C} {M : Models K} (F : Frame M) (i : ℤ) {z : ℍ}
    (hz : F.J i (K.k * K.nm) z = z) : z = M.a i :=
  by
  have ha : F.J i (K.k * K.nm) (M.a i) = M.a i := by rw [F.Ja]; exact M.a_congr ⟨-K.k,
      by push_cast; ring⟩
  have hq : M.q (i - (K.k * K.nm : ℕ)) = M.q i := M.q_congr ⟨-K.k, by push_cast; ring⟩
  by_contra hne
  have h1 := (fixed_disp (F.hJ i (K.k * K.nm)) ha le_rfl).2 ⟨z, hne, hz⟩
  refine iterate_ne_id K.c K.n_pos K.Y_open ⟨_, K.v_Y 0⟩ fun y hy => ?_
  obtain ⟨u, rfl⟩ := (M.cov_q i).surj y hy
  have := F.Jq i (K.k * K.nm) u
  rwa [h1, hq] at this

/-- **Lemma 6.5.** -/
theorem lemma_6_5 (hU' : _root_.MLC.Cusp.Uniformization) (hGB : GaussBonnet) (hC : 1 ≤ C) :
    ∃ (a₁ : ℝ) (k₁ : ℕ), 6 ≤ a₁ ∧ ∀ (K : Config C), k₁ ≤ K.k → ∀ (M : Models K) (F : Frame M), ∀ a,
      a₁ ≤ a →
      (∀ i, ∀ z, ‖ycay (M.a i) z‖ ≤ 1 - a / K.k → Sep (M.q i) z (1 / 10) ∧ ∀ u, dist u z ≤ 2 → dist
        u (F.J i (K.k * K.nm) u) ≤ 1 / 200) ∧
      (∀ i, InjOn (M.P i) {u | ‖u‖ ≤ 1 - a / K.k}) ∧
      ∀ i j, ¬ (K.nm : ℤ) ∣ j - i → Disjoint (M.P i '' {u | ‖u‖ ≤ 1 - a / K.k}) (M.P j '' {u | ‖u‖ ≤
        1 - a / K.k}) := by
  obtain ⟨C', hCC', hdata⟩ := data_of hU' hGB hC
  obtain ⟨C₅, hC₅, h64⟩ := Center.Data.lemma_6_4 (hC.trans hCC')
  refine ⟨6 + 20000 * C₅, ⌈1000 * C⌉₊, by linarith, fun K hk M F a ha => ?_⟩
  have hk0 : (0 : ℝ) < K.k := by have := K.two_le; exact_mod_cast (by omega : 0 < K.k)
  have hkC : 1000 * C ≤ K.k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  obtain ⟨D, X, hDk, hDn, -, -, -, -, -, -, hDI, -⟩ := hdata K M F
  have hI : ∀ i, ∀ u : ℂ, ‖u‖ ≤ 1 - 1 / K.k → ‖F.I i (K.k * K.nm) u - u‖ ≤ C₅ / K.k :=
    fun i u hu => by
    have := h64 D i u (by rwa [hDk]); rwa [hDk, hDn, hDI] at this
  have hsub : ∀ i : ℤ, M.a (i - (K.k * K.nm : ℕ)) = M.a i := fun i => M.a_congr ⟨-K.k,
    by push_cast; ring⟩
  have hqsub : ∀ i : ℤ, M.q (i - (K.k * K.nm : ℕ)) = M.q i := fun i => M.q_congr ⟨-K.k,
    by push_cast; ring⟩
  -- the displacement
  have hdisp : ∀ i, ∀ z, ‖ycay (M.a i) z‖ ≤ 1 - a / K.k → ∀ u, dist u z ≤ 2 → dist u (F.J i (K.k *
    K.nm) u) ≤ 1 / 200 := by
    intro i z hz u hu
    set U := ycay (M.a i) u with hUd
    have hU1 : ‖U‖ < 1 := norm_ycay_lt _ _
    have hz1 : ‖ycay (M.a i) z‖ < 1 := norm_ycay_lt _ _
    have hexp : Real.exp 2 ≤ 9 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [this]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have h1 : Pick.E U ≤ 9 * Pick.E (ycay (M.a i) z) := by
      rw [E_ycay, E_ycay]
      calc Real.exp (dist u (M.a i)) ≤ Real.exp (2 + dist z (M.a i)) := Real.exp_le_exp.2 (by
        linarith [dist_triangle u z (M.a i)])
        _ ≤ _ := by rw [Real.exp_add]; gcongr
    have ha0 : 0 < a := by linarith
    have h2 : a / K.k ≤ 1 - ‖ycay (M.a i) z‖ := by linarith
    have hak : 0 < a / K.k := by positivity
    have h3 : a / K.k ≤ 18 * (1 - ‖U‖) := by
      have e1 : (1 : ℝ) / (1 - ‖U‖) ≤ Pick.E U := by
        rw [Pick.E]; exact div_le_div_of_nonneg_right (by linarith [norm_nonneg U]) (by linarith)
      have e2 : Pick.E (ycay (M.a i) z) ≤ 2 / (a / K.k) := by rw [Pick.E]; gcongr; linarith
      have e3 : 1 / (1 - ‖U‖) ≤ 18 / (a / K.k) := by
        refine e1.trans (h1.trans ?_)
        calc 9 * Pick.E (ycay (M.a i) z) ≤ 9 * (2 / (a / K.k)) := by gcongr
          _ = _ := by ring
      rw [div_le_div_iff₀ (by linarith) hak] at e3; linarith
    set δ := 1 - ‖U‖ with hδ
    have hCk : 0 < C₅ / K.k := by positivity
    have h4 : 1000 * (C₅ / K.k) ≤ δ := by
      have : 20000 * (C₅ / K.k) ≤ a / K.k := by rw [← mul_div_assoc]; gcongr; linarith
      linarith
    have h5 : 1 / (K.k : ℝ) ≤ C₅ / K.k := by gcongr
    have h6 := hI i U (by linarith)
    have h7 : ycay (M.a i) (F.J i (K.k * K.nm) u) = F.I i (K.k * K.nm) U := by rw [F.I_ycay, hsub]
    set V := F.I i (K.k * K.nm) U
    have h8 : δ / 2 ≤ 1 - ‖V‖ := by
      have := norm_le_norm_add_norm_sub' V U; linarith
    have hs1 := sinh_dist_chart (M.a i) u (F.J i (K.k * K.nm) u)
    rw [h7, ← hUd] at hs1
    have h9 : δ / 2 ≤ √((1 - ‖U‖ ^ 2) * (1 - ‖V‖ ^ 2)) := by
      refine Real.le_sqrt_of_sq_le ?_
      have e1 : δ ≤ 1 - ‖U‖ ^ 2 := by nlinarith [norm_nonneg U]
      have e2 : δ / 2 ≤ 1 - ‖V‖ ^ 2 := by nlinarith [norm_nonneg V]
      nlinarith
    have h10 : Real.sinh (dist u (F.J i (K.k * K.nm) u) / 2) ≤ 1 / 400 := by
      refine hs1.trans ?_
      rw [div_le_iff₀ (by linarith)]
      rw [norm_sub_rev]; linarith
    have := (Real.self_le_sinh_iff.2 (by positivity : 0 ≤ dist u (F.J i (K.k * K.nm) u)
      / 2)).trans h10
    linarith
  have hfix : ∀ i, ∀ z w, F.J i (K.k * K.nm) z = z → F.J i (K.k * K.nm) w = w → z = w :=
    fun i z w hz hw =>
    (fix_unique F i hz).trans (fix_unique F i hw).symm
  have hJa : ∀ i, F.J i (K.k * K.nm) (M.a i) = M.a i := fun i => by rw [F.Ja, hsub]
  have hP : Differentiable ℂ (f K.c)^[K.k * K.nm] := (differentiable_f K.c).iterate _
  have hlift : ∀ i z, (f K.c)^[K.k * K.nm] (M.q i (F.J i (K.k * K.nm) z)) = M.q i z := fun i z => by
    have := F.Jq i (K.k * K.nm) z; rwa [hqsub] at this
  have hsep : ∀ i, ∀ z, ‖ycay (M.a i) z‖ ≤ 1 - a / K.k → Sep (M.q i) z (1 / 10) := by
    intro i z hz
    set U := ycay (M.a i) z with hUd
    have hU1 : ‖U‖ < 1 := norm_ycay_lt _ _
    have ht : ∀ t ∈ Icc (0 : ℝ) 1, ‖(t : ℂ) * U‖ ≤ ‖U‖ := fun t ht => by
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]; exact mul_le_of_le_one_left (norm_nonneg
        _) ht.2
    set x : ℝ → ℍ := fun t => UpperHalfPlane.ofComplex (cay (M.a i) (t * U)) with hx
    have hxc : ∀ t ∈ Icc (0 : ℝ) 1, (x t : ℂ) = cay (M.a i) (t * U) := fun t h => by
      rw [hx]; exact congrArg _ (UpperHalfPlane.ofComplex_apply_of_im_pos (cay_im _ ((ht t
        h).trans_lt hU1)))
    have hxy : ∀ t ∈ Icc (0 : ℝ) 1, ycay (M.a i) (x t) = t * U := fun t h => by
      obtain ⟨w, hw⟩ := ycay_surj (M.a i) ((ht t h).trans_lt hU1)
      have : x t = w := UpperHalfPlane.ext (by rw [hxc t h, ← hw, cay_ycay])
      rw [this, hw]
    have hx0 : x 0 = M.a i := UpperHalfPlane.ext (by rw [hxc 0 (by simp)]; simp [cay_zero])
    have hx1 : x 1 = z := UpperHalfPlane.ext (by rw [hxc 1 (by simp), ofReal_one, one_mul,
      cay_ycay])
    have hcont : ContinuousOn x (Icc 0 1) := by
      rw [UpperHalfPlane.isEmbedding_coe.continuousOn_iff]
      refine ContinuousOn.congr (f := fun t : ℝ => cay (M.a i) (t * U)) (fun t h => ?_)
        fun t h => hxc t h
      have h1 := (diff_cay (M.a i) ((ht t h).trans_lt hU1)).continuousAt
      exact (ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) * U) h1 (by fun_prop)).continuousWithinAt
    have h0 : Sep (M.q i) (x 0) (1 / 10) := fun y hy hne => by
      rw [hx0] at hy hne ⊢
      have h2 := sep_cycle (p := M.q i) (x := M.a i) (y := y) K.Y_open K.c_nmem K.f_Y (K.v_cycle i)
        K.μ_ne (fun w hw => by
          obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hw
          have := K.v_iter (i + m) m; rw [add_sub_cancel_right] at this
          rw [this]; exact K.v_Y _)
        (k := K.k) (by have := K.two_le; omega) ((mult_k hC K).trans
          (by rw [div_le_div_iff₀ hk0 (by norm_num)]; linarith))
        (M.cov_q i) (by rw [M.q_a]; exact K.v_mem i i) (by rw [hy, M.q_a]; exact K.v_mem i i) hne
      linarith
    have := sep_path (M.cov_q i) hP (F.hJ i _) (hlift i) (hfix i) hcont (by rw [hx0]; exact hJa i)
      h0
      (fun t h => hdisp i (x t) (by rw [hxy t h]; exact (ht t h).trans hz)) 1 (by simp)
    rwa [hx1] at this
  have hmatch : ∀ i j, ∀ z z', ‖ycay (M.a i) z‖ ≤ 1 - a / K.k → ‖ycay (M.a j) z'‖ ≤ 1 - a / K.k →
    M.q i z = M.q j z' →
      K.v i = K.v j ∧ (i = j → z = z') := by
    intro i j z z' hz hz' h
    -- read everything in the covering `q j`
    obtain ⟨b, hb⟩ := (M.cov_q j).surj (M.q i (M.a i)) ((M.cov_q i).maps _)
    obtain ⟨g, k, hg, hk, g1, k1, g2, kg, gk, g3, -⟩ := (M.cov_q i).exists_iso (M.cov_q j) hb
    have h1 := fixed_match (M.cov_q j) hP (J := g ∘ F.J i (K.k * K.nm) ∘ k) (J' := F.J j (K.k *
      K.nm)) (v := g (M.a i)) (v' := M.a j)
      (x := g z) (x' := z') (hg.up_comp ((F.hJ i _).up_comp hk)) (F.hJ j _)
      (fun w => by simp only [Function.comp_apply]; rw [g1, hlift, k1]) (hlift j) (hfix j)
      (by simp only [Function.comp_apply]; rw [kg, hJa]) (hJa j) (hsep j z' hz')
      (fun w hw => by
        have := hdisp i z hz (k w) (by rw [← g3, gk]; linarith)
        rw [← g3, gk] at this; exact this)
      (fun w hw => hdisp j z' hz' w (by linarith)) (by rw [g1, h])
    refine ⟨by rw [← M.q_a, ← M.q_a, ← g1]; exact h1.1, ?_⟩
    rintro rfl
    exact (fixed_match (M.cov_q i) hP (F.hJ i _) (F.hJ i _) (hlift i) (hlift i) (hfix i) (hJa i)
      (hJa i) (hsep i z' hz')
      (fun w hw => hdisp i z hz w (by linarith)) (fun w hw => hdisp i z' hz' w (by linarith))
        h.symm).2 rfl
  have hD1 : ∀ u : ℂ, ‖u‖ ≤ 1 - a / K.k → ‖u‖ < 1 := fun u hu => by
    have : 0 < a / K.k := div_pos (by linarith) hk0
    linarith
  refine ⟨fun i z hz => ⟨hsep i z hz, hdisp i z hz⟩, fun i u hu u' hu' h => ?_, fun i j hij =>
    Set.disjoint_left.2 ?_⟩
  · obtain ⟨z, rfl⟩ := ycay_surj (M.a i) (hD1 u hu)
    obtain ⟨z', rfl⟩ := ycay_surj (M.a i) (hD1 u' hu')
    rw [M.P_ycay, M.P_ycay] at h
    rw [(hmatch i i z z' hu hu' h).2 rfl]
  · rintro _ ⟨u, hu, rfl⟩ ⟨u', hu', h⟩
    obtain ⟨z, rfl⟩ := ycay_surj (M.a i) (hD1 u hu)
    obtain ⟨z', rfl⟩ := ycay_surj (M.a j) (hD1 u' hu')
    rw [M.P_ycay, M.P_ycay] at h
    exact hij (K.v_inj _ _ (hmatch i j z z' hu hu' h.symm).1.symm)

end Config

end MLC.FinOrb
