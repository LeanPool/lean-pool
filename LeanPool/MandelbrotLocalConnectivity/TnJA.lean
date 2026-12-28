/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Tun
public import LeanPool.MandelbrotLocalConnectivity.PullE
public import LeanPool.MandelbrotLocalConnectivity.McLE

/-! # The tuning data, package J: the image of a full plane compact set under an embedding is full

Paper proof: `notes-review/TunPackages-proof.md`, J.
* `log_of_full`: **a continuous map from a full compact plane set to `ℂ ∖ {0}` has a continuous
  logarithm.** The set has a neighborhood in the domain of an extension whose components are
  simply connected (`nbhd`);
* `borsuk : Tun.Borsuk`: the logarithm of `h(z) - p` gives one of `w - p` on `h(A)`, so `p` is in
  the unbounded component of the complement of `h(A)` (`Sides.unbounded_of_log`). -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Tn

/-- a compact subset of a connected open set is in a compact connected subset -/
lemma cpt_conn {O Q : Set ℂ} (hO : IsOpen O) (hc : IsPreconnected O) (hQ : IsCompact Q)
    (hQO : Q ⊆ O) {a : ℂ} (ha : a ∈ O) :
    ∃ C, IsCompact C ∧ IsPreconnected C ∧ C ⊆ O ∧ Q ⊆ C ∧ a ∈ C :=
  by
  have h1 : ∀ q ∈ Q, ∃ T, IsCompact T ∧ IsPreconnected T ∧ T ⊆ O ∧ a ∈ T ∧ T ∈ 𝓝 q :=
    fun q hq =>
    by
    obtain ⟨T, t1, t2, t3, t4, t5⟩ := LitRen.arc hO hc ha (hQO hq)
    obtain ⟨ε, hε, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds (hQO hq))
    exact
      ⟨T ∪ closedBall q ε, t1.union (isCompact_closedBall _ _),
        t2.union q t5 (mem_closedBall_self hε.le) (convex_closedBall _ _).isPreconnected,
        union_subset t3 h2, Or.inl t4,
        mem_of_superset (closedBall_mem_nhds q hε) subset_union_right⟩
  choose! T t1 t2 t3 t4 t5 using h1
  obtain ⟨s, hs, hs'⟩ := hQ.elim_nhds_subcover T t5
  refine
    ⟨{ a } ∪ ⋃ q ∈ s, T q,
      isCompact_singleton.union (s.isCompact_biUnion fun q hq => t1 q (hs q hq)), ?_,
      union_subset (singleton_subset_iff.2 ha) (iUnion₂_subset fun q hq => t3 q (hs q hq)),
      hs'.trans subset_union_right, Or.inl rfl⟩
  have h2 : { a } ∪ ⋃ q ∈ s, T q = ⋃₀ (insert { a } (T '' s)) := by
    rw [sUnion_insert, sUnion_image]; rfl
  rw [h2]
  refine isPreconnected_sUnion a _ ?_ ?_
  · rintro _ (rfl | ⟨q, hq, rfl⟩)
    exacts [rfl, t4 q (hs q hq)]
  · rintro _ (rfl | ⟨q, hq, rfl⟩)
    exacts [isPreconnected_singleton, t2 q (hs q hq)]

/-- **A full compact set has small neighborhoods with simply connected components.** -/
theorem nbhd {A U : Set ℂ} (hA : IsCompact A) (hf : IsPreconnected Aᶜ) (hU : IsOpen U)
    (hAU : A ⊆ U) :
    ∃ W, IsOpen W ∧ A ⊆ W ∧ W ⊆ U ∧ ∀ z ∈ W, IsSimplyConnected (connectedComponentIn W z) :=
  by
  obtain ⟨R, hR, hAR⟩ : ∃ R : ℝ, 0 < R ∧ A ⊆ ball 0 R :=
    by
    obtain ⟨B, hB⟩ := hA.isBounded.exists_norm_le
    exact
      ⟨|B| + 1, by positivity, fun z hz =>
        mem_ball_zero_iff.2 (by linarith [hB z hz, le_abs_self B])⟩
  have hRm : (R : ℂ) ∈ sphere (0 : ℂ) R := by simp [abs_of_pos hR]
  have hs : ∀ z ∈ sphere (0 : ℂ) R, z ∈ Aᶜ := fun z hz h => by
    have := mem_ball_zero_iff.1 (hAR h); rw [mem_sphere_zero_iff_norm.1 hz] at this;
    exact lt_irrefl _ this
  obtain ⟨C, c1, c2, c3, c4, -⟩ :=
    cpt_conn hA.isClosed.isOpen_compl hf (Q := (closedBall 0 R \ U) ∪ sphere 0 R)
      (((isCompact_closedBall _ _).diff hU).union (isCompact_sphere _ _))
      (union_subset (fun z hz h => hz.2 (hAU h)) hs) (hs _ hRm)
  set W := ball (0 : ℂ) R \ C with hW
  have hWo : IsOpen W := isOpen_ball.sdiff c1.isClosed
  have hWb : Bornology.IsBounded W := isBounded_ball.subset sdiff_subset
  have hT : Wᶜ = C ∪ (ball (0 : ℂ) R)ᶜ := by ext z; simp only [hW,
    mem_compl_iff, Set.mem_sdiff, mem_union]; tauto
  have hTc : IsPreconnected Wᶜ := by
    rw [hT]
    exact
      c2.union (R : ℂ) (c4 (Or.inr hRm))
        (fun h => by
          rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hRm] at h
          exact lt_irrefl _ h)
        (Sides.compl_ball 0 hR)
  have hTu : ¬Bornology.IsBounded Wᶜ := fun h => by
    have := h.union hWb
    rw [compl_union_self] at this; exact NormedSpace.unbounded_univ ℝ ℂ this
  refine ⟨W, hWo, fun z hz => ⟨hAR hz, fun h => c3 h hz⟩, fun z hz => ?_, fun z hz => ?_⟩
  · by_contra h; exact hz.2 (c4 (Or.inl ⟨ball_subset_closedBall hz.1, h⟩))
  set V := connectedComponentIn W z with hV
  have hVo : IsOpen V := hWo.connectedComponentIn
  refine
    TauCeti.isSimplyConnected_of_filledHull_subset hVo
      ⟨⟨z, mem_connectedComponentIn hz⟩, isPreconnected_connectedComponentIn⟩ fun b hb => ?_
  by_contra hbV
  rw [TauCeti.mem_filledHull_iff] at hb
  have hWV : Wᶜ ⊆ Vᶜ :=
    compl_subset_compl.2
      (connectedComponentIn_subset _ _)
        -- a connected set in `ℂ ∖ V` with `b` and `ℂ ∖ W`
  obtain ⟨S, s1, s2, s3, s4⟩ : ∃ S, IsPreconnected S ∧ S ⊆ Vᶜ ∧ b ∈ S ∧ Wᶜ ⊆ S :=
    by
    by_cases hbW : b ∈ W
    · set V' := connectedComponentIn W b with hV'
      have o' : IsOpen V' := hWo.connectedComponentIn
      have hb' : b ∈ V' := mem_connectedComponentIn hbW
      obtain ⟨x, hx⟩ : (frontier V').Nonempty :=
        by
        by_contra h
        rw [not_nonempty_iff_eq_empty, frontier_eq_empty_iff] at h
        rcases h with h | h
        · rw [h] at hb'; exact hb'
        · exact
            NormedSpace.unbounded_univ ℝ ℂ
              (h ▸ hWb.subset (connectedComponentIn_subset _ _))
      have hxW : x ∈ Wᶜ := by
        have := Near.frontier_comp (Γ := Wᶜ) hWo.isClosed_compl b (by rwa [compl_compl]);
        exact this
      have hdis : Disjoint V' V :=
        disjoint_left.2 fun v h1 h2 =>
          hbV (by
              rw [hV, connectedComponentIn_eq h2, ← connectedComponentIn_eq h1]
              exact hb')
      refine
        ⟨closure V' ∪ Wᶜ,
          isPreconnected_connectedComponentIn.closure.union x (frontier_subset_closure hx)
            hxW hTc,
          union_subset (fun v h1 h2 => ?_) hWV, Or.inl (subset_closure hb'),
          subset_union_right⟩
      exact disjoint_left.1 (hdis.closure_left hVo) h1 h2
    · exact ⟨Wᶜ, hTc, hWV, hbW, Subset.rfl⟩
  exact hTu (hb.subset (s4.trans (s1.subset_connectedComponentIn s3 s2)))

/-- **Continuous logarithms on full compact sets.** -/
theorem log_of_full {A : Set ℂ} (hA : IsCompact A) (hf : IsPreconnected Aᶜ) {g : ℂ → ℂ}
    (hg : ContinuousOn g A) (h0 : ∀ z ∈ A, g z ≠ 0) :
    ∃ l : ℂ → ℂ, ContinuousOn l A ∧ ∀ z ∈ A, exp (l z) = g z := by
  classical
  obtain ⟨G, hG⟩ :=
    ContinuousMap.exists_restrict_eq hA.isClosed
      (⟨A.domRestrict g, continuousOn_iff_continuous_domRestrict.1 hg⟩ : C(A, ℂ))
  have hGg : ∀ z ∈ A, G z = g z := fun z hz => DFunLike.congr_fun hG ⟨z, hz⟩
  obtain ⟨W, w1, w2, w3, w4⟩ :=
    nbhd hA hf (isOpen_ne_fun G.continuous continuous_const : IsOpen {z | G z ≠ 0})
      fun z hz => by change G z ≠ 0; rw [hGg z hz]; exact h0 z hz
  have h1 :
    ∀ V : Set ℂ,
      ∃ l : ℂ → ℂ,
        (∃ z ∈ W, V = connectedComponentIn W z) →
          ContinuousOn l V ∧ ∀ z ∈ V, exp (l z) = G z :=
    fun V => by
    by_cases h : ∃ z ∈ W, V = connectedComponentIn W z
    · obtain ⟨z, hz, rfl⟩ := h
      obtain ⟨l, l1, l2⟩ :=
        exists_continuousOn_eqOn_exp_comp (w4 z hz) w1.connectedComponentIn
          G.continuous.continuousOn
          (by rintro ⟨x, hx, e⟩; exact w3 (connectedComponentIn_subset _ _ hx) e)
      exact ⟨l, fun _ => ⟨l1, fun x hx => l2 hx⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose L hL using h1
  refine ⟨fun z => L (connectedComponentIn W z) z, fun z hz => ?_, fun z hz => ?_⟩
  · have hzV := mem_connectedComponentIn (w2 hz)
    have h2 :=
      ((hL _ ⟨z, w2 hz, rfl⟩).1.continuousAt (w1.connectedComponentIn.mem_nhds hzV))
    refine (h2.congr ?_).continuousWithinAt
    filter_upwards [w1.connectedComponentIn.mem_nhds hzV] with x hx
    rw [connectedComponentIn_eq hx]
  · rw [← hGg z hz]; exact (hL _ ⟨z, w2 hz, rfl⟩).2 z (mem_connectedComponentIn (w2 hz))

/-- **Package J.** -/
theorem borsuk : Tun.Borsuk := fun A h hA hf hc hi =>
  by
  have hK : IsCompact (h '' A) := hA.image_of_continuousOn hc
  refine Sides.full_iff hK fun p hp => ?_
  by_contra hpK
  obtain ⟨l, l1, l2⟩ :=
    log_of_full hA hf (g := fun z => h z - p) (hc.sub continuousOn_const) fun z hz e =>
      hpK ⟨z, hz, sub_eq_zero.1 e⟩
  obtain ⟨g1, g2⟩ :
    ContinuousOn (Function.invFunOn h A) (h '' A) ∧
      ∀ z ∈ A, Function.invFunOn h A (h z) = z :=
    ⟨PlaneRest.cont_inv hA hc hi, fun z hz => hi.leftInvOn_invFunOn hz⟩
  refine
    Sides.unbounded_of_log hK hpK (l := fun w => l (Function.invFunOn h A w))
      (l1.comp g1 ?_) ?_ (TauCeti.mem_filledHull_iff.1 hp)
  · rintro _ ⟨z, hz, rfl⟩; rw [g2 z hz]; exact hz
  · rintro _ ⟨z, hz, rfl⟩; simp only [g2 z hz]; exact l2 z hz

end MLC.Tn
