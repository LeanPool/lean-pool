/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.YzP
public import LeanPool.MandelbrotLocalConnectivity.YzM

/-! # The parameter pieces (`Q_sc`, `Q_ext`)

Paper proof: `notes-review/Yoccoz-proof.md`, 10.6.
* `persist`: Hurwitz's theorem along a connected set of points that move holomorphically;
* `Q_open`, `Q_low`, `Q_not`, `Q_anti`: the parameter pieces are open and nested, and the
  parameters in `Q_n` are not on their own graph of depth `n`;
* `Q_sc`: **they are simply connected**;
* `Q_ext`: over `Q_n` the graph of depth `n + 1` moves. -/

public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Yoc
open MLC.Fib MLC.Btt MLC.FinOrb MLC.StarRot MLC.LitRen MLC.DynR
open MLC.Pseudo (Lands)

variable {Θ : Finset ℝ} {W U : Set ℂ} {α : ℂ → ℂ} {c c₀ d : ℂ} {s n m j : ℕ} {φ φ' t : ℝ}

lemma sc_of_holes (hU : IsOpen U) (hc : IsConnected U)
    (h :
      ∀ V : Set ℂ, IsOpen V → Bornology.IsBounded V → V.Nonempty → frontier V ⊆ U → V ⊆ U) :
    IsSimplyConnected U :=
  by
  refine TauCeti.isSimplyConnected_of_filledHull_subset hU hc fun b hb => ?_
  by_contra hbU
  obtain ⟨V, hVo, hbV, hVc, hVU⟩ :=
    hU.isClosed_compl.exists_isOpen_isCompact_closure_disjoint_frontier
      (Metric.isCompact_of_isClosed_isBounded hU.isClosed_compl.connectedComponentIn
        (TauCeti.mem_filledHull_iff.1 hb))
  have h1 := hbV (mem_connectedComponentIn hbU)
  exact
    hbU
      (h V hVo (hVc.isBounded.subset subset_closure) ⟨b, h1⟩
        (fun z hz => by by_contra h; exact disjoint_left.1 hVU hz h) h1)

lemma holes_sc (hU : IsOpen U) (hs : IsSimplyConnected U) {V : Set ℂ}
    (hVb : Bornology.IsBounded V) (hf : frontier V ⊆ U) : V ⊆ U := fun x hx =>
  by
  by_cases h : x ∈ frontier V
  · exact hf h
  · exact
      TwoRiemann.no_holes hU hs hf
        (Metric.isCompact_of_isClosed_isBounded isClosed_frontier
          (hVb.closure.subset frontier_subset_closure))
        h
        (TauCeti.mem_filledHull_iff.1
          (TauCeti.subset_filledHull_of_frontier_subset hVb subset_rfl hx))

lemma frontier_ne {V : Set ℂ} (hb : Bornology.IsBounded V) (hne : V.Nonempty) :
    (frontier V).Nonempty := by
  by_contra h
  rcases
    isClopen_iff.1 (isClopen_iff_frontier_eq_empty.2 (not_nonempty_iff_eq_empty.1 h)) with
    h | h
  · exact hne.ne_empty h
  · exact NormedSpace.unbounded_univ ℝ ℂ (h ▸ hb)

/--
**zeros persist**: if `p(c)` does not meet the moving points `H_c(a)`, `a ∈ A`, on the boundary of
`V`, and meets one of them in `V`, then it meets each of them in `V`
-/
theorem persist {V A : Set ℂ} {H : ℂ → ℂ → ℂ} {p : ℂ → ℂ} (hW : IsOpen W)
    (hWc : IsPreconnected W) (hV : IsOpen V) (hb : Bornology.IsBounded V)
    (hVW : closure V ⊆ W) (hH : ∀ a, DifferentiableOn ℂ (fun c => H c a) W)
    (hHc : ContinuousOn (fun x : ℂ × ℂ => H x.1 x.2) (W ×ˢ univ))
    (hp : DifferentiableOn ℂ p W) (hA : IsPreconnected A)
    (hf : ∀ c ∈ frontier V, ∀ a ∈ A, p c ≠ H c a) {a₁ a₂ : ℂ} (h1 : a₁ ∈ A) (h2 : a₂ ∈ A)
    (h : ∃ c ∈ V, p c = H c a₁) : ∃ c ∈ V, p c = H c a₂ :=
  by
  have : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.1 hA
  have hsub := subset_closure.trans hVW
  suffices hS : {a : A | ∃ c ∈ V, p c = H c a} = univ from
    (hS ▸ mem_univ (⟨a₂, h2⟩ : A) : (⟨a₂, h2⟩ : A) ∈ {a : A | ∃ c ∈ V, p c = H c a})
  refine IsClopen.eq_univ ⟨?_, isOpen_iff_mem_nhds.2 ?_⟩ ⟨⟨a₁, h1⟩, h⟩
  · have : CompactSpace (closure V) :=
      isCompact_iff_compactSpace.1
        (Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure)
    have e :
      {a : A | ∃ c ∈ V, p c = H c a} =
        Prod.snd '' {x : closure V × A | p x.1 = H x.1 x.2} :=
      by
      ext a; constructor
      · rintro ⟨c, hc, e⟩; exact ⟨(⟨c, subset_closure hc⟩, a), e, rfl⟩
      · rintro ⟨⟨c, a⟩, e, rfl⟩
        refine ⟨c, ?_, e⟩
        by_contra hc
        exact hf c (by rw [hV.frontier_eq]; exact ⟨c.property, hc⟩) a a.property e
    rw [e]
    refine isClosedMap_snd_of_compactSpace _ (isClosed_eq ?_ ?_)
    · exact
        hp.continuousOn.comp_continuous (f := fun x : closure V × A => (x.1 : ℂ))
          (by fun_prop) fun x => hVW x.1.property
    · exact
        hHc.comp_continuous (f := fun x : closure V × A => ((x.1 : ℂ), (x.2 : ℂ)))
          (by fun_prop) fun x => ⟨hVW x.1.property, mem_univ _⟩
  · rintro ⟨a, ha⟩ ⟨c, hc, e⟩
    obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV c hc
    have hd : ∀ a, DifferentiableOn ℂ (fun c => p c - H c a) W := fun a => hp.sub (hH a)
    refine
      continuous_subtypeVal.continuousAt.eventually (p := fun b : ℂ =>
        ∃ c ∈ V, p c = H c b) ?_
    have h3 :=
      HC.hurwitz (l := 𝓝 a) (F := fun b c => p c - H c b) (g := fun c => p c - H c a) (t₀ :=
        c) hr (Eventually.of_forall fun b => (hd b).mono (hrV.trans hsub)) (fun t ht => ?_)
        ((hd a).mono (hrV.trans hsub)) (sub_eq_zero.2 e) (fun h4 => ?_) hr
    · filter_upwards [h3] with b ⟨t, ht, e⟩ using ⟨t, hrV ht, sub_eq_zero.1 e⟩
    · have ht' := hsub (hrV ht)
      have h5 : ContinuousAt (fun q : ℂ × ℂ => p q.2 - H q.2 q.1) (a, t) :=
        by
        have a1 : ContinuousAt (fun q : ℂ × ℂ => p q.2) (a, t) :=
          ContinuousAt.comp (g := p) (f := Prod.snd)
            (hp.continuousOn.continuousAt (hW.mem_nhds ht')) continuousAt_snd
        have a2 : ContinuousAt (fun q : ℂ × ℂ => H q.2 q.1) (a, t) :=
          ContinuousAt.comp (g := fun x : ℂ × ℂ => H x.1 x.2) (f := fun q : ℂ × ℂ =>
            (q.2, q.1))
            (hHc.continuousAt ((hW.prod isOpen_univ).mem_nhds ⟨ht', mem_univ _⟩))
            (by fun_prop)
        exact a1.sub a2
      rw [← nhds_prod_eq]; exact h5
    · obtain ⟨b, hb'⟩ := frontier_ne hb ⟨c, hc⟩
      have h6 :=
        ((hd a).analyticOnNhd hW).eqOn_zero_of_preconnected_of_eventuallyEq_zero hWc
          (hsub hc) h4 (hVW (frontier_subset_closure hb'))
      exact hf b hb' a ha (sub_eq_zero.1 h6)

/-! ### The parameter pieces -/

lemma Base.ne_univ (B : Base Θ W α) : W ≠ univ := fun h =>
  param_unb one_pos
    (by
      have : {c | (1 : ℝ) ≤ Gr c c} = ∅ :=
        eq_empty_iff_forall_notMem.2 fun c hc =>
          absurd (B.low c (h ▸ mem_univ c)) (not_lt.2 hc)
      rw [this]; exact Bornology.isBounded_empty)

namespace Base
variable (B : Base Θ W α) (hd : d ∈ W) (hm : d ∈ Mrep)
include B

lemma Q_open (n : ℕ) : IsOpen (Q Θ W n d) := (B.open_off n).connectedComponentIn
omit B in
lemma Q_sub {n : ℕ} (h : c ∈ Q Θ W n d) : c ∈ W ∧ c ∉ G Θ n c := connectedComponentIn_subset _ _ h
omit B in
lemma Q_W (n : ℕ) : Q Θ W n d ⊆ W := fun _ h => (Q_sub h).1

omit B in
lemma lev_G (h : Gr c c = (1 / 2) ^ n) : c ∈ G Θ n c := Or.inl (by
  change Gr c _ = 1
  rw [Gr_iter, h, ← mul_pow]; norm_num)

include hd hm

lemma Q_mem (n : ℕ) : d ∈ Q Θ W n d := mem_connectedComponentIn ⟨hd, off B hm hd n⟩

/-- the levels in `Q_n` -/
lemma Q_low (h : c ∈ Q Θ W n d) : Gr c c < (1 / 2) ^ n :=
  by
  by_contra! h1
  obtain ⟨x, hx, e⟩ :=
    isPreconnected_connectedComponentIn.intermediate_value (B.Q_mem hd hm n) h
      gr_cont.continuousOn ⟨by rw [gr_M hm.1]; positivity, h1⟩
  exact (Q_sub hx).2 (lev_G e)

lemma Q_not (h : c ∈ Q Θ W n d) (hj : j ≤ n) : c ∉ E Θ j c := fun h1 => by
  rcases B.E_mono (Q_sub h).1 hj h1 with h2 | h2
  · exact (Q_sub h).2 h2
  · have h2 : 1 ≤ Gr c ((f c)^[n] c) := h2
    rw [Gr_iter] at h2
    have h3 := mul_lt_mul_of_pos_left (B.Q_low hd hm h) (show (0 : ℝ) < 2 ^ n by positivity)
    rw [← mul_pow] at h3; norm_num at h3; linarith

lemma Q_anti (h : m ≤ n) : Q Θ W n d ⊆ Q Θ W m d :=
  isPreconnected_connectedComponentIn.subset_connectedComponentIn (B.Q_mem hd hm n)
    fun _ hc => ⟨(Q_sub hc).1, fun h1 => B.Q_not hd hm hc h (G_sub_E h1)⟩

omit hd hm in
lemma Q_ne (n : ℕ) : Q Θ W n d ≠ univ := fun h => B.ne_univ (univ_subset_iff.1 (h ▸ Q_W n))

/-- **no holes in the parameter pieces** -/
theorem Q_sc (n : ℕ) : IsSimplyConnected (Q Θ W n d) :=
  by
  refine
    sc_of_holes (B.Q_open n) ⟨⟨d, B.Q_mem hd hm n⟩, isPreconnected_connectedComponentIn⟩
      fun V hV hVb hVn hf => ?_
  have hVW : V ⊆ W := holes_sc B.opn B.conn hVb (hf.trans (Q_W n))
  have hcl : closure V ⊆ W := by
    rw [closure_eq_self_union_frontier]
    exact union_subset hVW (hf.trans (Q_W n))
  -- There is no point of level `≥ 2⁻ⁿ` in `V`.
  have hlow : ∀ c ∈ V, Gr c c < (1 / 2) ^ n := fun c hc =>
    by
    by_contra! h1
    refine param_unb (s := (1 / 2) ^ n) (by positivity) (hVb.subset ?_)
    by_contra h2
    obtain ⟨x, hx, hx'⟩ := not_subset.1 h2
    obtain ⟨u, hu, hu'⟩ :=
      (param_up (s := (1 / 2) ^ n) (by positivity)).inter_frontier_nonempty (V := V)
        ⟨c, h1, hc⟩ ⟨x, hx, hx'⟩
    exact absurd (B.Q_low hd hm (hf hu')) (not_lt.2 hu)
  obtain ⟨ψ, N, X⟩ := exists_ext (s := 0) B Subset.rfl B.opn B.conn B.ne_univ hd (by simp)
  have hoff : ∀ c ∈ V, c ∉ G Θ n c := fun c hc h =>
    by
    have hl : ∀ c ∈ V, Gr c ((f c)^[n] c) ≠ 1 := fun c hc h =>
      by
      rw [Gr_iter] at h
      have h3 := mul_lt_mul_of_pos_left (hlow c hc) (show (0 : ℝ) < 2 ^ n by positivity)
      rw [← mul_pow] at h3; norm_num at h3; linarith
    have key :
      ∀ θ ∈ Θ,
        ∀ t ∈ Icc (0 : ℝ) 1,
          (f c)^[n] c ≠ N.H (ψ c) (Pseudo.withEnd (α d) (dyr Yb d θ) t) :=
      fun θ hθ t ht e =>
      by
      have hG : ∀ t ∈ Icc (0 : ℝ) 1, Pseudo.withEnd (α d) (dyr Yb d θ) t ∈ G Θ 0 d :=
        fun t ht => by
        rcases ht.1.eq_or_lt with rfl | h
        · rw [Pseudo.withEnd_zero]; exact Or.inr ⟨θ, hθ, Or.inr (B.land d hd θ hθ).2⟩
        · rw [Pseudo.withEnd_ne _ _ h.ne']; exact Or.inr ⟨θ, hθ, Or.inl ⟨t, ⟨h, ht.2⟩, rfl⟩⟩
      obtain ⟨c', hc', e'⟩ :=
        persist (H := fun c z => N.H (ψ c) z) (p := fun c => (f c)^[n] c) (A :=
          Pseudo.withEnd (α d) (dyr Yb d θ) '' Icc 0 1) B.opn X.conn hV hVb hcl X.hol
          (N.cont.comp (f := fun x : ℂ × ℂ => (ψ x.1, x.2))
            ((X.diff.continuousOn.comp (t := W) continuousOn_fst
                  fun (x : ℂ × ℂ) (hx : x ∈ W ×ˢ univ) => hx.1).prodMk
              continuousOn_snd)
            fun x hx => ⟨X.ball hx.1, mem_univ _⟩)
          (fun c _ =>
            (AnalyticAt.comp (g := fun x : ℂ × ℂ => (f x.1)^[n] x.2) (f := fun c : ℂ =>
                (c, c)) (iter_an n _)
                (analyticAt_id.prod analyticAt_id)).differentiableAt.differentiableWithinAt)
          (isPreconnected_Icc.image _ (B.arc_cont hd hθ))
          (fun c hc a ha e => by
            obtain ⟨t, ht, rfl⟩ := ha
            refine (Q_sub (hf hc)).2 ?_
            have := (X.G_iff B Subset.rfl (Q_sub (hf hc)).1 le_rfl).2 (hG t ht)
            rw [← e] at this; exact this)
          (mem_image_of_mem _ ht) (mem_image_of_mem _ (right_mem_Icc.2 zero_le_one))
          ⟨c, hc, e⟩
      refine hl c' hc' ?_
      rw [show (f c')^[n] c' = N.H (ψ c') (dyr Yb d θ 1) by
          rw [e', Pseudo.withEnd_ne _ _ one_ne_zero],
        X.mot.ray c' (hVW hc') θ hθ 1 one_pos]
      exact dyr_gr hYb (B.land c' (hVW hc') θ hθ).1 le_rfl one_pos
    rcases (h : (f c)^[n] c ∈ G0 Θ c) with h | ⟨θ, hθ, ⟨t, ht, h⟩ | h⟩
    · exact hl c hc h
    · exact
        key θ hθ t ⟨ht.1.le, ht.2⟩
          (by
            rw [h, Pseudo.withEnd_ne _ _ ht.1.ne']
            exact (X.mot.ray c (hVW hc) θ hθ t ht.1).symm)
    · exact
        key θ hθ 0 ⟨le_rfl, zero_le_one⟩
          (by
            rw [h.unique (B.land c (hVW hc) θ hθ).2, Pseudo.withEnd_zero]
            exact (X.mot.al c (hVW hc)).symm)
            -- so `V` and its boundary are in one piece
  intro x hx
  set C := connectedComponentIn V x
  have hCo : IsOpen C := hV.connectedComponentIn
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hCV : C ⊆ V := connectedComponentIn_subset _ _
  obtain ⟨b, hb⟩ := frontier_ne (hVb.subset hCV) ⟨x, hxC⟩
  have hbV : b ∈ frontier V := by
    rw [hV.frontier_eq]
    refine ⟨closure_mono hCV (frontier_subset_closure hb), fun hbV => ?_⟩
    rw [hCo.frontier_eq] at hb
    obtain ⟨w, hw1, hw2⟩ :=
      mem_closure_iff.1 hb.1 _ (hV.connectedComponentIn (x := b))
        (mem_connectedComponentIn hbV)
    apply hb.2
    change b ∈ connectedComponentIn V x
    rw [connectedComponentIn_eq hw2, ← connectedComponentIn_eq hw1]
    exact mem_connectedComponentIn hbV
  have hq := hf hbV
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 (frontier_subset_closure hb) _ (B.Q_open n) hq
  have h1 : C ⊆ Q Θ W n w :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn hw2 fun c hc =>
      ⟨hVW (hCV hc), hoff c (hCV hc)⟩
  have h2 : Q Θ W n w = Q Θ W n d := (connectedComponentIn_eq hw1).symm
  exact h2 ▸ h1 hxC

/-- **the motion over `Q_n`** -/
theorem Q_ext (n : ℕ) : ∃ ψ N, Ext Θ α (Q Θ W n d) d (n + 1) ψ N :=
  exists_ext B (Q_W n) (B.Q_open n) (B.Q_sc hd hm n) (B.Q_ne n) (B.Q_mem hd hm n)
    fun _ hj _ hc => B.Q_not hd hm hc (by omega)

end Base
end MLC.Yoc
