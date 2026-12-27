/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ModelFactsC
public import LeanPool.MandelbrotLocalConnectivity.AlignActualZ
public import LeanPool.MandelbrotLocalConnectivity.TopPlane
public import LeanPool.MandelbrotLocalConnectivity.ArmTen

/-!
# The structure of a superattracting quadratic polynomial, IV: `AlignActual.ModelFacts`

`one`: a component of `K \ VBar` has at most one limit point on `VBar`, for a full locally
connected `K` (from `Prim.JordanFact` and `Prim.ArcFact`). `modelFacts`: the hypothesis
`AlignActual.ModelFacts` from
`Ident.RiemannMapping`, `CoverFacts.Caratheodory`, `CoverFacts.HypJordan`, `Prim.JordanFact`,
`Prim.ArcFact` (fields of `PlaneFacts`), `ArmWire.JuliaExt` (a field of `VertexRest`) and the
Böttcher coordinate at `∞`
(`RecordWire.Boe`, a field of `RayRest`). All are ACCEPTED and already in the top theorem.
-/

@[expose] public section

open Set Filter Topology Metric Complex Function
open MLC.Thurston (z)

namespace MLC.MFacts
open MLC.Prim MLC.CoverFacts MLC.Centers MLC.Delay MLC.FinOrb

variable {a : ℂ} {p : ℕ} {V W K : Set ℂ}

/-- in a locally connected set the components of relatively open sets are relatively open -/
lemma comp_rel (hK : KahnTree.LC K) {O : Set ℂ} (hO : IsOpen O) (w : ℂ) :
    ∃ O', IsOpen O' ∧ K ∩ O' = connectedComponentIn (K ∩ O) w :=
  by
  set D := connectedComponentIn (K ∩ O) w with hD
  have hDs : D ⊆ K ∩ O := connectedComponentIn_subset _ _
  refine
    ⟨⋃₀ {U | IsOpen U ∧ K ∩ U ⊆ D}, isOpen_sUnion fun U hU => hU.1,
      Subset.antisymm ?_ fun u hu => ⟨(hDs hu).1, ?_⟩⟩
  · rintro u ⟨hu, U, hU, huU⟩; exact hU.2 ⟨hu, huU⟩
  · obtain ⟨N, n1, n2, n3, n4⟩ := hK u (hDs hu).1 O (hO.mem_nhds (hDs hu).2)
    have h1 : N ⊆ D := by
      rw [hD, connectedComponentIn_eq hu]
      exact n2.subset_connectedComponentIn n3 fun y hy => ⟨(n1 hy).2, (n1 hy).1⟩
    obtain ⟨U, hU, huU, hUN⟩ := mem_nhdsWithin.1 n4
    exact mem_sUnion.2 ⟨U, ⟨hU, fun y hy => h1 (hUN ⟨hy.2, hy.1⟩)⟩, huU⟩

/-- an arc from a component `C` of `K \ VBar` to a point near `x ∈ VBar ∩ CBar` -/
lemma reach (hAF : ArcFact) (hKc : IsCompact K) (hK : KahnTree.LC K) {F : Set ℂ}
    (hF : IsClosed F) (hFK : F ⊆ K) {w x : ℂ} (hxF : x ∈ F)
    (hx : x ∈ closure (connectedComponentIn (K \ F) w)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c ∈ connectedComponentIn (K \ F) w,
      ∃ x' ∈ F, x' ∈ ball x ε ∧ ∃ A ⊆ K, Arc c x' A ∧ A ∩ F = { x' } :=
  by
  set C := connectedComponentIn (K \ F) w
  have hCs : C ⊆ K \ F := connectedComponentIn_subset _ _
  obtain ⟨O', o1, o2⟩ := comp_rel hK (isOpen_ball (x := x) (ε := ε)) x
  have hxD : x ∈ connectedComponentIn (K ∩ ball x ε) x :=
    mem_connectedComponentIn ⟨hFK hxF, mem_ball_self hε⟩
  have hxO : x ∈ O' := by rw [← o2] at hxD; exact hxD.2
  obtain ⟨c, hc, hcC⟩ := mem_closure_iff.1 hx O' o1 hxO
  have hcD : c ∈ K ∩ O' := ⟨(hCs hcC).1, hc⟩
  obtain ⟨A, hA, hA'⟩ :=
    hAF K hKc hK.space O' o1 (by rw [o2]; exact isPreconnected_connectedComponentIn) c hcD x
      ⟨hFK hxF, hxO⟩
  obtain ⟨x', hx', A', k1, k2, k3⟩ := hA'.first hF hxF
  have h1 : A ⊆ K ∩ ball x ε := hA.trans (by rw [o2]; exact connectedComponentIn_subset _ _)
  exact
    ⟨c, hcC, x', hx', (h1 (k1 k2.right_mem)).2, A', k1.trans (h1.trans inter_subset_left),
      k2, k3⟩

/-- **The field `one`** -/
theorem one (hJo : Prim.JordanFact) (hAF : ArcFact) (hKc : IsCompact K) (hK : KahnTree.LC K)
    (hKf : IsPreconnected Kᶜ) (hV : Prim.Comp K V) {g : ℂ → ℂ} (hg : JordanChart g)
    (hgV : g '' ball 0 1 = V)
    {w : ℂ} : (closure (connectedComponentIn (K \ closure V) w) ∩ closure V).Subsingleton := by
  rintro x ⟨hx, hxV⟩ y ⟨hy, hyV⟩
  by_contra hne
  have hF : closure V ⊆ K := closure_minimal hV.sub hKc.isClosed
  have hd : 0 < dist x y / 2 := half_pos (dist_pos.2 hne)
  obtain ⟨c, hc, x', hx', hxb, A, hAK, hA, hAF'⟩ := reach hAF hKc hK isClosed_closure hF hxV hx hd
  obtain ⟨c', hc', y', hy', hyb, A', hAK', hA', hAF''⟩ := reach hAF hKc hK isClosed_closure hF hyV
      hy hd
  have hne' : x' ≠ y' := fun h => by
    have h1 := mem_ball.1 hxb
    have h2 := mem_ball.1 hyb
    rw [← h] at h2
    linarith [dist_triangle_left x y x']
  set C := connectedComponentIn (K \ closure V) w
  have hCs : C ⊆ K \ closure V := connectedComponentIn_subset _ _
  obtain ⟨O', o1, o2⟩ := comp_rel hK (isClosed_closure (s := V)).isOpen_compl w
  have o2 : K ∩ O' = C := o2
  obtain ⟨E, hE, hE'⟩ := hAF K hKc hK.space O' o1 (by rw [o2]; exact
      isPreconnected_connectedComponentIn) c (o2 ▸ hc) c' (o2 ▸ hc')
  rw [o2] at hE
  obtain ⟨E₁, e1, e2⟩ := hA.symm.triangle hE'
  obtain ⟨E₂, e3, e4⟩ := e2.triangle hA'
  have hEs : E₂ ⊆ (A ∪ E) ∪ A' := e3.trans (union_subset_union_left _ e1)
  have hEK : E₂ ⊆ K := hEs.trans (union_subset (union_subset hAK (hE.trans (hCs.trans
      sdiff_subset))) hAK')
  have hEV : E₂ ∩ closure V ⊆ {x', y'} := by
    rintro v ⟨hv, hvV⟩
    rcases hEs hv with (h | h) | h
    · left; have : v ∈ A ∩ closure V := ⟨h, hvV⟩; rwa [hAF'] at this
    · exact absurd hvV (hCs (hE h)).2
    · right; have : v ∈ A' ∩ closure V := ⟨h, hvV⟩; rwa [hAF''] at this
  -- the arc through `V`
  have hcl : g '' closedBall 0 1 = closure V := by rw [ParamFacts.jordan_closure hg, hgV]
  obtain ⟨b, hb, hbx⟩ : x' ∈ g '' closedBall 0 1 := hcl ▸ hx'
  obtain ⟨b', hb', hby⟩ : y' ∈ g '' closedBall 0 1 := hcl ▸ hy'
  obtain ⟨l, l1, l2, l3, l4, -, l5, l6⟩ := exists_leg (p := b) (q := b')
      (by rintro rfl; exact hne' (hbx.symm.trans hby)) (mem_closedBall_zero_iff.1 hb)
      (mem_closedBall_zero_iff.1 hb')
  have hlm : MapsTo l (Icc 0 1) (closedBall 0 1) := fun t ht => mem_closedBall_zero_iff.2 (l5 t ht)
  have hB : Arc x' y' ((g ∘ l) '' Icc 0 1) := ⟨g ∘ l, 0, 1, zero_le_one, hg.cont.comp l1 hlm,
      hg.inj.comp l2 hlm, by simp [l3, hbx], by simp [l4, hby], rfl⟩
  have hBV : (g ∘ l) '' Icc 0 1 ⊆ closure V := by
    rintro _ ⟨t, ht, rfl⟩
    exact hcl ▸ mem_image_of_mem _ (hlm ht)
  obtain ⟨W, hW, hW'⟩ := hJo K hKc hKf x' y' E₂ _ hne' e4 hB
    (Subset.antisymm (fun v hv => hEV ⟨hv.1, hBV hv.2⟩) (by rintro v (rfl | rfl); exacts
        [⟨e4.left_mem, hB.left_mem⟩, ⟨e4.right_mem, hB.right_mem⟩])) (union_subset hEK (hBV.trans
        hF))
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmid : g (l (1 / 2)) ∈ V := hgV ▸ mem_image_of_mem _ (mem_ball_zero_iff.2 (l6 _ ⟨by
      norm_num, by norm_num⟩))
  have hVW : V = W := by
    by_contra h
    exact disjoint_left.1 (hV.disj hW h) hmid (hW' (Or.inr ⟨1 / 2, hhalf, rfl⟩))
  subst hVW
  -- the first arc would consist of its ends
  obtain ⟨γ, s, t, hst, k1, k2, k3, k4, k5⟩ := e4
  have hst' : s < t := lt_of_le_of_ne hst fun h => hne' (by rw [← k3, ← k4, h])
  have m0 : (s + t) / 2 ∈ Icc s t := ⟨by linarith, by linarith⟩
  have hm : γ ((s + t) / 2) ∈ E₂ := k5 ▸ mem_image_of_mem _ m0
  rcases hEV ⟨hm, hW' (Or.inl hm)⟩ with h | h
  · have := k2 m0 (left_mem_Icc.2 hst) (h.trans k3.symm); linarith
  · have := k2 m0 (right_mem_Icc.2 hst) ((mem_singleton_iff.1 h).trans k4.symm); linarith

/-- the coordinate of `V`: the inverse of a centered chart -/
noncomputable def crd (a : ℂ) (V : Set ℂ) : ℂ → ℂ := by
  classical exact if h : ∃ g, Ch a V g then invFunOn h.choose (closedBall 0 1) else id

lemma crd_spec (h : ∃ g, Ch a V g) :
    ∃ g,
      Ch a V g ∧
        ContinuousOn (crd a V) (closure V) ∧
          ∀ b ∈ closedBall (0 : ℂ) 1, crd a V (g b) = b :=
  by
  classical
  have G := h.choose_spec
  have e : crd a V = invFunOn h.choose (closedBall 0 1) := by unfold crd; exact dite_eq_left h
  have h1 : ∀ b ∈ closedBall (0 : ℂ) 1, crd a V (h.choose b) = b := fun b hb => by
    rw [e]
    exact G.J.inj.leftInvOn_invFunOn hb
  obtain ⟨χ, x1, x2⟩ := exists_inv (isCompact_closedBall (0 : ℂ) 1) G.J.cont G.J.inj
  rw [G.cl] at x1
  refine ⟨_, G, x1.congr fun w hw => ?_, h1⟩
  rw [← G.cl] at hw
  obtain ⟨b, hb, rfl⟩ := hw
  rw [h1 b hb, x2 b hb]

/-- a map that is `b ↦ u b^d` in the charts maps rays into rays -/
lemma ray_map {T : ℂ → ℂ} {g h : ℂ → ℂ} (G : Ch a V g)
    (hg : ∀ b ∈ closedBall (0 : ℂ) 1, crd a V (g b) = b)
    (hh : ∀ b ∈ closedBall (0 : ℂ) 1, crd a W (h b) = b) {u : ℂ} {d : ℕ} (hu : ‖u‖ = 1)
    (hT : ∀ b ∈ closedBall (0 : ℂ) 1, T (g b) = h (u * b ^ d)) (e : ℂ) :
    ∃ e', ∀ w ∈ closure V, crd a V w ∈ Prim.ray e → crd a W (T w) ∈ Prim.ray e' :=
  by
  refine ⟨u * e ^ d, fun w hw h1 => ?_⟩
  rw [← G.cl] at hw
  obtain ⟨b, hb, rfl⟩ := hw
  rw [hg b hb] at h1
  have hm : u * b ^ d ∈ closedBall (0 : ℂ) 1 :=
    by
    rw [mem_closedBall_zero_iff] at hb ⊢
    rw [norm_mul, hu, one_mul, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb
  rw [hT b hb, hh _ hm]
  obtain ⟨t, ht, rfl⟩ := h1
  exact ⟨t ^ d, by positivity, by push_cast; ring⟩

/-- **The structure of a superattracting quadratic polynomial** -/
theorem exists_model (hRM : Ident.RiemannMapping) (hC : Caratheodory) (hJ : HypJordan)
    (hJo : Prim.JordanFact) (hAF : ArcFact) (hJE : ArmWire.JuliaExt) (hp : 0 < p)
    (h0 : z a p = 0) {Φ : ℂ → ℂ} (hΦ : ArcOrder.Boettcher a Φ) : Prim.Model a p (crd a) :=
  by
  have hch : ∀ V, Prim.Comp (fill a) V → ∃ g, Ch a V g := fun V hV =>
    chart_all hp h0 hRM hC hJ hV
  have hcr := fun V hV => crd_spec (hch V hV)
  obtain ⟨γ, γ1, γ2⟩ := julia_path hJE hp h0 hΦ
  have hnull : ∀ ε > 0, {V | Prim.Comp (fill a) V ∧ ε < diam V}.Finite := fun ε hε =>
    null hp h0 hRM hC hJ hε
  have hJl : KahnTree.LC (frontier (fill a)) := γ2 ▸ path_lc γ1
  have hJc : IsPreconnected (frontier (fill a)) := γ2 ▸ isPreconnected_Icc.image _ γ1
  have hlc := fill_lc hnull hch hJl
  have hfull : IsPreconnected (fill a)ᶜ := RootActual.Kf_full a
  refine
    ⟨hp, h0,
      ⟨fill_cpt a, fill_conn hJc, hfull, hlc.space, hnull, fun V hV w _ => ?_, fun V hV =>
        ?_, fun V hV => ?_, fun V hV => ?_, fun V hV => ?_⟩,
      fun V hV e => ?_, fun V hV e => ?_, fun i => ?_, fun w hw => attr hp h0 hRM hw,
      fun n hn w hw => rep hp h0 hn hw⟩
  · obtain ⟨g, G⟩ := hch V hV
    exact one hJo hAF (fill_cpt a) hlc hfull hV G.J G.im
  · obtain ⟨g, -, h1, -⟩ := hcr V hV; exact h1
  · obtain ⟨g, G, -, h2⟩ := hcr V hV
    intro u hu v hv h
    rw [← G.cl] at hu hv
    obtain ⟨b, hb, rfl⟩ := hu
    obtain ⟨b', hb', rfl⟩ := hv
    rw [h2 b hb, h2 b' hb'] at h; rw [h]
  · obtain ⟨g, G, -, h2⟩ := hcr V hV
    rw [← G.cl, ← image_comp,
      EqOn.image_eq (f₁ := crd a V ∘ g) (f₂ := id) (fun b hb => h2 b hb), image_id]
  · obtain ⟨g, G, -, h2⟩ := hcr V hV
    have : crd a V '' (g '' ball 0 1) = ball 0 1 := by
      rw [← image_comp,
        EqOn.image_eq (f₁ := crd a V ∘ g) (f₂ := id)
          (fun b hb => h2 b (ball_subset_closedBall hb)),
        image_id]
    rwa [G.im] at this
  · obtain ⟨g, G, -, h2⟩ := hcr V hV
    have hW := hV.image (fill_cpt a)
    obtain ⟨h, H, -, h3⟩ := hcr _ hW
    have hc : f a (g 0) = h 0 := Cen.unique hp h0 hRM hW G.cen.image H.cen
    obtain ⟨u, d, hu, -, hE⟩ :=
      chart_map (T := f a) (it_diff a 1) G H (mapsTo_image _ _)
        (fun w hw h4 => hV.mem_of_int hw (int_iff.1 (hW.sub_int h4)))
        (fun w hw =>
          ⟨fun h4 => by
            obtain ⟨-, m, i, hi⟩ := H.cen
            apply Cen.unique hp h0 hRM hV ?_ G.cen
            exact ⟨hw, m + 1, i, by rw [iterate_succ_apply, h4, hi]⟩,
            fun h4 => by rw [h4, hc]⟩)
    exact ray_map G h2 h3 hu hE e
  · obtain ⟨g, G, -, h2⟩ := hcr V hV
    have hW := hV.neg
    obtain ⟨h, H, -, h3⟩ := hcr _ hW
    have hc : -g 0 = h 0 := Cen.unique hp h0 hRM hW G.cen.neg H.cen
    obtain ⟨u, d, hu, -, hE⟩ :=
      chart_map (T := fun w => -w) differentiable_neg G H (mapsTo_image _ _)
        (fun w _ h4 => by
          obtain ⟨v, hv, h5⟩ := h4
          exact neg_injective h5 ▸ hv)
        (fun w _ => ⟨fun h4 => neg_injective (h4.trans hc.symm), fun h4 => by rw [h4, hc]⟩)
    exact ray_map G h2 h3 hu hE e
  · obtain ⟨g, G, -, h2⟩ := hcr _ (U_comp hp h0 i)
    rw [Cen.unique hp h0 hRM (U_comp hp h0 i) (cen_U hp h0 i) G.cen]
    exact h2 0 (mem_closedBall_self zero_le_one)

/--
**`AlignActual.ModelFacts` from textbook theorems that the top theorem already assumes** (all
ACCEPTED).
-/
theorem modelFacts (hRM : Ident.RiemannMapping) (hC : Caratheodory) (hJ : HypJordan)
    (hJo : Prim.JordanFact) (hAF : ArcFact) (hJE : ArmWire.JuliaExt) {Y : ℂ → ℂ → ℂ}
    (hY : RecordWire.Boe Y) : AlignActual.ModelFacts := fun a p Mo hp =>
  by
  have hp0 : 0 < p := by omega
  have h0 : z a p = 0 := Mo.per
  have hG : Gr a 0 = 0 := by
    have := interior_subset (z_int hp0 h0 0)
    rw [fill_eq] at this; exact this
  exact
    ⟨_,
      exists_model hRM hC hJ hJo hAF hJE hp0 h0
        (ArmTen.ext_boettcher (ParamFacts.ext_of_boe hY) hG)⟩

/-- the same with the hypotheses of `mlc₁₈` -/
theorem modelFacts' (P : PlaneFacts) {Y : ℂ → ℂ → ℂ} {Φ : ℂ → ℂ} (B : RayRest Y Φ)
    (C : VertexRest) : AlignActual.ModelFacts :=
  modelFacts P.riemann P.cara P.hyp P.jordan P.arc C.julia B.boe

end MLC.MFacts
