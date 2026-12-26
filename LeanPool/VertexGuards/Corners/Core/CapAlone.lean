/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.CapSolve

/-! # Solutions for `X` alone

Lemma 10.2. For its part (a), let `G` be a solution for `X` with at most `m` vertices, and
suppose that it contains `p`. Let `E` be the set of the triangles behind `x` and `y`; if `X` is an
A, `t` also
belongs to `E`. The first two have the vertex `p`, so they are hit, and `t` is hit or supported.
By induction,
`k - m` further vertices are enough for all other triangles, so `S` has a good set of `k`
vertices, a
contradiction. `Side.no_p_core` is this argument for any such set `E`. Its hypotheses are checked in
`Side.no_p_wall` for an M_j and in `Side.no_p_jout` for an A. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

variable {D V : Type} [DecidableEq D] {r : Rule V} {S T U W T₀ : Reg D V} {d e x y o z w q c : D}
  {k j : ℕ} {X B C E : Finset D} {κ : Gate D} {a b v : V} {G G₀ G₁ : Finset V}

/-- two different triangles have no common dart -/
theorem Glued.tri_disj (h : S.Glued) (hx : x ∈ S.A) (hy : y ∈ S.A) (hxy : y ∉ S.tri x) :
    Disjoint (S.tri x) (S.tri y) := by
  refine Finset.disjoint_left.2 fun z h1 h2 => hxy ?_
  rw [← h.tri_eq hx h1, h.tri_eq hy h2]
  exact Reg.mem_tri_self

/-- the triangle of a dart outside a set of triangles lies outside this set -/
theorem TSet.tri_disj (h : S.Glued) (hX : S.TSet X) (hz : z ∈ S.A) (hzX : z ∉ X) :
    Disjoint X (S.tri z) := by
  refine Finset.disjoint_left.2 fun w h1 h2 => hzX ?_
  exact hX.tri_sub h1 (h.mem_tri_symm hz h2)

section Alone
variable (H : S.Side d X x y κ) (M : Min r S d k)
include H M

theorem Side.join (hT : Reach r d S T) (hTs : Same X S T) (hU : S.Inside r d X U) :
    ∃ W, Reach r d T W ∧ Same (S.A \ X) T W ∧ Same X U W := by
  obtain ⟨⟨e, u, v, hp⟩, hr, -, -⟩ := hU
  obtain ⟨W, hW, tw, hs, -⟩ := Reach.join M.ok H.ts hT hTs (fun hd => absurd hd H.nd) hp
  refine ⟨W, hW, hs, ⟨tw.same.nx, tw.same.lk, tw.same.org, tw.same.ang, ?_, ?_⟩⟩
  · intro z _
    rw [hW.dm, hT.dm, hr.dm]
  · intro z _
    rw [hW.am, hT.am, hr.am]

/-- **The argument for Lemma 10.2(a).** `G` is a solution for `X`. `E` is a set of triangles
outside `X` without demands, and `X ∪ E` has at most three links to the other triangles; `hval` is
what is
needed for the weight of these other triangles. By `serve`, the triangles of `E` are hit or
supported by every
set that contains `G` and hits the neighbors of `X ∪ E`, except perhaps junctions other than `d`.
All this
together is impossible -/
theorem Side.no_p_core (hU : S.Inside r d X U) (hG : 18 * G.card ≤ (S.res X).val6)
    (hf : ∀ z ∈ X, (U.res X).Fed G z) (tE : S.TSet E) (dE : Disjoint X E)
    (hdm : ∀ z ∈ E, S.dm z = 0) (hex : (S.exits (X ∪ E)).card ≤ 3)
    (hval : 3 * (S.exits (X ∪ E)).card + 6 ≤ E.card + 3 * (S.W ∩ E).card)
    (serve : ∀ (W : Reg D V) (G' : Finset V), Reach r d S W → Same E S W → G ⊆ G' →
      (∀ q ∈ X ∪ E, S.Link q → S.lk q ∉ X ∪ E → ¬ (S.Jn (S.lk q) ∧ d ∉ S.tri (S.lk q)) →
        Same (S.tri (S.lk q)) S W ∧ W.Hit G' (S.lk q)) →
      (∀ z ∈ E, W.Hit G' z ∨ W.Leans G' z) ∧ (d ∈ E → W.Hit G' d)) : False := by
  classical
  have h := M.glued
  have tK : S.TSet (X ∪ E) := H.ts.union tE
  have tB : S.TSet (S.A \ (X ∪ E)) := tK.compl h
  have xK : x ∈ X ∪ E := Finset.mem_union_left _ H.x_mem.1
  have hBA : S.A \ (X ∪ E) ≠ S.A := by
    intro e
    have h1 : x ∈ S.A \ (X ∪ E) := by
      rw [e]
      exact H.ts.1 H.x_mem.1
    exact (Finset.mem_sdiff.1 h1).2 xK
  -- the weight of the other triangles
  have v1 := h.val6_split tK
  have v2 : (S.res (X ∪ E)).val6 = (X ∪ E).card +
      3 * ((S.W ∩ (X ∪ E)).card + (S.exits (X ∪ E)).card) +
      6 * (∑ z ∈ X ∪ E, S.dm z) + 12 * (∑ z ∈ X ∪ E, S.am z) := val6_res tK.1
  have v3 : (S.res X).val6 = X.card + 3 * ((S.W ∩ X).card + (S.exits X).card) +
      6 * (∑ z ∈ X, S.dm z) + 12 * (∑ z ∈ X, S.am z) := val6_res H.ts.1
  have v4 : (S.W ∩ (X ∪ E)).card = (S.W ∩ X).card + (S.W ∩ E).card := by
    rw [Finset.inter_union_distrib_left]
    exact Finset.card_union_of_disjoint
      (dE.mono Finset.inter_subset_right Finset.inter_subset_right)
  have v5 : ∑ z ∈ E, S.am z = 0 := Finset.sum_eq_zero fun z hz => M.no_am z (tE.1 hz)
  rw [v4, Finset.card_union_of_disjoint dE, Finset.sum_union dE, Finset.sum_union dE,
    Finset.sum_eq_zero hdm, v5] at v2
  rw [H.card_exits] at v3
  have v6 := M.val
  have hex' : (S.exits (S.A \ (X ∪ E))).card ≤ 3 := by
    rw [h.exits_compl tK]
    exact hex
  obtain ⟨T, G₂, hT, hTs, hG₂, hfed, hhit, hleaf⟩ :=
    M.solve_rest (j := k - G.card) tB hBA hex' (by omega)
  have hsub : X ∪ E ⊆ S.A \ (S.A \ (X ∪ E)) := by
    rw [Finset.sdiff_sdiff_eq_self tK.1]
  have sK : Same (X ∪ E) S T := hTs.mono hsub
  have sX : Same X S T := sK.mono Finset.subset_union_left
  have hTA := hT.A
  have hTg := (M.reach hT).glued
  have tTX : T.TSet (S.A \ X) := by
    have := (sX.tset H.ts hTA).compl hTg
    rwa [hTA] at this
  have tTB : T.TSet (S.A \ (X ∪ E)) := by
    have := (sK.tset tK hTA).compl hTg
    rwa [hTA] at this
  obtain ⟨W, hW, hWs, hUW⟩ := H.join M hT sX hU
  have hSW := hT.trans hW
  have MW := M.reach hSW
  have hWA := hSW.A
  have hBX : S.A \ (X ∪ E) ⊆ S.A \ X :=
    Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left
  have hEX : E ⊆ S.A \ X := fun z hz =>
    Finset.mem_sdiff.2 ⟨tE.1 hz, fun h1 => Finset.disjoint_left.1 dE h1 hz⟩
  have sE : Same E S W := (sK.mono Finset.subset_union_right).trans (hWs.mono hEX)
  have g1 : G ⊆ G ∪ G₂ := Finset.subset_union_left
  have g2 : G₂ ⊆ G ∪ G₂ := Finset.subset_union_right
  obtain ⟨s1, s2⟩ := serve W (G ∪ G₂) hSW sE g1 (by
    intro q hq hl ho hn
    obtain ⟨p1, p2⟩ := M.hit_out tK hT hleaf hfed hhit hl hq ho hn
    have hqB : S.lk q ∈ S.A \ (X ∪ E) := Finset.mem_sdiff.2 ⟨hl.2.1, ho⟩
    refine ⟨p1.trans (hWs.mono ((tB.tri_sub hqB).trans hBX)), ?_⟩
    exact Hit.mono g2 (hWs.hit tTX (hBX hqB) p2))
  refine M.bad ⟨W, hSW, G ∪ G₂, ?_, ?_, fun z hz => ?_⟩
  · have := Finset.card_union_le G G₂
    omega
  · by_cases hdE : d ∈ E
    · exact s2 hdE
    · have hdB : d ∈ S.A \ (X ∪ E) :=
        Finset.mem_sdiff.2 ⟨M.hd, fun h1 => (Finset.mem_union.1 h1).elim H.nd hdE⟩
      exact Hit.mono g2 (hWs.hit tTX (hBX hdB) (hhit hdB))
  · by_cases hzX : z ∈ X
    · have h2 := Fed.congr hUW hU.ts hzX (hf z hzX)
      have h3 : X ⊆ W.A := by
        rw [hWA]
        exact H.ts.1
      exact Fed.mono g1 (Fed.lift MW.glued h3 hzX h2)
    by_cases hzE : z ∈ E
    · refine ⟨s1 z hzE, fun hl => absurd hl (MW.no_leaf z), fun h1 => ?_, fun h1 => ?_⟩
      · rw [hSW.dm, hdm z hzE] at h1
        exact absurd h1 (Nat.lt_irrefl 0)
      · rw [MW.no_am z hz] at h1
        exact absurd h1 (Nat.lt_irrefl 0)
    · have hzB : z ∈ S.A \ (X ∪ E) :=
        Finset.mem_sdiff.2 ⟨by rw [← hWA]; exact hz, fun h1 => (Finset.mem_union.1 h1).elim hzX hzE⟩
      have h2 := Fed.congr (hWs.mono hBX) tTB hzB (hfed z hzB)
      have h3 : S.A \ (X ∪ E) ⊆ W.A := by
        rw [hWA]
        exact Finset.sdiff_subset
      exact Fed.mono g2 (Fed.lift MW.glued h3 hzB h2)

/-- the triangle behind `x`: it has a wall and two links and no demand, and it has the vertex `p` -/
theorem Side.behind_x_part : S.lk x ∈ S.A ∧ S.Wall (S.pv (S.lk x)) ∧ S.Link (S.lk x) ∧
    S.Link (S.nx (S.lk x)) ∧ (∀ z ∈ S.tri (S.lk x), S.dm z = 0) ∧
    (S.org x ∈ G → S.Hit G (S.lk x)) := by
  have h := M.glued
  have hl := H.x_mem.2.1.symm h
  have hA := hl.1
  have hg := H.gx
  refine ⟨hA, hg.1.1, hl, ?_, fun z hz => ?_, fun hp => ⟨_, Reg.nx_mem_tri, ?_⟩⟩
  · have := hg.2.2
    rwa [h.pv_pv hA] at this
  · refine hg.dm h ?_
    rwa [h.tri_pv hA]
  · have h1 : S.dst (S.lk x) = S.org x := h.dst_lk H.x_mem.2.1
    change S.dst (S.lk x) ∈ G
    rwa [h1]

/-- the triangle behind `y` has the vertex `p` -/
theorem Side.behind_y : S.lk y ∈ S.A ∧ S.Link (S.lk y) ∧ S.org (S.lk y) = S.org x ∧
    (S.org x ∈ G → S.Hit G (S.lk y)) := by
  have h := M.glued
  have hl := H.y_mem.2.1.symm h
  have e1 : S.org (S.lk y) = S.org x := (h.org_lk H.y_mem.2.1).trans H.at_p
  exact ⟨hl.1, hl, e1, fun hp => ⟨_, Reg.mem_tri_self, by rwa [e1]⟩⟩

/-- Lemma 10.2(a) for an M_j -/
theorem Side.no_p_wall (H' : S.Side d X x y .wall) (hU : S.Inside r d X U)
    (hG : 18 * G.card ≤ (S.res X).val6) (hf : ∀ z ∈ X, (U.res X).Fed G z) : S.org x ∉ G := by
  intro hp
  have h := M.glued
  obtain ⟨xA, xw, xl, xl', xd, xh⟩ := H'.behind_x_part (G := G) M
  obtain ⟨yA, yl, yo, yh⟩ := H'.behind_y (G := G) M
  have hgy : S.WT (S.nx (S.lk y)) := H'.gy
  have yw : S.Wall (S.nx (S.lk y)) := hgy.1.1
  have llx : S.lk (S.lk x) = x := h.lk2 _ (H'.ts.1 H'.x_mem.1)
  have lly : S.lk (S.lk y) = y := h.lk2 _ (H'.ts.1 H'.y_mem.1)
  have tx := h.tset_tri xA
  have ty := h.tset_tri yA
  have yd : ∀ z ∈ S.tri (S.lk y), S.dm z = 0 := fun z hz => hgy.dm h (by rwa [h.tri_nx yA])
  have dX : Disjoint X (S.tri (S.lk x) ∪ S.tri (S.lk y)) :=
    Finset.disjoint_union_right.2 ⟨H'.ts.tri_disj h xA H'.x_mem.2.2,
      H'.ts.tri_disj h yA H'.y_mem.2.2⟩
  have hE : S.exits (X ∪ (S.tri (S.lk x) ∪ S.tri (S.lk y))) ⊆
      ({S.nx (S.lk x), S.pv (S.lk y)} : Finset D) := by
    intro q hq
    obtain ⟨q1, q2, q3⟩ := mem_exits.1 hq
    rcases Finset.mem_union.1 q1 with q1 | q1
    · exfalso
      rcases H'.exit_cases q1 q2 fun h1 => q3 (Finset.mem_union_left _ h1) with rfl | rfl
      · exact q3 (Finset.mem_union_right _ (Finset.mem_union_left _ Reg.mem_tri_self))
      · exact q3 (Finset.mem_union_right _ (Finset.mem_union_right _ Reg.mem_tri_self))
    rcases Finset.mem_union.1 q1 with q1 | q1
    · rcases Reg.mem_tri.1 q1 with rfl | rfl | rfl
      · exact absurd (Finset.mem_union_left _ (by rw [llx]; exact H'.x_mem.1)) q3
      · exact Finset.mem_insert_self _ _
      · exact absurd q2 xw.2
    · rcases Reg.mem_tri.1 q1 with rfl | rfl | rfl
      · exact absurd (Finset.mem_union_left _ (by rw [lly]; exact H'.y_mem.1)) q3
      · exact absurd q2 yw.2
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hE2 : (S.exits (X ∪ (S.tri (S.lk x) ∪ S.tri (S.lk y)))).card ≤ 2 :=
    (Finset.card_le_card hE).trans Finset.card_le_two
  refine H'.no_p_core M (E := S.tri (S.lk x) ∪ S.tri (S.lk y)) hU hG hf (tx.union ty) dX
    (fun z hz => (Finset.mem_union.1 hz).elim (xd z) (yd z)) (by omega) ?_ ?_
  · by_cases hxy : S.lk y ∈ S.tri (S.lk x)
    · -- the same triangle lies behind both links, and there are no other triangles
      have e1 : S.tri (S.lk y) = S.tri (S.lk x) := h.tri_eq xA hxy
      have e2 : S.lk y = S.nx (S.lk x) := by
        rcases Reg.mem_tri.1 hxy with e | e | e
        · exact absurd (h.lk_inj (H'.ts.1 H'.y_mem.1) (H'.ts.1 H'.x_mem.1) e).symm H'.ne
        · exact e
        · exact absurd yl (e ▸ xw.2)
      have e3 : S.exits (X ∪ (S.tri (S.lk x) ∪ S.tri (S.lk y))) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun q hq => ?_
        obtain ⟨-, q2, q3⟩ := mem_exits.1 hq
        rcases Finset.mem_insert.1 (hE hq) with rfl | h1
        · rw [← e2, lly] at q3
          exact q3 (Finset.mem_union_left _ H'.y_mem.1)
        · rw [Finset.mem_singleton.1 h1, e2, h.pv_nx xA, llx] at q3
          exact q3 (Finset.mem_union_left _ H'.x_mem.1)
      rw [e3, e1, Finset.union_self, h.tri_card xA, Finset.card_empty]
      have : 1 ≤ (S.W ∩ S.tri (S.lk x)).card :=
        Finset.one_le_card.2 ⟨_, Finset.mem_inter.2 ⟨mem_W.2 xw, Reg.pv_mem_tri⟩⟩
      omega
    · have hd := h.tri_disj xA yA hxy
      rw [Finset.card_union_of_disjoint hd, h.tri_card xA, h.tri_card yA]
      have h2 : ({S.pv (S.lk x), S.nx (S.lk y)} : Finset D) ⊆
          S.W ∩ (S.tri (S.lk x) ∪ S.tri (S.lk y)) := by
        intro q hq
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact Finset.mem_inter.2 ⟨mem_W.2 xw, Finset.mem_union_left _ Reg.pv_mem_tri⟩
        · rw [Finset.mem_singleton.1 hq]
          exact Finset.mem_inter.2 ⟨mem_W.2 yw, Finset.mem_union_right _ Reg.nx_mem_tri⟩
      have h3 := Finset.card_le_card h2
      rw [Finset.card_pair (fun e : S.pv (S.lk x) = S.nx (S.lk y) =>
        Finset.disjoint_left.1 hd Reg.pv_mem_tri (e ▸ Reg.nx_mem_tri))] at h3
      omega
  · intro W G' hSW sE hGG _
    have key : ∀ z ∈ S.tri (S.lk x) ∪ S.tri (S.lk y), W.Hit G' z := by
      intro z hz
      refine Hit.mono hGG (sE.hit (tx.union ty) hz ?_)
      rcases Finset.mem_union.1 hz with h1 | h1
      · exact (xh hp).turn h xA h1
      · exact (yh hp).turn h yA h1
    exact ⟨fun z hz => Or.inl (key z hz), key d⟩

/-- Lemma 10.2(a) for an A -/
theorem Side.no_p_jout (H' : S.Side d X x y (.jout c)) (hU : S.Inside r d X U)
    (hG : 18 * G.card ≤ (S.res X).val6) (hf : ∀ z ∈ X, (U.res X).Fed G z) : S.org x ∉ G := by
  intro hp
  have h := M.glued
  obtain ⟨xA, xw, xl, xl', xd, xh⟩ := H'.behind_x_part (G := G) M
  obtain ⟨yA, yl, yo, yh⟩ := H'.behind_y (G := G) M
  obtain ⟨f, hcX, hy⟩ : S.DFlag d c ∧ c ∉ X ∧ y = S.lk (S.pv (S.nb c)) := H'.gy
  have hb := f.wt.nbA
  have hcA : c ∈ S.A := f.wt.1.1.1
  have hcW : S.Wall c := f.wt.1.1
  have l1 := f.jn _ (Reg.pv_mem_tri (S := S) (x := S.nb c))
  have ely : S.lk y = S.pv (S.nb c) := by rw [hy, h.lk2 _ l1.1]
  have eJ : S.tri (S.lk y) = S.tri (S.nb c) := by rw [ely, h.tri_pv hb]
  have etar : S.target c = S.org x := by
    rw [← yo, ely]
    rfl
  have llx : S.lk (S.lk x) = x := h.lk2 _ (H'.ts.1 H'.x_mem.1)
  have lly : S.lk (S.lk y) = y := h.lk2 _ (H'.ts.1 H'.y_mem.1)
  have lnb : S.lk (S.nb c) = S.pv c := f.wt.lk_nb h
  have tx := h.tset_tri xA
  have ty := h.tset_tri yA
  have tc := h.tset_tri hcA
  have not_t := fun {z : D} (hz : z ∈ S.tri c) => f.wt.target_not M f.jn hz
  -- `lk x` and `lk y` are not sides of `t`
  have n1 : S.nx c ≠ S.lk x := by
    intro e
    refine not_t Reg.pv_mem_tri (show S.org (S.pv c) = _ from ?_)
    rw [etar, ← h.dst_lk H'.x_mem.2.1, ← e]
    rfl
  have n2 : S.nx c ≠ S.lk y := by
    intro e
    exact not_t Reg.nx_mem_tri (by rw [e, etar, yo])
  have c1 : c ∉ S.tri (S.lk x) := by
    intro h1
    rcases Reg.mem_tri.1 h1 with e | e | e
    · exact hcW.2 (e ▸ xl)
    · exact hcW.2 (e ▸ xl')
    · exact n1 (by rw [e, h.nx_pv xA])
  have c2 : c ∉ S.tri (S.lk y) := by
    intro h1
    rw [eJ] at h1
    exact hcW.2 (f.jn c h1)
  have c3 : S.lk y ∉ S.tri (S.lk x) := by
    intro h1
    have h2 : S.pv (S.lk x) ∈ S.tri (S.nb c) := by
      rw [← eJ, h.tri_eq xA h1]
      exact Reg.pv_mem_tri
    exact xw.2 (f.jn _ h2)
  have dxy := h.tri_disj xA yA c3
  have dxc := h.tri_disj xA hcA c1
  have dyc := h.tri_disj yA hcA c2
  have dxyc : Disjoint (S.tri (S.lk x) ∪ S.tri (S.lk y)) (S.tri c) :=
    Finset.disjoint_union_left.2 ⟨dxc, dyc⟩
  set E := (S.tri (S.lk x) ∪ S.tri (S.lk y)) ∪ S.tri c with hEdef
  have xE : S.tri (S.lk x) ⊆ E := Finset.subset_union_left.trans Finset.subset_union_left
  have yE : S.tri (S.lk y) ⊆ E := Finset.subset_union_right.trans Finset.subset_union_left
  have cE : S.tri c ⊆ E := Finset.subset_union_right
  have mE : ∀ z ∈ E, z ∈ S.tri (S.lk x) ∨ z ∈ S.tri (S.lk y) ∨ z ∈ S.tri c := fun z hz =>
    (Finset.mem_union.1 hz).elim (fun h1 => (Finset.mem_union.1 h1).imp id Or.inl)
      fun h1 => Or.inr (Or.inr h1)
  have tE : S.TSet E := (tx.union ty).union tc
  have dX : Disjoint X E :=
    Finset.disjoint_union_right.2 ⟨Finset.disjoint_union_right.2
      ⟨H'.ts.tri_disj h xA H'.x_mem.2.2, H'.ts.tri_disj h yA H'.y_mem.2.2⟩,
      H'.ts.tri_disj h hcA hcX⟩
  have hE : S.exits (X ∪ E) ⊆ ({S.nx (S.lk x), S.nx (S.nb c), S.nx c} : Finset D) := by
    intro q hq
    obtain ⟨q1, q2, q3⟩ := mem_exits.1 hq
    rcases Finset.mem_union.1 q1 with q1 | q1
    · exfalso
      rcases H'.exit_cases q1 q2 fun h1 => q3 (Finset.mem_union_left _ h1) with rfl | rfl
      · exact q3 (Finset.mem_union_right _ (xE Reg.mem_tri_self))
      · exact q3 (Finset.mem_union_right _ (yE Reg.mem_tri_self))
    rcases mE q q1 with q1 | q1 | q1
    · rcases Reg.mem_tri.1 q1 with rfl | rfl | rfl
      · exact absurd (Finset.mem_union_left _ (by rw [llx]; exact H'.x_mem.1)) q3
      · exact Finset.mem_insert_self _ _
      · exact absurd q2 xw.2
    · rw [eJ] at q1
      rcases Reg.mem_tri.1 q1 with rfl | rfl | rfl
      · exact absurd (Finset.mem_union_right _ (cE (by rw [lnb]; exact Reg.pv_mem_tri))) q3
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact absurd (Finset.mem_union_left _ (by rw [← ely, lly]; exact H'.y_mem.1)) q3
    · rcases Reg.mem_tri.1 q1 with rfl | rfl | rfl
      · exact absurd q2 hcW.2
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · refine absurd (Finset.mem_union_right _ (yE ?_)) q3
        rw [eJ]
        exact Reg.mem_tri_self
  have hE3 : (S.exits (X ∪ E)).card ≤ 3 := (Finset.card_le_card hE).trans Finset.card_le_three
  refine H'.no_p_core M (E := E) hU hG hf tE dX ?_ hE3 ?_ ?_
  · intro z hz
    rcases mE z hz with h1 | h1 | h1
    · exact xd z h1
    · rw [eJ] at h1
      by_contra h2
      exact h.dmW z ((h.tset_tri hb).1 h1) (Nat.pos_of_ne_zero h2) (f.jn z h1)
    · exact f.wt.dm h h1
  · rw [hEdef, Finset.card_union_of_disjoint dxyc, Finset.card_union_of_disjoint dxy,
      h.tri_card xA, h.tri_card yA, h.tri_card hcA, ← hEdef]
    have h2 : ({S.pv (S.lk x), c} : Finset D) ⊆ S.W ∩ E := by
      intro q hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact Finset.mem_inter.2 ⟨mem_W.2 xw, xE Reg.pv_mem_tri⟩
      · rw [Finset.mem_singleton.1 hq]
        exact Finset.mem_inter.2 ⟨mem_W.2 hcW, cE Reg.mem_tri_self⟩
    have h3 := Finset.card_le_card h2
    rw [Finset.card_pair (fun e : S.pv (S.lk x) = c => c1 (e ▸ Reg.pv_mem_tri))] at h3
    omega
  · intro W G' hSW sE hGG out
    have key : ∀ z, z ∈ S.tri (S.lk x) ∨ z ∈ S.tri (S.lk y) → W.Hit G' z := by
      intro z hz
      refine Hit.mono hGG (sE.hit tE (hz.elim (fun h1 => xE h1) fun h1 => yE h1) ?_)
      rcases hz with h1 | h1
      · exact (xh hp).turn h xA h1
      · exact (yh hp).turn h yA h1
    have hnl : S.Link (S.nx c) := f.wt.2.1
    have hbJ : S.tri (S.lk (S.pv c)) = S.tri (S.lk y) := eJ.symm
    have t' : Same (S.tri (S.lk (S.nx c))) S W ∧ W.Hit G' (S.lk (S.nx c)) := by
      by_cases hK : S.lk (S.nx c) ∈ X ∪ E
      · rcases Finset.mem_union.1 hK with h1 | h1
        · exfalso
          have h2 : S.lk (S.lk (S.nx c)) = S.nx c := h.lk2 _ hnl.1
          have h3 : S.nx c ∉ X := fun h3 => hcX (by
            have := H'.ts.pv_mem h3
            rwa [h.pv_nx hcA] at this)
          rcases H'.exit_cases h1 (hnl.symm h) (by rw [h2]; exact h3) with e | e
          · exact n1 (by rw [← e, h2])
          · exact n2 (by rw [← e, h2])
        · refine ⟨sE.mono (tE.tri_sub h1), key _ ?_⟩
          rcases mE _ h1 with h2 | h2 | h2
          · exact Or.inl h2
          · exact Or.inr h2
          · obtain ⟨ln, i₀, hP⟩ := M.ok
            exact absurd h2 (hP.lk_not_mem_tri' hcA Reg.nx_mem_tri hnl)
      · exact out _ (Finset.mem_union_right _ (cE Reg.nx_mem_tri)) hnl hK f.free
    have hL : W.Leans G' c := by
      refine M.wt_leans f.wt hSW (sE.mono cE) t'.1 (sE.mono (by rw [hbJ]; exact yE)) f.m1 f.m2
        t'.2 (key _ (Or.inr ?_))
      rw [← hbJ]
      exact Reg.mem_tri_self
    have hWg := (M.reach hSW).glued
    have hcW' : c ∈ W.A := by
      rw [hSW.A]
      exact hcA
    refine ⟨fun z hz => ?_, fun hd => ?_⟩
    · rcases mE z hz with h1 | h1 | h1
      · exact Or.inl (key z (Or.inl h1))
      · exact Or.inl (key z (Or.inr h1))
      · refine Or.inr (hL.turn hWg hcW' ?_)
        rwa [(sE.mono cE).tri tc.2 Reg.mem_tri_self]
    · rcases mE d hd with h1 | h1 | h1
      · exact key d (Or.inl h1)
      · exact key d (Or.inr h1)
      · exact absurd h1 f.nd

/-- **Lemma 10.2(a)**: no solution for `X` with at most `m` vertices contains `p`. Here `18 m`
is `val6` of `X` -/
theorem Side.no_p (hj : κ.jins = 0) (hU : S.Inside r d X U)
    (hG : 18 * G.card ≤ (S.res X).val6) (hf : ∀ z ∈ X, (U.res X).Fed G z) : S.org x ∉ G := by
  cases κ with
  | wall => exact H.no_p_wall M H hU hG hf
  | jout c => exact H.no_p_jout M H hU hG hf
  | jin c => simp at hj

variable (hj : κ.jins = 0) (hi : S.Inn X (S.org x))
include hj hi

/-- a solution for `X` with an additional demand on the side `q` of `X` at one of the two links,
and with the
triangle of `e` as the root: it has at most `m` vertices, contains an end of `q`, and hits the
triangle of
`e`. The flips do not change the triangles of `q` and `e` -/
theorem Side.with_aux (hq : q ∈ S.exits X) (he : e ∈ X) : ∃ U G, S.Inside r d X U ∧
    Same (S.tri q ∪ S.tri e) S U ∧ 18 * G.card ≤ (S.res X).val6 ∧
    (∀ z ∈ X, (U.res X).Fed G z) ∧ (S.org q ∈ G ∨ S.dst q ∈ G) ∧ U.Hit G e := by
  have hv := H.vi hi
  rw [hj] at hv
  obtain ⟨m, hm⟩ : ∃ m, (S.res X).val6 = 18 * m := ⟨(S.res X).val6 / 18, by omega⟩
  obtain ⟨q1, -, q3⟩ := mem_exits.1 hq
  have hs : ∑ p ∈ X, wishAt q 1 p = 1 := wishAt_sum q1
  have hnl : ¬ (S.res X).Link q := fun hl => q3 hl.2.1
  obtain ⟨U, G, h1, h2, hP, h4, h5, h6, h7, h8, h9, -⟩ :=
    M.solve_part (e := e) (u₁ := wishAt q 1) (v₁ := fun _ => 0) (j := m) H.ts (H.connX M)
      (H.ne_A M) (fun p _ h => by rw [wishAt_eq h]; exact hnl)
      (fun _ _ h => absurd h (Nat.lt_irrefl 0)) he (fun h => absurd h H.nd)
      (by rw [hs, hm]; simp)
  refine ⟨U, G, ⟨⟨_, _, _, h2⟩, h1, h4, h5⟩, ?_, by omega, h7, ?_, h8⟩
  · refine Same.union ?_ ?_
    · refine Same.of_part h1 (h2.frozen hP (y := q) q1 (Or.inr (Or.inl ?_))).1
      refine ⟨q, Reg.mem_tri_self, ?_⟩
      change 0 < S.dm q + wishAt q 1 q
      rw [wishAt_self]
      omega
    · exact Same.of_part h1 (h2.frozen hP (y := e) he (Or.inl Reg.mem_tri_self)).1
  · exact h9 q q1 (by rw [wishAt_self]; omega)

/-- **Lemma 10.2(b)**: there is a solution with at most `m` vertices that contains `x'` and
hits `E_y`, and the flips for it do not change `E_x` and `E_y` -/
theorem Side.with_x : ∃ U G, S.Inside r d X U ∧ Same (S.tri x ∪ S.tri y) S U ∧
    18 * G.card ≤ (S.res X).val6 ∧ (∀ z ∈ X, (U.res X).Fed G z) ∧ S.dst x ∈ G ∧ U.Hit G y := by
  obtain ⟨U, G, h1, h2, h3, h4, h5, h6⟩ := H.with_aux M hj hi (q := x) (e := y)
    (by rw [H.ex]; exact Finset.mem_insert_self _ _) H.y_mem.1
  exact ⟨U, G, h1, h2, h3, h4, h5.resolve_left (H.no_p M hj h1 h3 h4), h6⟩

/-- **Lemma 10.2(b)**: the same with a solution that contains `y'` and hits `E_x` -/
theorem Side.with_y : ∃ U G, S.Inside r d X U ∧ Same (S.tri x ∪ S.tri y) S U ∧
    18 * G.card ≤ (S.res X).val6 ∧ (∀ z ∈ X, (U.res X).Fed G z) ∧ S.org y ∈ G ∧ U.Hit G x := by
  obtain ⟨U, G, h1, h2, h3, h4, h5, h6⟩ := H.with_aux M hj hi (q := y) (e := x)
    (by rw [H.ex]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) H.x_mem.1
  rw [H.at_p] at h5
  rw [Finset.union_comm] at h2
  exact ⟨U, G, h1, h2, h3, h4, h5.resolve_right (H.no_p M hj h1 h3 h4), h6⟩

end Alone

end Reg
end VertexGuards
