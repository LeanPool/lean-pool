/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.SideLobe

/-! # The set `Z` of a reflex pair is a fragment

Corollary 5.7 for `Z`: the component of the triangle behind `p z`, together with `J` and
`t`. Its link `p a` starts at `p`, so in the form of `Side` it is a fragment of the mirror image
(`Side.of_flag_in`). -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {S T : Reg D V} {r : Rule V} {d c : D} {k : ℕ} {x y q : D}
  {z u : V} {m : ℕ} {ρ : ℕ → D} {I : Finset ℕ} {t K X : Finset D} {i j l : ℕ} {G : Finset V}

/-! ## The mirror image of some words -/

theorem mir_post : S.mir.Post c ↔ S.Post c := Iff.rfl

theorem mir_wt (h : S.Glued) (hc : c ∈ S.A) : S.mir.WT c ↔ S.WT c := by
  unfold WT
  rw [mir_nx h hc, mir_pv h hc, mir_post, mir_link, mir_link]
  exact and_congr_right fun _ => and_comm

theorem mir_inn (h : S.Glued) (hX : S.TSet X) : S.mir.Inn X u ↔ S.Inn X u := by
  unfold Inn
  refine forall₂_congr fun q hq => ?_
  rw [mir_wall, mir_org h (hX.1 hq), mir_dst h (hX.1 hq)]
  exact imp_congr_right fun _ => and_comm

theorem val6_mir_res (h : S.Glued) (hX : S.TSet X) : (S.mir.res X).val6 = (S.res X).val6 :=
  val6_mir (h.res hX)

/-! ## `J` and `t` -/

/-- a junction alone has weight 3, and it has three links to the rest -/
theorem Min.jn_val (M : Min r S d k) (hx : x ∈ S.A) (hj : S.Jn x) :
    (S.res (S.tri x)).val6 = 12 ∧ S.exits (S.tri x) = S.tri x := by
  have h := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  have tJ := h.tset_tri hx
  have c1 := val6_res tJ.1
  have c2 : S.W ∩ S.tri x = ∅ := by
    ext y
    rw [mem_inter, Reg.mem_W]
    exact ⟨fun h1 => (h1.1.2 (hj y h1.2)).elim, fun h1 => (notMem_empty y h1).elim⟩
  have c3 : S.exits (S.tri x) = S.tri x := by
    ext y
    rw [Reg.mem_exits]
    exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, hj y h1, hP.lk_not_mem_tri' hx h1 (hj y h1)⟩⟩
  have c4 : ∑ y ∈ S.tri x, S.dm y = 0 := sum_eq_zero fun y hy => by
    by_contra h1
    exact h.dmW y (tJ.1 hy) (Nat.pos_of_ne_zero h1) (hj y hy)
  have c5 : ∑ y ∈ S.tri x, S.am y = 0 := sum_eq_zero fun y hy => M.no_am y (tJ.1 hy)
  refine ⟨?_, c3⟩
  rw [c1, c2, c3, c4, c5, h.tri_card hx, card_empty]

theorem DFlag.t_not_J (M : Min r S d k) (f : S.DFlag d c) (hx : x ∈ S.tri c) :
    x ∉ S.tri (S.nb c) := fun h1 => by
  have h := M.glued
  have e : S.tri c = S.tri (S.nb c) :=
    (h.tri_eq f.wt.1.1.1 hx).symm.trans (h.tri_eq (f.wt.nbA) h1)
  exact f.wt.1.1.2 (f.jn c (e ▸ Reg.mem_tri_self))

/-- `t'` is neither `J` nor `t` -/
theorem DFlag.far_not (M : Min r S d k) (f : S.DFlag d c) :
    S.lk (S.nx c) ∉ S.tri (S.nb c) ∪ S.tri c := by
  have h := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  rw [mem_union, not_or]
  refine ⟨fun h1 => f.free ?_, hP.lk_not_mem_tri' f.wt.1.1.1 Reg.nx_mem_tri f.wt.2.1⟩
  have e := h.tri_eq (f.wt.nbA) h1
  unfold Jn
  rw [e]
  exact ⟨f.jn, f.nj⟩

theorem DFlag.val_two (M : Min r S d k) (f : S.DFlag d c) :
    (S.res (S.tri (S.nb c) ∪ S.tri c)).val6 = 18 := by
  have h := M.glued
  have hbA := f.wt.nbA
  have hcA := f.wt.1.1.1
  have tJ := h.tset_tri hbA
  have tc := h.tset_tri hcA
  have a1 := (h.res (tJ.union tc)).val6_split (tc.res subset_union_right)
  have a2 : (S.tri (S.nb c) ∪ S.tri c) \ S.tri c = S.tri (S.nb c) := by
    ext x
    rw [mem_sdiff, mem_union]
    exact ⟨fun h1 => h1.1.resolve_right h1.2, fun h1 => ⟨Or.inl h1, fun h2 => f.t_not_J M h2 h1⟩⟩
  obtain ⟨b1, b2⟩ := M.wt_val f.wt
  have a3 : (S.res (S.tri (S.nb c) ∪ S.tri c)).exits (S.tri c) = {S.pv c} := by
    rw [exits_res (tJ.union tc).1 subset_union_right, b2]
    ext x
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨e | e, h2⟩
      · exact (f.far_not M (e ▸ h2)).elim
      · exact e
    · rintro rfl
      exact ⟨Or.inr rfl, mem_union_left _ Reg.mem_tri_self⟩
  change (S.res (S.tri c)).val6 + (S.res ((S.tri (S.nb c) ∪ S.tri c) \ S.tri c)).val6 = _ at a1
  rw [a2, a3, (M.jn_val hbA f.jn).1, b1, card_singleton] at a1
  omega

/-! ## The set `Z` -/

section flag
variable (M : Min r S d k) (f : S.DFlag d c) (R : S.Row (S.target c) m ρ) (hj : j < m)
  (hjJ : ρ j = S.pv (S.nb c))
include M f R hj hjJ

theorem DFlag.lk_pz : S.lk (S.nx (S.nb c)) = ρ (j + 1) := by
  have hnj := (f.windows M R hj hjJ).nb j (mem_insert_self _ _)
  rw [← f.pv_place M hjJ, (R.run M).lk_pv hnj.2.1]

theorem DFlag.lk_pa : S.lk (S.pv (S.nb c)) = S.pv (ρ (j - 1)) := by
  have hnj := (f.windows M R hj hjJ).nb j (mem_insert_self _ _)
  rw [← hjJ]
  have := (R.run M).lk_succ M.glued (show j - 1 + 1 < m by omega)
  rwa [show j - 1 + 1 = j by omega] at this

/-- Proposition 5.6(c), first part: the triangle behind `p a` does not lie in the
component of the triangle behind `p z`. -/
theorem DFlag.pa_out (hn : Nxt (insert j (S.pst m ρ)) j l) (hl : l ≠ j) :
    S.pv (ρ (j - 1)) ∉ S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) (ρ (j + 1)) := by
  have C := f.cut M R hj hjJ
  have W := f.windows M R hj hjJ
  have hjI : j ∈ insert j (S.pst m ρ) := mem_insert_self _ _
  have hnj := W.nb j hjI
  intro h1
  obtain ⟨i, hi⟩ := exists_prv hjI
  have h2 : S.pv (ρ (j - 1)) ∈ S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) (ρ (i + 1)) := by
    rw [W.same i j hi]
    exact (C.tset_lobe M).pv_mem (Reg.Cut.lobe_self (C.rho_wind M (by omega) hnj.2.2.2))
  obtain rfl := W.eq_of_mem M C hi.1 hjI h2 h1
  exact hl (hn.unique hi)

omit R hj in
theorem DFlag.J_out (hx : x ∈ S.tri (S.nb c)) :
    x ∉ S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) y :=
  Windows.post_not (mem_insert_self _ _)
    (by rwa [f.tri_place M hjJ])

omit M f R hj hjJ in
theorem lobe_t (hx : x ∈ t) : x ∉ S.lobe ρ I t y := fun h1 =>
  (Reg.mem_wind.1 (Reg.Cut.lobe_sub h1)).2.2 hx

/-- `Z`, the union of this component with `J` and `t`, consists of whole triangles -/
theorem DFlag.zplus_tset : S.TSet (S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) (ρ (j + 1)) ∪
    (S.tri (S.nb c) ∪ S.tri c)) := by
  have h := M.glued
  exact ((f.cut M R hj hjJ).tset_lobe M).union
    ((h.tset_tri (f.wt.nbA)).union (h.tset_tri f.wt.1.1.1))

theorem DFlag.zplus_exits (hn : Nxt (insert j (S.pst m ρ)) j l) (hl : l ≠ j) :
    S.exits (S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) (ρ (j + 1)) ∪
      (S.tri (S.nb c) ∪ S.tri c)) = {S.pv (ρ (l - 1)), S.pv (S.nb c)} := by
  have h := M.glued
  have C := f.cut M R hj hjJ
  have W := f.windows M R hj hjJ
  have hjI : j ∈ insert j (S.pst m ρ) := mem_insert_self _ _
  have hnj := W.nb j hjI
  have hnl := W.nb l hn.2.1
  have hlm := C.sub l hn.2.1
  have hbA := f.wt.nbA
  have g := W.gates M C hn
  have s1 : S.lk (S.pv (ρ (l - 1))) = ρ l := by
    rw [(R.run M).lk_pv (by omega), show l - 1 + 1 = l by omega]
  have s2 := f.lk_pa M R hj hjJ
  have s3 := f.lk_pz M R hj hjJ
  -- the triangles of the places `l` and `j - 1` lie outside
  have key : ∀ i < m, i ≠ j → ∀ x ∈ S.tri (ρ i), x ∉ S.tri (S.nb c) ∪ S.tri c := by
    intro i hi hij x hx h1
    rcases mem_union.1 h1 with h1 | h1
    · rw [← f.tri_place M hjJ] at h1
      exact hij ((R.run M).uniq h hi hj hx h1)
    · exact C.dis _ h1 (Reg.mem_band.2 ⟨i, hi, hx⟩)
  have o1 := key l hlm hl (ρ l) Reg.mem_tri_self
  have o2 := key (j - 1) (by omega) (by omega) (S.pv (ρ (j - 1))) Reg.pv_mem_tri
  ext x
  rw [mem_insert, mem_singleton, Reg.mem_exits]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [mem_union, mem_union, not_or, not_or] at h3
    rcases mem_union.1 h1 with h1 | h1
    · rcases W.ex j l hn x (Reg.mem_exits.2 ⟨h1, h2, h3.1⟩) with h4 | h4 | h4
      · exact (h3.2.2 h4).elim
      · refine (h3.2.1 ?_).elim
        rw [h4, ← s3, h.lk2 _ (h.nxA _ hbA)]
        exact Reg.nx_mem_tri
      · exact Or.inl h4
    · rcases mem_union.1 h1 with h1 | h1
      · rcases Reg.mem_tri.1 h1 with e | e | e
        · refine (h3.2.2 ?_).elim
          rw [e, f.wt.lk_nb h]
          exact Reg.pv_mem_tri
        · refine (h3.1 ?_).elim
          rw [e, s3]
          exact Reg.Cut.lobe_self (C.rho_wind M hnj.2.1 hnj.2.2.1)
        · exact Or.inr e
      · rcases Reg.mem_tri.1 h1 with e | e | e
        · exact (f.wt.1.1.2 (e ▸ h2)).elim
        · exact (h3.1 (e ▸ f.far M R hj hjJ)).elim
        · refine (h3.2.1 ?_).elim
          rw [e]
          exact Reg.mem_tri_self
  · rintro (e | e)
    · rw [e]
      refine ⟨mem_union_left _ (Reg.mem_exits.1 g.2.1).1, (Reg.mem_exits.1 g.2.1).2.1, ?_⟩
      rw [s1, mem_union, not_or]
      exact ⟨Windows.post_not hn.2.1 Reg.mem_tri_self, o1⟩
    · rw [e]
      refine ⟨mem_union_right _ (mem_union_left _ Reg.pv_mem_tri), f.jn _ Reg.pv_mem_tri, ?_⟩
      rw [s2, mem_union, not_or]
      exact ⟨f.pa_out M R hj hjJ hn hl, o2⟩

/-- the two links between the component and the triangles `J` and `t` inside `Z`: `p z` and `z b` -/
theorem DFlag.zplus_inner (hn : Nxt (insert j (S.pst m ρ)) j l) (hl : l ≠ j) :
    (S.res (S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) (ρ (j + 1)) ∪
      (S.tri (S.nb c) ∪ S.tri c))).exits
        (S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) (ρ (j + 1))) =
      {ρ (j + 1), S.lk (S.nx c)} := by
  have h := M.glued
  have W := f.windows M R hj hjJ
  have C := f.cut M R hj hjJ
  have hnj := W.nb j (mem_insert_self _ _)
  have hbA := f.wt.nbA
  have s2 := f.lk_pa M R hj hjJ
  have s3 := f.lk_pz M R hj hjJ
  have l1 : S.Link (S.nx (S.nb c)) := f.jn _ Reg.nx_mem_tri
  rw [exits_res (f.zplus_tset M R hj hjJ).1 subset_union_left]
  ext x
  rw [mem_filter, mem_insert, mem_singleton, Reg.mem_exits]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    rcases mem_union.1 ((mem_union.1 h4).resolve_left h3) with h5 | h5
    · refine Or.inl ?_
      have hb := h.lk2 _ h2.1
      rcases Reg.mem_tri.1 h5 with e | e | e
      · have h6 : x = S.pv c := by rw [← hb, e, f.wt.lk_nb h]
        exact (lobe_t (h6 ▸ Reg.pv_mem_tri) h1).elim
      · rw [← hb, e, s3]
      · refine (f.pa_out M R hj hjJ hn hl ?_).elim
        rw [← s2, ← e, hb]
        exact h1
    · exact Or.inr (f.into M R hj hjJ h1 h2 h5)
  · rintro (e | e)
    · rw [e]
      have h5 : S.lk (ρ (j + 1)) = S.nx (S.nb c) := by rw [← s3, h.lk2 _ l1.1]
      refine ⟨⟨Reg.Cut.lobe_self (C.rho_wind M hnj.2.1 hnj.2.2.1),
        (R.run M).link_succ h hnj.2.1, ?_⟩, ?_⟩
      · rw [h5]
        exact f.J_out M hjJ Reg.nx_mem_tri
      · rw [h5]
        exact mem_union_right _ (mem_union_left _ Reg.nx_mem_tri)
    · rw [e]
      refine ⟨⟨f.far M R hj hjJ, f.wt.2.1.symm h, ?_⟩, ?_⟩
      · rw [h.lk2 _ f.wt.2.1.1]
        exact lobe_t Reg.nx_mem_tri
      · rw [h.lk2 _ f.wt.2.1.1]
        exact mem_union_right _ (mem_union_right _ Reg.nx_mem_tri)

/-- the weight of `Z` is that of the component plus 1 -/
theorem DFlag.zplus_val (hn : Nxt (insert j (S.pst m ρ)) j l) (hl : l ≠ j) :
    (S.res (S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) (ρ (j + 1)) ∪
      (S.tri (S.nb c) ∪ S.tri c))).val6 =
      (S.res (S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) (ρ (j + 1)))).val6 + 6 := by
  have h := M.glued
  have C := f.cut M R hj hjJ
  have d1 := (h.res (f.zplus_tset M R hj hjJ)).val6_split
    ((C.tset_lobe M (x := ρ (j + 1))).res subset_union_left)
  rw [f.zplus_inner M R hj hjJ hn hl] at d1
  have d2 : (S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) (ρ (j + 1)) ∪
      (S.tri (S.nb c) ∪ S.tri c)) \ S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) (ρ (j + 1)) =
      S.tri (S.nb c) ∪ S.tri c := by
    ext x
    rw [mem_sdiff, mem_union]
    refine ⟨fun h1 => h1.1.resolve_left h1.2, fun h1 => ⟨Or.inr h1, ?_⟩⟩
    rcases mem_union.1 h1 with h1 | h1
    · exact f.J_out M hjJ h1
    · exact lobe_t h1
  have d3 : ρ (j + 1) ≠ S.lk (S.nx c) := fun e => by
    have h1 := (Reg.mem_rest.1 (f.out_rest M R hj hjJ)).2.1
    exact h1 (e ▸ Reg.mem_band.2 ⟨j + 1, ((f.windows M R hj hjJ).nb j
      (mem_insert_self _ _)).2.1, Reg.mem_tri_self⟩)
  rw [card_pair d3] at d1
  change (S.res (S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) (ρ (j + 1)))).val6 +
    (S.res ((S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) (ρ (j + 1)) ∪
      (S.tri (S.nb c) ∪ S.tri c)) \ S.lobe ρ (insert j (S.pst m ρ)) (S.tri c)
        (ρ (j + 1)))).val6 = _ at d1
  rw [d2, f.val_two M] at d1
  omega

/-- **The set `Z` of a reflex pair is a fragment**, of the mirror image, if it does not contain the
root. -/
theorem Side.of_flag_in (hn : Nxt (insert j (S.pst m ρ)) j l) (hl : l ≠ j)
    (hd : d ∉ S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) (ρ (j + 1))) :
    S.mir.Side d (S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) (ρ (j + 1)) ∪
      (S.tri (S.nb c) ∪ S.tri c)) (S.pv (ρ (l - 1))) (S.pv (S.nb c)) (.jin c) := by
  have h := M.glued
  have C := f.cut M R hj hjJ
  have W := f.windows M R hj hjJ
  have hjI : j ∈ insert j (S.pst m ρ) := mem_insert_self _ _
  have hlp : l ∈ S.pst m ρ := (mem_insert.1 hn.2.1).resolve_left hl
  have hlm := C.sub l hn.2.1
  have hbA := f.wt.nbA
  have hcA := f.wt.1.1.1
  have hK := f.zplus_tset M R hj hjJ
  have x1 : S.pv (ρ (l - 1)) ∈ S.A := h.pvA (R.memA (by omega))
  have x2 : S.mir.org (S.pv (ρ (l - 1))) = S.target c := by
    rw [mir_org h x1, Windows.dst_last M C hn.2.1]
  have tJ := h.tset_tri hbA
  have x3 := W.gate_last M C hlp hn.2.1
  have x4 : S.lk (S.pv (ρ (l - 1))) ∈ S.A := by
    rw [(R.run M).lk_pv (by have := (W.nb l hn.2.1).1; omega)]
    exact R.memA (by have := (W.nb l hn.2.1).1; omega)
  -- walls at `p`
  have inn : S.Inn (S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) (ρ (j + 1)) ∪
      (S.tri (S.nb c) ∪ S.tri c)) (S.target c) ↔ j < l := by
    rw [← W.inn_iff M C hn]
    refine ⟨fun h1 q hq => h1 q (mem_union_left _ hq), fun h1 q hq hw => ?_⟩
    rcases mem_union.1 hq with hq | hq
    · exact h1 q hq hw
    · rcases mem_union.1 hq with hq | hq
      · exact (hw.2 (f.jn q hq)).elim
      · exact ⟨f.wt.target_not M f.jn hq,
          f.wt.target_not M f.jn ((h.tset_tri hcA).2 q hq)⟩
  refine ⟨(mir_tset h).2 hK, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [mem_union, mem_union, not_or, not_or]
    exact ⟨hd, f.nj, f.nd⟩
  · rw [mir_exits, f.zplus_exits M R hj hjJ hn hl]
  · intro e
    exact f.J_out M hjJ (y := ρ (j + 1)) (Reg.pv_mem_tri (S := S) (x := S.nb c))
      (e ▸ (Reg.mem_exits.1 (W.gates M C hn).2.1).1)
  · rw [x2, mir_dst h (h.pvA hbA)]
    rfl
  · intro q hq hp
    have hqA := hK.1 hq
    rw [x2, mir_org_pv h hqA]
    rcases mem_union.1 hq with hq | hq
    · exact Windows.quiet M C (subset_insert _ _) hq hp
    · rcases mem_union.1 hq with hq | hq
      · exact (hp.1.2 (f.jn q hq)).elim
      · exact f.wt.target_not M f.jn ((h.tset_tri hcA).pv_mem hq)
  · rw [mir_lk, mir_pv h x4]
    exact (mir_wt h x3.1.1.1).2 x3
  · rw [mir_mir]
    exact f
  · exact mem_union_right _ (mem_union_right _ Reg.mem_tri_self)
  · rw [mir_lk, mir_nx h hcA]
    exact (mir_nx h hbA).symm
  · intro h1
    rw [x2, mir_inn h hK, inn] at h1
    rw [val6_mir_res h hK, f.zplus_val M R hj hjJ hn hl]
    have := W.inner M C M.no_am hn h1
    simp only [Gate.jins_jin]
    omega
  · intro h1
    rw [x2, mir_inn h hK, inn] at h1
    rw [val6_mir_res h hK, f.zplus_val M R hj hjJ hn hl]
    have := W.outer M C M.no_am hn (by omega)
    simp only [Gate.jins_jin]
    omega

end flag
end Reg
end VertexGuards
