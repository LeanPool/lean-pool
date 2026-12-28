/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.NetDefs

/-! # Charges: the mirror image, and the counted pairs

In the mirror image the two ends of a side change places. So the two parts of `U`, of `Db`, and of
`DD` change
places, and the number of copies, `E`, `phi`, `lam`, and all charges are the same. This is needed
because
`FFlag` and `DFlag` only describe the critical pairs with `J` behind the side `pv c`; the others
are pairs of
the mirror image.

`Min.phi_eq` and `Min.DD_eq` are Lemma 7.3: φ(X) is the number of flippable pairs in `X`, and
r(X) is the number of counted reflex pairs in `X`, if the root `d` is not in `X`. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d c s s' x y : D} {k : ℕ}
  {X : Finset D} {p v w : V} {j : ℕ} {A B : Finset V}

/-! ## 1. The charges in the mirror image -/

/-- a link is reflex at the start of `y` exactly if in the mirror image it is reflex at the start
of `lk y`,
which is the same vertex -/
theorem mir_mk_lk' (h : S.Glued) (hy : y ∈ S.A) (hl : S.lk y ∈ S.A) :
    S.mir.Mk (S.lk y) ↔ S.Mk y := by
  have k1 : S.mir.Mk (S.lk y) ↔ S.Mk (S.lk (S.lk y)) := mir_mk h hl
  rw [h.lk2 y hy] at k1
  exact k1

theorem mir_U (h : S.Glued) (hX : S.TSet X) (v : V) : S.mir.U X v = S.U X v := by
  classical
  unfold U
  refine congrArg Finset.card (Finset.filter_congr fun y hy => ?_)
  have hyA : y ∈ S.A := hX.1 hy
  have e1 : S.mir.HasWT y ↔ S.HasWT y := mir_hasWT h hyA
  have e2 : S.mir.org y = S.dst y := mir_org h hyA
  have e3 : S.mir.dst y = S.org y := mir_dst h hyA
  have e4 : S.mir.Mk y ↔ S.Mk (S.lk y) := mir_mk h hyA
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h2' : S.lk y ∈ X := h2
    have e5 : S.mir.Mk (S.lk y) ↔ S.Mk y := mir_mk_lk' h hyA (hX.1 h2')
    refine ⟨e1.1 h1, h2', ?_⟩
    rcases h3 with ⟨m, e⟩ | ⟨m, e⟩
    · exact Or.inr ⟨e4.1 m, e2.symm.trans e⟩
    · exact Or.inl ⟨e5.1 m, e3.symm.trans e⟩
  · rintro ⟨h1, h2, h3⟩
    have e5 : S.mir.Mk (S.lk y) ↔ S.Mk y := mir_mk_lk' h hyA (hX.1 h2)
    refine ⟨e1.2 h1, h2, ?_⟩
    rcases h3 with ⟨m, e⟩ | ⟨m, e⟩
    · exact Or.inr ⟨e5.2 m, e3.trans e⟩
    · exact Or.inl ⟨e4.2 m, e2.trans e⟩

theorem mir_E (h : S.Glued) (hX : S.TSet X) (v : V) : S.mir.E X v = S.E X v := by
  classical
  unfold E
  refine congrArg Finset.card (Finset.filter_congr fun q hq => ?_)
  have hqA : q ∈ S.A := hX.1 hq
  have e2 : S.mir.org q = S.dst q := mir_org h hqA
  have e3 : S.mir.dst q = S.org q := mir_dst h hqA
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2.elim (fun e => Or.inr (e2.symm.trans e)) fun e => Or.inl (e3.symm.trans e)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2.elim (fun e => Or.inr (e3.trans e)) fun e => Or.inl (e2.trans e)⟩

theorem mir_dou (h : S.Glued) (hX : S.TSet X) (hc : c ∈ X) : S.mir.Dou X c ↔ S.Dou X c := by
  have hcA : c ∈ S.A := hX.1 hc
  have e1 : S.mir.WT c ↔ S.WT c := mir_wt h hcA
  have e2 : S.mir.pv c = S.nx c := mir_pv h hcA
  have e3 : S.mir.ob c = S.nb c := mir_ob h hcA
  have e4 : S.mir.nb c = S.ob c := mir_nb h hcA
  have e5 : S.mir.Mk (S.nx c) ↔ S.Mk (S.ob c) := mir_mk h (h.nxA c hcA)
  unfold Dou
  rw [e2, e3, e4, e5]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have w : S.WT c := e1.1 h1
    exact ⟨w, (mir_mk_lk h w.2.2).1 h3, h2, h5, h4⟩
  · rintro ⟨w, h2, h3, h4, h5⟩
    exact ⟨e1.2 w, h3, (mir_mk_lk h w.2.2).2 h2, h5, h4⟩

theorem mir_Db (h : S.Glued) (hX : S.TSet X) (v : V) : S.mir.Db X v = S.Db X v := by
  classical
  unfold Db
  have key : ∀ a b a' b' : ℕ, a = b' → b = a' → a + b = a' + b' := by
    intro a b a' b' h1 h2
    omega
  refine key _ _ _ _ (congrArg Finset.card (Finset.filter_congr fun c hc => ?_))
    (congrArg Finset.card (Finset.filter_congr fun c hc => ?_))
  · have hcA : c ∈ S.A := hX.1 hc
    rw [mir_dou h hX hc, mir_apex h hcA, mir_nb h hcA]
    refine and_congr_right fun k => and_congr_right fun _ => ?_
    exact mir_hasWT h (hX.1 k.2.2.2.2)
  · have hcA : c ∈ S.A := hX.1 hc
    rw [mir_dou h hX hc, mir_apex h hcA, mir_ob h hcA]
    refine and_congr_right fun k => and_congr_right fun _ => ?_
    exact mir_hasWT h (hX.1 k.2.2.2.1)

theorem mir_net (h : S.Glued) (hX : S.TSet X) (v : V) : S.mir.net X v = S.net X v := by
  have e1 : (S.mir.res X).cop v = (S.res X).cop v := mir_cop (S := S.res X) (h.res hX) v
  unfold net
  rw [e1, mir_U h hX v, mir_E h hX v, mir_Db h hX v]

theorem mir_phi (h : S.Glued) (hX : S.TSet X) : S.mir.phi X = S.phi X := by
  classical
  unfold phi
  refine congrArg Finset.card (Finset.filter_congr fun y hy => ?_)
  have hyA : y ∈ S.A := hX.1 hy
  have e1 : S.mir.HasWT y ↔ S.HasWT y := mir_hasWT h hyA
  have e2 : S.mir.Flp y ↔ S.Flp y := mir_flp h hyA
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨e1.1 h1, h2, e2.1 h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨e1.2 h1, h2, e2.2 h3⟩

theorem mir_lam (h : S.Glued) (hX : S.TSet X) : S.mir.lam X = S.lam X := by
  classical
  unfold lam
  refine congrArg Finset.card (Finset.filter_congr fun y hy => ?_)
  have hyA : y ∈ S.A := hX.1 hy
  have e1 : S.mir.HasWT y ↔ S.HasWT y := mir_hasWT h hyA
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨e1.1 h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨e1.2 h1, h2, h3⟩

theorem mir_DD (h : S.Glued) (hX : S.TSet X) : S.mir.DD X = S.DD X := by
  classical
  unfold DD
  have key : ∀ a b a' b' : ℕ, a = b' → b = a' → a + b = a' + b' := by
    intro a b a' b' h1 h2
    omega
  refine key _ _ _ _ (congrArg Finset.card (Finset.filter_congr fun c hc => ?_))
    (congrArg Finset.card (Finset.filter_congr fun c hc => ?_))
  · have hcA : c ∈ S.A := hX.1 hc
    rw [mir_dou h hX hc, mir_nb h hcA]
    refine and_congr_right fun k => ?_
    exact mir_hasWT h (hX.1 k.2.2.2.2)
  · have hcA : c ∈ S.A := hX.1 hc
    rw [mir_dou h hX hc, mir_ob h hcA]
    refine and_congr_right fun k => ?_
    exact mir_hasWT h (hX.1 k.2.2.2.1)

/-- one direction of `mir_pay` -/
theorem pay_of_mir (M : Min r S d k) (hX : S.TSet X) (H : S.mir.Pay X v A) : S.Pay X v A := by
  have h := M.glued
  have h1 : A ⊆ S.nms X := by
    have k1 : A ⊆ S.mir.nms X := H.sub
    rw [mir_nms h hX] at k1
    exact k1
  have h2 : 2 ≤ ∑ u ∈ A, S.net X u := by
    have k1 : 2 ≤ ∑ u ∈ A, S.mir.net X u := H.two
    have k2 : ∑ u ∈ A, S.mir.net X u = ∑ u ∈ A, S.net X u :=
      Finset.sum_congr rfl fun u _ => mir_net h hX u
    rw [k2] at k1
    exact k1
  refine ⟨h1, H.mem, h2, ?_⟩
  rcases H.who with ⟨a1, a2⟩ | ⟨q, hq, a1, a2, a3⟩ | ⟨q, hq, a1, a2, a3⟩
  · refine Or.inl ⟨a1, fun q hq hw => ?_⟩
    have hqA : q ∈ S.A := hX.1 hq
    obtain ⟨b1, b2⟩ := a2 q hq hw
    rw [mir_org h hqA] at b1
    rw [mir_dst h hqA] at b2
    exact ⟨b2, b1⟩
  · have hqA : q ∈ S.A := hX.1 hq
    have e2 : S.mir.org q = S.dst q := mir_org h hqA
    have e3 : S.mir.dst q = S.org q := mir_dst h hqA
    refine Or.inr (Or.inl ⟨q, hq, (mir_capWish M hqA).1 a1, ?_, fun u hu => ?_⟩)
    · exact a2.elim (fun e => Or.inr (e2.symm.trans e)) fun e => Or.inl (e3.symm.trans e)
    · exact (a3 u hu).elim (fun e => Or.inr (e.trans e2)) fun e => Or.inl (e.trans e3)
  · have hqA : q ∈ S.A := hX.1 hq
    have c1 : S.CapWish q := (mir_capWish M hqA).1 a1
    have hw : S.Wall q := ⟨hqA, h.dmW q hqA c1.1⟩
    obtain ⟨l1, l2⟩ := M.links_of_wall hw
    have ea : S.mir.apex q = S.apex q := mir_apex h hqA
    have en : S.mir.nx q = S.pv q := mir_nx h hqA
    have ep : S.mir.pv q = S.nx q := mir_pv h hqA
    have b2 : ∀ u ∈ A, u = v ∨ u = S.apex q := fun u hu =>
      (a2 u hu).imp id fun e => e.trans ea
    have b3 : ∀ s, S.Mk s → S.org s = S.apex q →
        S.mir.Mk (S.lk s) ∧ S.mir.org (S.lk s) = S.mir.apex q := by
      intro s hs es
      refine ⟨(mir_mk_lk h hs.1).2 hs, ?_⟩
      have k1 : S.mir.org (S.lk s) = S.dst (S.lk s) := mir_org h hs.1.2.1
      have k2 : S.dst (S.lk s) = S.org s := h.dst_lk hs.1
      exact k1.trans (k2.trans (es.trans ea.symm))
    refine Or.inr (Or.inr ⟨q, hq, c1, b2, ?_⟩)
    rcases a3 with ⟨e, m, uq⟩ | ⟨e, m, uq⟩
    · rw [ep] at m uq
      have e' : S.dst q = v := (mir_org h hqA).symm.trans e
      refine Or.inr ⟨e', (mir_mk h (h.nxA q hqA)).1 m, fun s hs es => ?_⟩
      obtain ⟨k1, k2⟩ := b3 s hs es
      have k3 : S.lk s = S.nx q := uq (S.lk s) k1 k2
      exact (h.lk2 s hs.1.1).symm.trans (congrArg S.lk k3)
    · rw [en] at m uq
      have e' : S.org q = v := (mir_dst h hqA).symm.trans e
      refine Or.inl ⟨e', (mir_mk_lk h l2).1 m, fun s hs es => ?_⟩
      obtain ⟨k1, k2⟩ := b3 s hs es
      have k3 : S.lk s = S.lk (S.pv q) := uq (S.lk s) k1 k2
      exact h.lk_inj hs.1.1 (h.pvA hqA) k3

/-- the sets of Lemma 7.4 are the same in the mirror image -/
theorem mir_pay (M : Min r S d k) (hX : S.TSet X) : S.mir.Pay X v A ↔ S.Pay X v A := by
  refine ⟨fun H => pay_of_mir M hX H, fun H => ?_⟩
  have H' : S.mir.mir.Pay X v A := by
    rw [mir_mir]
    exact H
  exact pay_of_mir M.mir ((mir_tset M.glued).2 hX) H'

/-! ## 2. Counted pairs -/

/-- a link of a plain triangle is one of the two sides beside its wall `c` -/
theorem HasWT.link_cases (h : S.Glued) (hy : S.Link y) (hw : S.HasWT y) :
    ∃ c ∈ S.tri y, S.WT c ∧ (y = S.pv c ∨ y = S.nx c) := by
  obtain ⟨c, hc, w⟩ := hw
  refine ⟨c, hc, w, ?_⟩
  rcases mem_tri.1 hc with e | e | e
  · exact (w.1.1.2 (e ▸ hy)).elim
  · left
    rw [e]
    exact (h.pv_nx hy.1).symm
  · right
    rw [e]
    exact (h.nx_pv hy.1).symm

/-- a plain triangle is not a junction -/
theorem HasWT.not_jn (hw : S.HasWT x) : ¬ S.Jn x := by
  obtain ⟨c, hc, w⟩ := hw
  exact fun hj => w.1.1.2 (hj c hc)

/-- the flippable pairs in `X` with `J` behind `pv c`, if `d` is not in `X`: a flippable link is
enough -/
theorem mem_cntF (hX : S.TSet X) (hd : d ∉ X) :
    c ∈ S.cntF d X ↔ c ∈ X ∧ S.WT c ∧ S.Flp (S.pv c) ∧ S.nb c ∈ X := by
  classical
  unfold cntF
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2.wt, h2.fl, h3⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, ⟨h2, fun k => hd (hX.tri_sub h1 k), h3⟩, h4⟩

/-- the flippable pairs of the mirror image, described in `S`: here `J` lies behind `nx c` -/
theorem mem_cntF_mir (h : S.Glued) (hX : S.TSet X) (hd : d ∉ X) :
    c ∈ S.mir.cntF d X ↔ c ∈ X ∧ S.WT c ∧ S.Flp (S.nx c) ∧ S.ob c ∈ X := by
  rw [mem_cntF ((mir_tset h).2 hX) hd]
  refine and_congr_right fun hc => ?_
  have hcA : c ∈ S.A := hX.1 hc
  rw [mir_wt h hcA, mir_pv h hcA, mir_flp h (h.nxA c hcA), mir_nb h hcA]

/-- **φ(X) is the number of flippable pairs in `X`** (Lemma 7.3) -/
theorem Min.phi_eq (M : Min r S d k) (hX : S.TSet X) (hd : d ∉ X) :
    S.phi X = (S.cntF d X).card + (S.mir.cntF d X).card := by
  classical
  have h := M.glued
  have i1 : ((S.cntF d X).image S.pv).card = (S.cntF d X).card := by
    refine Finset.card_image_of_injOn fun a ha b hb e => ?_
    have a1 : a ∈ S.A := hX.1 ((mem_cntF hX hd).1 (Finset.mem_coe.1 ha)).1
    have b1 : b ∈ S.A := hX.1 ((mem_cntF hX hd).1 (Finset.mem_coe.1 hb)).1
    have e' : S.pv a = S.pv b := e
    exact (h.nx_pv a1).symm.trans ((congrArg S.nx e').trans (h.nx_pv b1))
  have i2 : ((S.mir.cntF d X).image S.nx).card = (S.mir.cntF d X).card := by
    refine Finset.card_image_of_injOn fun a ha b hb e => ?_
    have a1 : a ∈ S.A := hX.1 ((mem_cntF_mir h hX hd).1 (Finset.mem_coe.1 ha)).1
    have b1 : b ∈ S.A := hX.1 ((mem_cntF_mir h hX hd).1 (Finset.mem_coe.1 hb)).1
    exact h.nx_inj a1 b1 e
  have dj : Disjoint ((S.cntF d X).image S.pv) ((S.mir.cntF d X).image S.nx) := by
    refine Finset.disjoint_left.2 fun z h1 h2 => ?_
    obtain ⟨a, ha, ea⟩ := Finset.mem_image.1 h1
    obtain ⟨b, hb, eb⟩ := Finset.mem_image.1 h2
    obtain ⟨a1, a2, _, _⟩ := (mem_cntF hX hd).1 ha
    obtain ⟨b1, b2, _, _⟩ := (mem_cntF_mir h hX hd).1 hb
    have e1 : S.nx b = S.pv a := eb.trans ea.symm
    have e2 : b = S.nx a := by
      rw [← h.pv_nx (hX.1 b1), e1]
      exact h.pv_pv (hX.1 a1)
    exact b2.1.1.2 (e2 ▸ a2.2.1)
  rw [← i1, ← i2, ← Finset.card_union_of_disjoint dj]
  unfold phi
  refine congrArg Finset.card (Finset.ext fun y => ?_)
  rw [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨hy, hw, hl, f⟩
    obtain ⟨c, hc, w, e | e⟩ := hw.link_cases h f.1
    · have hcX : c ∈ X := hX.tri_sub hy hc
      refine Or.inl ⟨c, (mem_cntF hX hd).2 ⟨hcX, w, e ▸ f, ?_⟩, e.symm⟩
      change S.lk (S.pv c) ∈ X
      rw [← e]
      exact hl
    · have hcX : c ∈ X := hX.tri_sub hy hc
      refine Or.inr ⟨c, (mem_cntF_mir h hX hd).2 ⟨hcX, w, e ▸ f, ?_⟩, e.symm⟩
      change S.lk (S.nx c) ∈ X
      rw [← e]
      exact hl
  · rintro (⟨c, hc, e⟩ | ⟨c, hc, e⟩)
    · obtain ⟨c1, c2, c3, c4⟩ := (mem_cntF hX hd).1 hc
      subst e
      refine ⟨hX.pv_mem c1, ⟨c, ?_, c2⟩, c4, c3⟩
      rw [h.tri_pv (hX.1 c1)]
      exact mem_tri_self
    · obtain ⟨c1, c2, c3, c4⟩ := (mem_cntF_mir h hX hd).1 hc
      subst e
      refine ⟨hX.2 c c1, ⟨c, ?_, c2⟩, c4, c3⟩
      rw [h.tri_nx (hX.1 c1)]
      exact mem_tri_self

/-- a reflex plain triangle in `X` with both neighbors in `X`, one of them plain, forms a counted
reflex pair
with the other one; this uses Lemma 4.7(b) -/
theorem Min.dou_iff (M : Min r S d k) (hX : S.TSet X) (hd : d ∉ X) (hc : c ∈ X) :
    S.Dou X c ∧ S.HasWT (S.ob c) ↔ S.DFlag d c ∧ S.nb c ∈ X ∧ S.ob c ∈ X ∧ S.HasWT (S.ob c) := by
  have h := M.glued
  have hcA : c ∈ S.A := hX.1 hc
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩
    refine ⟨?_, h4, h5, h6⟩
    have hdc : d ∉ S.tri c := fun k => hd (hX.tri_sub hc k)
    rcases M.two_marks h1 hdc h2 h3 with f | f | ⟨_, j, _⟩
    · exact f
    · refine (h6.not_jn ?_).elim
      have j1 : S.mir.Jn (S.mir.nb c) := f.jn
      rw [mir_nb h hcA] at j1
      exact (mir_jn h (hX.1 h5)).1 j1
    · exact (h6.not_jn j).elim
  · rintro ⟨f, h4, h5, h6⟩
    exact ⟨⟨f.wt, f.m1, f.m2, h4, h5⟩, h6⟩

/-- **r(X) is the number of counted reflex pairs in `X`** (Lemma 7.3) -/
theorem Min.DD_eq (M : Min r S d k) (hX : S.TSet X) (hd : d ∉ X) :
    S.DD X = (S.cntD d X).card + (S.mir.cntD d X).card := by
  classical
  have h := M.glued
  unfold DD cntD
  have key : ∀ a b a' b' : ℕ, a = b' → b = a' → a + b = a' + b' := by
    intro a b a' b' h1 h2
    omega
  refine key _ _ _ _ (congrArg Finset.card (Finset.filter_congr fun c hc => ?_))
    (congrArg Finset.card (Finset.filter_congr fun c hc => ?_))
  · have hcA : c ∈ S.A := hX.1 hc
    rw [← M.mir.dou_iff ((mir_tset h).2 hX) hd hc, mir_dou h hX hc, mir_ob h hcA]
    refine and_congr_right fun k => ?_
    exact (mir_hasWT h (hX.1 k.2.2.2.1)).symm
  · exact M.dou_iff hX hd hc

end Reg
end VertexGuards
