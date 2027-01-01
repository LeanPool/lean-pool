/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.Drop

/-! # Critical pairs, and what is left without the target

Definition 4.8 and Proposition 5.6(b). `c : a → b` is the wall of a
plain triangle `t = (z, a, b)` with apex `z`. Behind its link `pv c : z → a` lies `J = (z, a, p)`;
the vertex `p` is the *target*. `FFlag` is a flippable pair, `DFlag` a reflex pair.

For a reflex pair we take out `t`, `J`, and the plain triangles with apex `p`. The components of the
rest are again as described in `Windows` (`DFlag.windows`). -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {S T : Reg D V} {r : Rule V} {d c : D} {k : ℕ} {x y : D}
  {z : V} {m : ℕ} {ρ : ℕ → D} {I : Finset ℕ} {t K : Finset D} {i j l : ℕ} {G : Finset V}

/-- the side `a → z` of the triangle `J` behind the link `z → a` of a plain triangle with the wall
`c` -/
def nb (S : Reg D V) (c : D) : D := S.lk (S.pv c)
/-- the third vertex `p` of `J` -/
def target (S : Reg D V) (c : D) : V := S.org (S.pv (S.nb c))

/-- A flippable pair: `t` is not the root, and `z a` is flippable. That `J` is a junction and not
the root follows from Lemma 4.7(a), see `FFlag.jn`. -/
structure FFlag (S : Reg D V) (d c : D) : Prop where
  wt : S.WT c
  nd : d ∉ S.tri c
  fl : S.Flp (S.pv c)

/-- A reflex pair: `t` is not the root, both of its links are reflex at `z`, `J` is a junction and
not the root, and the other neighbor of `t` is no junction or is the root. -/
structure DFlag (S : Reg D V) (d c : D) : Prop where
  wt : S.WT c
  nd : d ∉ S.tri c
  m1 : S.Mk (S.pv c)
  m2 : S.Mk (S.lk (S.nx c))
  jn : S.Jn (S.nb c)
  nj : d ∉ S.tri (S.nb c)
  free : ¬ (S.Jn (S.lk (S.nx c)) ∧ d ∉ S.tri (S.lk (S.nx c)))

/-! ## The vertices of a critical pair -/

section corners
variable (M : Min r S d k) (hc : S.WT c)
include M hc

omit M [DecidableEq D] in
theorem WT.nbA : S.nb c ∈ S.A := hc.2.2.2.1

theorem WT.nb_link : S.Link (S.nb c) := hc.2.2.symm M.glued

omit M in
omit [DecidableEq D] in
theorem WT.lk_nb (h : S.Glued) : S.lk (S.nb c) = S.pv c := h.lk2 _ hc.2.2.1

theorem WT.org_nb : S.org (S.nb c) = S.org c := by
  have h := M.glued
  change S.org (S.lk (S.pv c)) = _
  rw [h.org_lk hc.2.2, h.dst_pv hc.1.1.1]

theorem WT.dst_nb : S.dst (S.nb c) = S.org (S.pv c) := M.glued.dst_lk hc.2.2

omit M [DecidableEq D] hc in
theorem WT.org_pv_nb : S.org (S.pv (S.nb c)) = S.target c := rfl

theorem WT.dst_pv_nb : S.dst (S.pv (S.nb c)) = S.org c := by
  rw [M.glued.dst_pv (x := S.nb c) hc.2.2.2.1, hc.org_nb M]

theorem WT.org_nx_nb : S.org (S.nx (S.nb c)) = S.org (S.pv c) := hc.dst_nb M

omit M [DecidableEq D] hc in
theorem WT.dst_nx_nb : S.dst (S.nx (S.nb c)) = S.target c := rfl

/-- If `J` is a junction, then `z`, `a`, `p` lie on three different boundary curves, and `b` on that
of `a`. -/
theorem WT.lines (hj : S.Jn (S.nb c)) {ln : V → ℕ} {o : ℕ} (hP : S.Piece ln o) :
    ln (S.org (S.nx c)) = ln (S.org c) ∧ ln (S.target c) ≠ ln (S.org c) ∧
      ln (S.target c) ≠ ln (S.org (S.pv c)) ∧ ln (S.org (S.pv c)) ≠ ln (S.org c) := by
  refine ⟨hP.wall c hc.1.1, ?_, ?_, ?_⟩
  · have h1 := M.two_lines hP (hj _ Reg.pv_mem_tri)
    rwa [hc.dst_pv_nb M, WT.org_pv_nb] at h1
  · have h1 := M.two_lines hP (hj _ Reg.nx_mem_tri)
    rw [hc.org_nx_nb M, WT.dst_nx_nb] at h1
    exact h1.symm
  · have h1 := M.two_lines hP hc.2.2
    rwa [M.glued.dst_pv hc.1.1.1] at h1

/-- the target is no vertex of the plain triangle -/
theorem WT.target_not (hj : S.Jn (S.nb c)) (hx : x ∈ S.tri c) : S.org x ≠ S.target c := by
  obtain ⟨ln, o, hP⟩ := M.ok
  obtain ⟨h1, h2, h3, _⟩ := hc.lines M hj hP
  intro e
  rcases Reg.mem_tri.1 hx with e1 | e1 | e1
  · exact h2 (by rw [← e, e1])
  · exact h2 (by rw [← e, e1, h1])
  · exact h3 (by rw [← e, e1])

/-- the link `z b` is not the side opposite `p` of a triangle in the fan of `p` -/
theorem WT.apart (hj : S.Jn (S.nb c)) (R : S.Row (S.target c) m ρ) (hi : i < m) :
    S.lk (S.nx c) ≠ S.nx (ρ i) := by
  intro e
  have h := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  obtain ⟨h1, h2, h3, h4⟩ := hc.lines M hj hP
  have hiA := R.memA hi
  -- `ρ i` leads from `p` to `z`
  have e1 : S.dst (ρ i) = S.org (S.pv c) := by
    change S.org (S.nx (ρ i)) = _
    rw [← e, h.org_lk hc.2.1]
    rfl
  have e2 : S.lk (S.nx (S.nb c)) = ρ i := by
    have a1 := hj _ (Reg.nx_mem_tri (S := S) (x := S.nb c))
    refine M.no_double (a1.symm h) ?_ ?_ ?_
    · by_contra hn
      have := hP.wall (ρ i) ⟨hiA, hn⟩
      rw [e1, R.org_eq hi] at this
      exact h3 this.symm
    · rw [h.org_lk a1, R.org_eq hi, WT.dst_nx_nb]
    · rw [h.dst_lk a1, e1, hc.org_nx_nb M]
  -- the fan of `z` closes up after three steps
  have hzA : S.pv c ∈ S.A := h.pvA hc.1.1.1
  obtain ⟨n, σ, Q⟩ := M.exists_row hzA
  obtain ⟨a, ha, ha'⟩ := (Q.mem _).1 ⟨hzA, rfl⟩
  have s : ∀ i < n, ∀ w, σ i = w → S.Link (S.pv w) → i + 1 < n ∧ σ (i + 1) = S.lk (S.pv w) := by
    rintro i hi w rfl hl
    have h5 : i + 1 < n := by
      by_contra hc
      obtain rfl : i = n - 1 := by omega
      exact Q.last.2 hl
    exact ⟨h5, (Q.step i h5).2⟩
  have hbA := hc.nbA
  have k1 : S.pv (S.pv c) = S.nx c := h.pv_pv hc.1.1.1
  have k2 : S.pv (S.lk (S.nx c)) = ρ i := by rw [e, h.pv_nx hiA]
  have k3 : S.lk (ρ i) = S.nx (S.nb c) := by
    rw [← e2, h.lk2 _ (h.nxA _ hbA)]
  have k4 : S.pv (S.nx (S.nb c)) = S.nb c := h.pv_nx hbA
  obtain ⟨s1, s2⟩ := s a ha _ ha' (k1.symm ▸ hc.2.1)
  obtain ⟨s3, s4⟩ := s _ s1 _ s2 (by
    rw [k1, k2, ← e2]
    exact (hj _ Reg.nx_mem_tri).symm h)
  rw [k1, k2, k3] at s4
  obtain ⟨s5, s6⟩ := s _ s3 _ s4 (by rw [k4]; exact hc.nb_link M)
  rw [k4, hc.lk_nb h, ← ha'] at s6
  have := Q.index_inj s5 ha s6
  omega

end corners

/-! ## What is taken out for a reflex pair -/

/-- the place of `J` in the fan of the target -/
theorem WT.place (M : Min r S d k) (hc : S.WT c) (R : S.Row (S.target c) m ρ) :
    ∃ j < m, ρ j = S.pv (S.nb c) :=
  (R.mem _).1 ⟨M.glued.pvA (hc.nbA), rfl⟩

section cut
variable (M : Min r S d k) (f : S.DFlag d c) (R : S.Row (S.target c) m ρ) (hj : j < m)
  (hjJ : ρ j = S.pv (S.nb c))
include M f R hj hjJ

omit R hj in
theorem DFlag.nx_place : S.nx (ρ j) = S.nb c := by rw [hjJ, M.glued.nx_pv (f.wt.nbA)]

omit R hj in
theorem DFlag.pv_place : S.pv (ρ j) = S.nx (S.nb c) := by rw [hjJ, M.glued.pv_pv (f.wt.nbA)]

omit R hj in
theorem DFlag.tri_place : S.tri (ρ j) = S.tri (S.nb c) := by
  rw [hjJ, M.glued.tri_pv (f.wt.nbA)]

omit R hj in
theorem DFlag.not_pst : j ∉ S.pst m ρ := fun h1 => by
  have h2 := (mem_pst.1 h1).2.1.2
  rw [f.nx_place M hjJ] at h2
  exact h2 (f.wt.nb_link M)

theorem DFlag.cut : S.Cut (S.target c) m ρ (insert j (S.pst m ρ)) (S.tri c) := by
  have h := M.glued
  have hcA := f.wt.1.1.1
  have hdis : ∀ x ∈ S.tri c, x ∉ S.band m ρ := by
    intro x hx hb
    obtain ⟨_, y, hy, e⟩ := (R.mem_band M).1 hb
    rw [h.tri_eq hcA hx] at hy
    exact f.wt.target_not M f.jn hy e
  refine ⟨R, fun i hi => ?_, h.tset_tri hcA, hdis, fun i hi hiI => ?_, fun i hi => ?_, ?_⟩
  · rcases mem_insert.1 hi with rfl | hi
    · exact hj
    · exact (mem_pst.1 hi).1
  · rw [mem_insert, not_or] at hiI
    rcases (R.cut M).out i hi hiI.2 with h1 | ⟨h1, _⟩
    · exact Or.inl h1
    · refine Or.inr ⟨h1, fun h2 => ?_⟩
      have hb := h.lk2 _ h1.1
      rcases mem_tri.1 h2 with e | e | e
      · exact f.wt.1.1.2 (e ▸ h1.symm h)
      · exact f.wt.apart M f.jn R hi (by rw [← e, hb])
      · refine hiI.1 (R.index_inj hi hj (h.nx_inj (R.memA hi) (R.memA hj) ?_))
        rw [f.nx_place M hjJ, ← hb, e]
        rfl
  · rcases mem_insert.1 hi with rfl | hi
    · rw [f.nx_place M hjJ]
      refine ⟨fun h1 => ?_, fun _ => ?_⟩
      · obtain ⟨_, _, _, h2, _⟩ := mem_wsh.1 h1
        exact h2.2 (f.wt.nb_link M)
      · rw [f.wt.lk_nb h]
        exact pv_mem_tri
    · obtain ⟨h1, h2⟩ := (R.cut M).inn i hi
      exact ⟨h1, fun h3 => (notMem_empty _ (h2 h3)).elim⟩
  · have key : ∀ x, S.Link x → S.lk x ∈ S.tri c → x ∉ S.band m ρ ∪ S.tri c →
        x = S.lk (S.nx c) := by
      intro x h1 h2 h3
      have hb := h.lk2 _ h1.1
      rcases mem_tri.1 h2 with e | e | e
      · exact (f.wt.1.1.2 (e ▸ h1.symm h)).elim
      · rw [← e, hb]
      · refine (h3 (mem_union_left _ (Reg.mem_band.2 ⟨j, hj, ?_⟩))).elim
        rw [← hb, e, f.tri_place M hjJ]
        exact mem_tri_self
    intro x y hx hy hx' hy' hx2 hy2
    rw [key x hx hx' hx2, key y hy hy' hy2]

/-- the other neighbor of `t` is neither `t` nor a triangle of the fan of `p` -/
theorem DFlag.out_rest : S.lk (S.nx c) ∈ S.rest m ρ (S.tri c) := by
  have h := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  have C := f.cut M R hj hjJ
  refine mem_rest.2 ⟨f.wt.2.1.2.1, fun h1 => ?_,
    hP.lk_not_mem_tri' f.wt.1.1.1 nx_mem_tri f.wt.2.1⟩
  obtain ⟨i, hi, h2⟩ := Reg.mem_band.1 h1
  refine f.wt.apart M f.jn R hi ((R.run M).eq_nx h hi h2 (f.wt.2.1.symm h) ?_)
  rw [h.lk2 _ f.wt.2.1.1]
  exact C.dis _ nx_mem_tri

/-- The assumption `close` of `Min.step`: a set that contains `p` and is good on the rest is good,
because `p` hits `J`, and `t` is supported by `J` and its other neighbor. -/
theorem DFlag.close (T : Reg D V) (G : Finset V)
    (h1 : Reach r d S T) (h2 : Same (S.band m ρ ∪ S.tri c) S T)
    (h3 : ∀ x ∈ S.rest m ρ (S.tri c), (S.res (S.rest m ρ (S.tri c))).Leaf x → Same (S.tri x) S T)
    (h4 : S.target c ∈ G) (h6 : ∀ q ∈ S.wsh m ρ, S.org q ∈ G ∨ S.dst q ∈ G)
    (h7 : ∀ x ∈ S.rest m ρ (S.tri c), (T.res (S.rest m ρ (S.tri c))).Fed G x)
    (h8 : d ∈ S.rest m ρ (S.tri c) → T.Hit G d) : T.Good G d := by
  have h := M.glued
  have C := f.cut M R hj hjJ
  have hK := C.tsetK M
  have h9 : ∀ y ∈ S.band m ρ, T.Hit G y ∧ T.Fed G y := fun y hy =>
    R.fed M h1 hK h2 subset_union_left h4 h6 hy
  have hJ : S.tri (S.nb c) ⊆ S.band m ρ := fun x hx =>
    Reg.mem_band.2 ⟨j, hj, (f.tri_place M hjJ).symm ▸ hx⟩
  have ho := Reg.mem_rest.1 (f.out_rest M R hj hjJ)
  obtain ⟨a1, a2⟩ := M.hit_out hK h1 h3 h7 h8 f.wt.2.1
    (mem_union_right _ Reg.nx_mem_tri) (by rw [mem_union, not_or]; exact ho.2) f.free
  have hL : T.Leans G c := M.wt_leans f.wt h1 (h2.mono subset_union_right) a1
    (h2.mono (hJ.trans subset_union_left)) f.m1 f.m2 a2 (h9 _ (hJ Reg.mem_tri_self)).1
  refine M.good_lift hK h1 h2 (fun y hy => ?_) h7 ?_
  · rcases mem_union.1 hy with hy | hy
    · exact (h9 y hy).2
    · exact M.wt_fed f.wt hK h1 h2 subset_union_right hL hy
  · by_cases hd : d ∈ S.band m ρ ∪ S.tri c
    · rcases mem_union.1 hd with hd | hd
      · exact (h9 d hd).1
      · exact (f.nd hd).elim
    · exact h8 (mem_sdiff.2 ⟨M.hd, hd⟩)

omit R in
theorem DFlag.pv_out : S.lk (S.pv c) ∈ S.band m ρ :=
  Reg.mem_band.2 ⟨j, hj, (f.tri_place M hjJ).symm ▸ Reg.mem_tri_self⟩

/-- the weight of the rest when the fan of `p` and `t` are taken out -/
theorem DFlag.value : (S.res (S.rest m ρ (S.tri c))).val6 +
    6 * ((insert j (S.pst m ρ)).card + (S.wsh m ρ).card + 1) +
      6 * (∑ x ∈ S.band m ρ, S.dm x) = 18 * k + 6 := by
  classical
  have h := M.glued
  have C := f.cut M R hj hjJ
  have C0 := R.cut M
  have a1 := R.value_pst M
  rw [R.am_zero M] at a1
  have hY : S.TSet (S.rest m ρ ∅) := TSet.compl h (C0.tsetK M)
  have ht : S.tri c ⊆ S.rest m ρ ∅ := fun x hx =>
    Reg.mem_rest.2 ⟨C.ts.1 hx, C.dis x hx, notMem_empty x⟩
  have a2 := (h.res hY).val6_split (C.ts.res ht)
  obtain ⟨a3, a4⟩ := M.wt_val f.wt
  have a5 : (S.res (S.rest m ρ ∅)).exits (S.tri c) = {S.nx c} := by
    rw [exits_res hY.1 ht, a4]
    ext x
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨e | e, h2⟩
      · exact e
      · exact ((Reg.mem_rest.1 h2).2.1 (e ▸ f.pv_out M hj hjJ)).elim
    · rintro rfl
      have h3 := Reg.mem_rest.1 (f.out_rest M R hj hjJ)
      exact ⟨Or.inl rfl, Reg.mem_rest.2 ⟨h3.1, h3.2.1, notMem_empty _⟩⟩
  have a6 : S.rest m ρ ∅ \ S.tri c = S.rest m ρ (S.tri c) := by
    ext x
    simp only [Reg.mem_rest, mem_sdiff, notMem_empty, not_false_eq_true, and_true, and_assoc]
  rw [a5, card_singleton] at a2
  change (S.res (S.tri c)).val6 + (S.res (S.rest m ρ ∅ \ S.tri c)).val6 = _ at a2
  rw [a6, a3] at a2
  rw [card_insert_of_notMem (f.not_pst M hjJ)]
  omega

/-- Every component has at least two links at `p` to the triangles taken out: by
Lemma 5.2, their number is even. -/
theorem DFlag.two (hx : x ∈ S.wind ρ (insert j (S.pst m ρ)) (S.tri c)) :
    2 ≤ ((brd m (insert j (S.pst m ρ))).filter fun p =>
      ρ p.2 ∈ S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) x).card := by
  classical
  have h := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  have C := f.cut M R hj hjJ
  set I := insert j (S.pst m ρ) with hI
  have hjI : j ∈ I := mem_insert_self _ _
  set B := S.lobe ρ I (S.tri c) x with hB
  have h1 : 2 ≤ (S.exits B).card :=
    M.two_exits (C.tset_lobe M (x := x)) ⟨x, Reg.Cut.lobe_self hx⟩ fun e =>
      (Reg.mem_wind.1 (Reg.Cut.lobe_sub (e.symm ▸ R.memA hj))).2.1 j hjI Reg.mem_tri_self
  -- the exits at `p`
  set P := (brd m I).filter fun p => ρ p.2 ∈ B with hP'
  set E := P.image fun p => S.gate ρ p.1 p.2 with hE
  have h2 : ∀ y ∈ S.exits B, y ∉ E → y = S.lk (S.nx c) := by
    intro y hy hyE
    obtain ⟨h3, h4, h5⟩ := Reg.mem_exits.1 hy
    have h6 := Reg.mem_wind.1 (Reg.Cut.lobe_sub h3)
    rcases C.lobe_exit M hx hy with h7 | ⟨a, b, h7, h8, h9⟩
    · have hb := h.lk2 _ h4.1
      rcases mem_tri.1 h7 with e | e | e
      · exact (f.wt.1.1.2 (e ▸ h4.symm h)).elim
      · rw [← e, hb]
      · refine (h6.2.1 j hjI ?_).elim
        rw [← hb, e, f.tri_place M hjJ]
        exact Reg.mem_tri_self
    · exact (hyE (mem_image.2 ⟨(a, b), mem_filter.2 ⟨h7, h9⟩, h8.symm⟩)).elim
  obtain ⟨l1, l2, l3, l4⟩ := f.wt.lines M f.jn hP
  -- at `p` there is an even number of exits
  set φ : ℕ → ZMod 2 := fun n => if n = ln (S.target c) then 1 else 0 with hφ
  have p1 : φ (ln (S.target c)) = 1 := ite_eq_left rfl
  have p0 : ∀ n, n ≠ ln (S.target c) → φ n = 0 := fun n hn => ite_eq_right hn
  have h3 := Reg.cut_parity h (C.tset_lobe M (x := x)) hP.lab φ
  have h4 : ∀ y ∈ S.exits B, φ (ln (S.org y)) + φ (ln (S.org (S.nx y))) =
      if y ∈ E then 1 else 0 := by
    intro y hy
    obtain ⟨_, h5, _⟩ := Reg.mem_exits.1 hy
    split_ifs with hyE
    · obtain ⟨p, hp, e⟩ := mem_image.1 hyE
      have h6 := (mem_brd.1 (show (p.1, p.2) ∈ brd m I from (mem_filter.1 hp).1)).2.1
      have h7 := M.two_lines hP h5
      have h8 : S.org y = S.target c ∨ S.dst y = S.target c := by
        have e : (if p.2 = p.1 + 1 then ρ p.2 else S.pv (ρ p.2)) = y := e
        split_ifs at e
        · exact Or.inl (by rw [← e, R.org_eq h6])
        · exact Or.inr (by rw [← e, h.dst_pv (R.memA h6), R.org_eq h6])
      rcases h8 with h8 | h8
      · rw [h8] at h7
        have h7 : ln (S.target c) ≠ ln (S.org (S.nx y)) := h7
        rw [h8, p1, p0 _ h7.symm, add_zero]
      · rw [h8] at h7
        have h8 : S.org (S.nx y) = S.target c := h8
        rw [h8, p1, p0 _ h7, zero_add]
    · have e := h2 y hy hyE
      have e1 : S.org y = S.org (S.pv c) := by rw [e, h.org_lk f.wt.2.1]; rfl
      have e2 : S.org (S.nx y) = S.org (S.nx c) := by
        rw [e]
        exact h.dst_lk f.wt.2.1
      rw [e1, e2, l1, p0 _ l3.symm, p0 _ l2.symm, add_zero]
  have h5 : ((((S.exits B).filter fun y => y ∈ E).card : ℕ) : ZMod 2) = 0 := by
    rw [← h3, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [h4 y hy]
    split_ifs <;> simp
  have h6 : 2 ∣ ((S.exits B).filter fun y => y ∈ E).card := (ZMod.natCast_eq_zero_iff _ 2).1 h5
  have h7 : ((S.exits B).filter fun y => y ∉ E).card ≤ 1 := card_le_one.2 fun a ha b hb => by
    obtain ⟨a1, a2⟩ := mem_filter.1 ha
    obtain ⟨b1, b2⟩ := mem_filter.1 hb
    rw [h2 a a1 a2, h2 b b1 b2]
  have h8 := card_filter_add_card_filter_not (s := S.exits B) (fun y => y ∈ E)
  have h9 : ((S.exits B).filter fun y => y ∈ E).card ≤ P.card :=
    (card_le_card fun y hy => (mem_filter.1 hy).2).trans card_image_le
  omega

/-- **Proposition 5.6(b).** Take out the plain triangles whose apex is the target `p`,
and `J` and `t`. The components of the rest are as described in `Windows`. The place of `J` is `j`.
-/
theorem DFlag.windows : S.Windows m ρ (insert j (S.pst m ρ)) (S.tri c) :=
  M.windows (f.cut M R hj hjJ) (fun T G h1 h2 h3 h4 h6 h7 h8 =>
    f.close M R hj hjJ T G h1 h2 h3 h4 h6 h7 h8) (f.value M R hj hjJ)
    fun _ hx => f.two M R hj hjJ hx

end cut
end Reg
end VertexGuards
