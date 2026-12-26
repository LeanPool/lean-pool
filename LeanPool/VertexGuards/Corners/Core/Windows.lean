/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.Cut

/-! # Taking out a fan: what is taken out, and the groups behind the triangles

`Cut` describes the two situations in which we count, the one of Proposition 5.3 (`t` is
empty) and the one of Proposition 5.6 (`t` is one triangle). `F i` is the group of the
piece behind the triangle `ρ i` of the fan, `lobe x` the component of `x` when only the triangles at
the places `I` and `t` are taken out. The main step is `Cut.closed_win`: no link leads from what
belongs to one group to something that belongs to another one. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {S : Reg D V} {r : Rule V} {d : D} {k : ℕ} {x y : D}
  {z : V} {m : ℕ} {ρ : ℕ → D} {I : Finset ℕ} {t : Finset D} {i j l : ℕ}

/-! ## The fan of a vertex of a smallest counterexample -/

theorem Row.nx_ne (M : Min r S d k) (R : S.Row z m ρ) (hi : i < m) : S.org (S.nx (ρ i)) ≠ z := by
  have := M.ends_ne (R.memA hi)
  rw [R.org_eq hi] at this
  exact this.symm

theorem Row.pv_ne (M : Min r S d k) (R : S.Row z m ρ) (hi : i < m) : S.org (S.pv (ρ i)) ≠ z := by
  have h1 := M.ends_ne (M.glued.pvA (R.memA hi))
  rwa [M.glued.dst_pv (R.memA hi), R.org_eq hi] at h1

/-- only one vertex of a triangle in the fan is `z` -/
theorem Row.eq_of_org (M : Min r S d k) (R : S.Row z m ρ) (hi : i < m) (hx : x ∈ S.tri (ρ i))
    (e : S.org x = z) : x = ρ i := by
  rcases mem_tri.1 hx with e1 | e1 | e1
  · exact e1
  · exact (R.nx_ne M hi (e1 ▸ e)).elim
  · exact (R.pv_ne M hi (e1 ▸ e)).elim

theorem Row.run (M : Min r S d k) (R : S.Row z m ρ) : S.Strip m ρ where
  mem := fun _ hi => R.memA hi
  dis := fun _ hi _ hj h => R.index_inj hi hj (R.eq_of_org M hi h (R.org_eq hj)).symm
  pos := R.pos
  first := R.first
  last := R.last
  step := R.step

theorem Row.mem_band (M : Min r S d k) (R : S.Row z m ρ) :
    x ∈ S.band m ρ ↔ x ∈ S.A ∧ ∃ y ∈ S.tri x, S.org y = z := by
  have h := M.glued
  constructor
  · intro hx
    obtain ⟨i, hi, hxi⟩ := Reg.mem_band.1 hx
    exact ⟨h.tri_sub (R.memA hi) hxi, ρ i, h.mem_tri_symm (R.memA hi) hxi, R.org_eq hi⟩
  · rintro ⟨hx, y, hy, e⟩
    obtain ⟨i, hi, e1⟩ := (R.mem y).1 ⟨h.tri_sub hx hy, e⟩
    exact Reg.mem_band.2 ⟨i, hi, e1 ▸ h.mem_tri_symm hx hy⟩

/-- the side opposite `z` is not glued to a triangle of the fan: Lemma 4.5(c) -/
theorem Row.opp_band (M : Min r S d k) (R : S.Row z m ρ) (hi : i < m)
    (hl : S.Link (S.nx (ρ i))) : S.lk (S.nx (ρ i)) ∉ S.band m ρ := by
  have h := M.glued
  intro hc
  obtain ⟨j, hj, hj1⟩ := Reg.mem_band.1 hc
  rcases mem_tri.1 hj1 with e | e | e
  · refine R.pv_ne M hi ?_
    have e1 : S.dst (S.nx (ρ i)) = S.org (S.pv (ρ i)) := rfl
    rw [← e1, ← h.org_lk hl, e, R.org_eq hj]
  · obtain ⟨ln, o, hP⟩ := M.ok
    exact R.opp (M.neat hP) hi hj hl e
  · refine R.nx_ne M hi ?_
    rw [← h.dst_lk hl, e, h.dst_pv (R.memA hj), R.org_eq hj]

/-- a link between a triangle of the strip and a triangle outside is the side opposite the common
vertex -/
theorem Strip.eq_nx (h : S.Glued) (R : S.Strip m ρ) (hi : i < m) (hx : x ∈ S.tri (ρ i))
    (hl : S.Link x) (ho : S.lk x ∉ S.band m ρ) : x = S.nx (ρ i) := by
  rcases mem_tri.1 hx with e | e | e
  · refine (ho ?_).elim
    have h1 := (R.link_iff h hi).1 (e ▸ hl)
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [e, R.lk_succ h hi]
    exact Reg.mem_band.2 ⟨j, by omega, pv_mem_tri⟩
  · exact e
  · refine (ho ?_).elim
    have h1 := (R.link_pv hi).1 (e ▸ hl)
    rw [e, R.lk_pv h1]
    exact Reg.mem_band.2 ⟨i + 1, h1, mem_tri_self⟩

/-! ## What is taken out -/

/-- the loaded walls opposite `z` -/
def wsh (S : Reg D V) (m : ℕ) (ρ : ℕ → D) : Finset D :=
  ((range m).filter fun i => S.Wall (S.nx (ρ i)) ∧ 0 < S.dm (S.nx (ρ i))).image fun i => S.nx (ρ i)

theorem mem_wsh : x ∈ S.wsh m ρ ↔ ∃ i < m, x = S.nx (ρ i) ∧ S.Wall x ∧ 0 < S.dm x := by
  simp only [wsh, mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨i, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨i, h1, rfl, h2, h3⟩
  · rintro ⟨i, h1, rfl, h2, h3⟩
    exact ⟨i, ⟨h1, h2, h3⟩, rfl⟩

theorem wsh_band (hx : x ∈ S.wsh m ρ) : x ∈ S.band m ρ := by
  obtain ⟨i, hi, e, _⟩ := mem_wsh.1 hx
  exact Reg.mem_band.2 ⟨i, hi, e ▸ nx_mem_tri⟩

/-- The fan of `z` with `m` triangles, and a set `t` of further triangles, which is empty or a
single triangle in our two cases. `I` is the set of the places without a piece behind them: the side
opposite `z` is a wall without demand or leads to `t`. At all other places it is a loaded wall or a
link that does not lead to `t`. At most one link leads to `t` from outside the fan and `t`. -/
structure Cut (S : Reg D V) (z : V) (m : ℕ) (ρ : ℕ → D) (I : Finset ℕ) (t : Finset D) : Prop where
  row : S.Row z m ρ
  sub : ∀ i ∈ I, i < m
  ts : S.TSet t
  dis : ∀ x ∈ t, x ∉ S.band m ρ
  out : ∀ i < m, i ∉ I →
    S.nx (ρ i) ∈ S.wsh m ρ ∨ (S.Link (S.nx (ρ i)) ∧ S.lk (S.nx (ρ i)) ∉ t)
  inn : ∀ i ∈ I, S.nx (ρ i) ∉ S.wsh m ρ ∧ (S.Link (S.nx (ρ i)) → S.lk (S.nx (ρ i)) ∈ t)
  one : ∀ x y, S.Link x → S.Link y → S.lk x ∈ t → S.lk y ∈ t → x ∉ S.band m ρ ∪ t →
    y ∉ S.band m ρ ∪ t → x = y

/-- the triangles outside the fan and outside `t` -/
def rest (S : Reg D V) (m : ℕ) (ρ : ℕ → D) (t : Finset D) : Finset D := S.A \ (S.band m ρ ∪ t)
/-- what is left if only the triangles at the places `I` and `t` are taken out -/
def wind (S : Reg D V) (ρ : ℕ → D) (I : Finset ℕ) (t : Finset D) : Finset D :=
  S.A \ (I.biUnion (fun i => S.tri (ρ i)) ∪ t)
/-- the component of `wind` that contains the side `x` -/
def lobe (S : Reg D V) (ρ : ℕ → D) (I : Finset ℕ) (t : Finset D) (x : D) : Finset D :=
  (S.res (S.wind ρ I t)).cmp x
/-- the group of the piece behind the triangle at the place `i` -/
def F (S : Reg D V) (m : ℕ) (ρ : ℕ → D) (t : Finset D) (i : ℕ) :
    Quot (S.Nb (S.rest m ρ t ∪ S.wsh m ρ)) := S.cls _ (S.org (S.nx (ρ i)))

theorem mem_rest : x ∈ S.rest m ρ t ↔ x ∈ S.A ∧ x ∉ S.band m ρ ∧ x ∉ t := by
  simp only [rest, mem_sdiff, mem_union, not_or]

theorem mem_wind : x ∈ S.wind ρ I t ↔ x ∈ S.A ∧ (∀ i ∈ I, x ∉ S.tri (ρ i)) ∧ x ∉ t := by
  simp only [wind, mem_sdiff, mem_union, not_or, mem_biUnion, not_exists, not_and]

namespace Cut
variable (M : Min r S d k) (C : S.Cut z m ρ I t)
include M C

theorem tsetK : S.TSet (S.band m ρ ∪ t) := ((C.row.run M).tset M.glued).union C.ts

omit M in
theorem neK : (S.band m ρ ∪ t).Nonempty :=
  ⟨ρ 0, mem_union_left _ (Reg.mem_band.2 ⟨0, C.row.pos, mem_tri_self⟩)⟩

omit M in
theorem rest_wind (hx : x ∈ S.rest m ρ t) : x ∈ S.wind ρ I t := by
  obtain ⟨h1, h2, h3⟩ := mem_rest.1 hx
  exact mem_wind.2 ⟨h1, fun i hi h4 => h2 (Reg.mem_band.2 ⟨i, C.sub i hi, h4⟩), h3⟩

theorem place_wind (hi : i < m) (hiI : i ∉ I) (hx : x ∈ S.tri (ρ i)) : x ∈ S.wind ρ I t := by
  have h := M.glued
  refine mem_wind.2 ⟨h.tri_sub (C.row.memA hi) hx, fun j hj h1 => hiI ?_, fun h1 =>
    C.dis x h1 (Reg.mem_band.2 ⟨i, hi, hx⟩)⟩
  rwa [(C.row.run M).uniq h hi (C.sub j hj) hx h1]

omit C M in
theorem wind_cases (hx : x ∈ S.wind ρ I t) :
    x ∈ S.rest m ρ t ∨ ∃ i < m, i ∉ I ∧ x ∈ S.tri (ρ i) := by
  obtain ⟨h1, h2, h3⟩ := mem_wind.1 hx
  by_cases c : x ∈ S.band m ρ
  · obtain ⟨i, hi, hxi⟩ := Reg.mem_band.1 c
    exact Or.inr ⟨i, hi, fun hc => h2 i hc hxi, hxi⟩
  · exact Or.inl (mem_rest.2 ⟨h1, c, h3⟩)

theorem tset_wind : S.TSet (S.wind ρ I t) := by
  have h := M.glued
  refine TSet.compl h (TSet.union ⟨fun x hx => ?_, fun x hx => ?_⟩ C.ts)
  · obtain ⟨i, hi, hxi⟩ := mem_biUnion.1 hx
    exact h.tri_sub (C.row.memA (C.sub i hi)) hxi
  · obtain ⟨i, hi, hxi⟩ := mem_biUnion.1 hx
    exact mem_biUnion.2 ⟨i, hi, (h.tset_tri (C.row.memA (C.sub i hi))).2 x hxi⟩

/-- behind the triangle at a place that is not in `I` lies a loaded wall or a triangle of `rest`;
here for a link -/
theorem lk_rest (hi : i < m) (hl : S.Link (S.nx (ρ i))) (hiI : i ∉ I) :
    S.lk (S.nx (ρ i)) ∈ S.rest m ρ t := by
  refine mem_rest.2 ⟨hl.2.1, C.row.opp_band M hi hl, ?_⟩
  rcases C.out i hi hiI with h1 | h1
  · obtain ⟨_, _, _, h2, _⟩ := mem_wsh.1 h1
    exact (h2.2 hl).elim
  · exact h1.2

/-- both ends of the side opposite `z` lie in the group behind the place -/
theorem F_dst (hi : i < m) (hiI : i ∉ I) :
    S.cls (S.rest m ρ t ∪ S.wsh m ρ) (S.dst (S.nx (ρ i))) = S.F m ρ t i := by
  rcases C.out i hi hiI with h1 | h1
  · exact cls_side (mem_union_right _ h1)
  · have h2 := C.lk_rest M hi h1.1 hiI
    have h3 := cls_side (S := S) (mem_union_left (S.wsh m ρ) h2)
    rw [M.glued.dst_lk h1.1, M.glued.org_lk h1.1] at h3
    exact h3.symm

theorem F_succ (hi : i + 1 < m) (hiI : i ∉ I) : S.F m ρ t i = S.F m ρ t (i + 1) := by
  have h := M.glued
  have R := C.row.run M
  rw [← C.F_dst M (by omega) hiI]
  have h1 : S.dst (S.nx (ρ i)) = S.org (S.nx (ρ (i + 1))) := by
    change S.org (S.pv (ρ i)) = S.dst (ρ (i + 1))
    rw [← R.lk_pv hi, h.dst_lk (R.step i hi).1]
  exact congrArg _ h1

/-- Let `B` consist of the triangles outside the fan and `t` that belong to the group `g`, and of
the triangles of the fan behind which `g` lies. No link of `wind` leaves `B`. -/
theorem closed_win (g : Quot (S.Nb (S.rest m ρ t ∪ S.wsh m ρ))) (B : Finset D)
    (hB : ∀ x, x ∈ B ↔ (x ∈ S.rest m ρ t ∧ S.cls _ (S.org x) = g) ∨
      ∃ i < m, i ∉ I ∧ S.F m ρ t i = g ∧ x ∈ S.tri (ρ i)) :
    (S.res (S.wind ρ I t)).Closed B := by
  have h := M.glued
  have R := C.row.run M
  have hN := C.tset_wind M
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, fun x hx hl => ?_⟩
  · rcases (hB x).1 hx with h1 | ⟨i, hi, hiI, _, h1⟩
    · exact C.rest_wind h1.1
    · exact C.place_wind M hi hiI h1
  · rcases (hB x).1 hx with h1 | ⟨i, hi, hiI, h2, h1⟩
    · have h3 : S.nx x ∈ S.rest m ρ t := (TSet.compl h (C.tsetK M)).2 x h1.1
      refine (hB _).2 (Or.inl ⟨h3, ?_⟩)
      rw [← h1.2]
      exact cls_side (mem_union_left _ h1.1)
    · exact (hB _).2 (Or.inr ⟨i, hi, hiI, h2, (h.tset_tri (C.row.memA hi)).2 x h1⟩)
  · obtain ⟨hxN, hl, hlN⟩ := (link_res hN.1).1 hl
    have hls := hl.symm h
    rcases (hB x).1 hx with ⟨h1, h2⟩ | ⟨i, hi, hiI, h2, h1⟩
    · rcases wind_cases hlN with h3 | ⟨i, hi, hiI, h3⟩
      · refine (hB _).2 (Or.inl ⟨h3, ?_⟩)
        change S.cls _ (S.org (S.lk x)) = g
        rw [h.org_lk hl, ← h2]
        exact cls_side (mem_union_left _ h1)
      · refine (hB _).2 (Or.inr ⟨i, hi, hiI, ?_, h3⟩)
        have h4 : S.lk x = S.nx (ρ i) :=
          R.eq_nx h hi h3 hls (by rw [h.lk2 x hl.1]; exact (mem_rest.1 h1).2.1)
        rw [← h2, F, ← h4, h.org_lk hl]
        exact cls_side (mem_union_left _ h1)
    · rcases wind_cases (m := m) hlN with h3 | ⟨j, hj, hjI, h3⟩
      · refine (hB _).2 (Or.inl ⟨h3, ?_⟩)
        have h4 : x = S.nx (ρ i) := R.eq_nx h hi h1 hl (mem_rest.1 h3).2.1
        change S.cls _ (S.org (S.lk x)) = g
        rw [h.org_lk hl, h4, C.F_dst M hi hiI, h2]
      · refine (hB _).2 (Or.inr ⟨j, hj, hjI, ?_, h3⟩)
        rw [← h2]
        rcases mem_tri.1 h1 with e | e | e
        · have h5 := (R.link_iff h hi).1 (e ▸ hl)
          obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
          have h6 : S.lk x = S.pv (ρ p) := by rw [e, R.lk_succ h hi]
          have h7 : j = p :=
            R.uniq h hj (by omega) h3 (h6 ▸ pv_mem_tri)
          subst h7
          exact C.F_succ M hi hjI
        · exfalso
          exact C.row.opp_band M hi (e ▸ hl) (e ▸ Reg.mem_band.2 ⟨j, hj, h3⟩)
        · have h5 := (R.link_pv hi).1 (e ▸ hl)
          have h6 : S.lk x = ρ (i + 1) := by rw [e, R.lk_pv h5]
          have h7 : j = i + 1 := R.uniq h hj h5 h3 (h6 ▸ mem_tri_self)
          subst h7
          exact (C.F_succ M hj hiI).symm

end Cut
end Reg
end VertexGuards
