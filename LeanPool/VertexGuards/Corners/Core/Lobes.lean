/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.Windows

/-! # Taking out a fan: groups, components, and links

The inequalities of equation (5.1) in the proof of Proposition 5.3, and
those of equation (5.3) in the proof of Proposition 5.6. There are not
more groups than components, and every component has at least two links to the triangles that are
taken out. Together with the lower bound for the number of groups, this forces equality, and the
count of `Posts` describes the components. The result is `Min.windows`. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {S : Reg D V} {r : Rule V} {d : D} {k : ℕ} {x y : D}
  {z : V} {m : ℕ} {ρ : ℕ → D} {I : Finset ℕ} {t : Finset D} {i j l : ℕ}

open Classical in
/-- everything that belongs to the group `g`: triangles outside the fan, and triangles of the fan
behind which `g` lies -/
def win (S : Reg D V) (m : ℕ) (ρ : ℕ → D) (I : Finset ℕ) (t : Finset D)
    (g : Quot (S.Nb (S.rest m ρ t ∪ S.wsh m ρ))) : Finset D :=
  (S.wind ρ I t).filter fun x => (x ∈ S.rest m ρ t ∧ S.cls _ (S.org x) = g) ∨
    ∃ i < m, i ∉ I ∧ S.F m ρ t i = g ∧ x ∈ S.tri (ρ i)

/-- For a post `a` and a neighboring place `b`: the side of the triangle at `b` that is glued to the
triangle at `a`. -/
def gate (S : Reg D V) (ρ : ℕ → D) (a b : ℕ) : D := if b = a + 1 then ρ b else S.pv (ρ b)

namespace Cut
variable (M : Min r S d k) (C : S.Cut z m ρ I t)
include M C

theorem mem_win {g : Quot (S.Nb (S.rest m ρ t ∪ S.wsh m ρ))} : x ∈ S.win m ρ I t g ↔
    (x ∈ S.rest m ρ t ∧ S.cls _ (S.org x) = g) ∨
      ∃ i < m, i ∉ I ∧ S.F m ρ t i = g ∧ x ∈ S.tri (ρ i) := by
  simp only [win, mem_filter, and_iff_right_iff_imp]
  rintro (h1 | ⟨i, hi, hiI, _, h1⟩)
  · exact C.rest_wind h1.1
  · exact C.place_wind M hi hiI h1

theorem closed_lobe : (S.res (S.wind ρ I t)).Closed (S.lobe ρ I t x) :=
  (M.glued.res (C.tset_wind M)).cmp_closed

theorem tset_lobe : S.TSet (S.lobe ρ I t x) :=
  TSet.of_res (C.tset_wind M).1 (C.closed_lobe M).1

omit C M in
theorem lobe_sub : S.lobe ρ I t x ⊆ S.wind ρ I t := cmp_sub

omit C M in
theorem lobe_self (hx : x ∈ S.wind ρ I t) : x ∈ S.lobe ρ I t x := mem_cmp_self hx

theorem lobe_eq (hx : x ∈ S.wind ρ I t) (hy : y ∈ S.lobe ρ I t x) :
    S.lobe ρ I t y = S.lobe ρ I t x := (M.glued.res (C.tset_wind M)).cmp_eq hx hy

theorem lobe_link (hy : y ∈ S.lobe ρ I t x) (hl : S.Link y) (hw : S.lk y ∈ S.wind ρ I t) :
    S.lk y ∈ S.lobe ρ I t x :=
  (C.closed_lobe M).2 y hy ((link_res (C.tset_wind M).1).2 ⟨lobe_sub hy, hl, hw⟩)

theorem rho_wind (hi : i < m) (hiI : i ∉ I) : ρ i ∈ S.wind ρ I t :=
  C.place_wind M hi hiI mem_tri_self

theorem mem_lobe_iff (hx : x ∈ S.wind ρ I t) (hy : y ∈ S.wind ρ I t) :
    y ∈ S.lobe ρ I t x ↔ S.lobe ρ I t y = S.lobe ρ I t x :=
  ⟨C.lobe_eq M hx, fun e => e ▸ lobe_self hy⟩

theorem lobe_win {g : Quot (S.Nb (S.rest m ρ t ∪ S.wsh m ρ))} (hx : x ∈ S.win m ρ I t g) :
    S.lobe ρ I t x ⊆ S.win m ρ I t g :=
  (C.closed_win M g _ fun _ => C.mem_win M).cmp_sub hx

theorem F_win (hi : i < m) (hiI : i ∉ I) : ρ i ∈ S.win m ρ I t (S.F m ρ t i) :=
  (C.mem_win M).2 (Or.inr ⟨i, hi, hiI, rfl, mem_tri_self⟩)

theorem F_eq {g : Quot (S.Nb (S.rest m ρ t ∪ S.wsh m ρ))} (hi : i < m)
    (h1 : ρ i ∈ S.win m ρ I t g) : S.F m ρ t i = g := by
  rcases (C.mem_win M).1 h1 with h2 | ⟨j, hj, _, h2, h3⟩
  · exact ((mem_rest.1 h2.1).2.1 (Reg.mem_band.2 ⟨i, hi, mem_tri_self⟩)).elim
  · rwa [(C.row.run M).uniq M.glued hi hj mem_tri_self h3]

/-- two neighbors in the fan that are not taken out are in one component -/
theorem lobe_succ (hi : i + 1 < m) (h1 : i ∉ I) (h2 : i + 1 ∉ I) :
    S.lobe ρ I t (ρ i) = S.lobe ρ I t (ρ (i + 1)) := by
  have h3 := C.rho_wind M (by omega : i < m) h1
  have h4 := C.rho_wind M hi h2
  refine ((C.mem_lobe_iff M h3 h4).1 ?_).symm
  have R := C.row.run M
  rw [← R.lk_pv hi] at h4 ⊢
  exact C.lobe_link M ((C.tset_lobe M).pv_mem (lobe_self h3)) (R.step i hi).1 h4

/-- **Every group lies behind a triangle of the fan that is not taken out.** -/
theorem group_place {g : Quot (S.Nb (S.rest m ρ t ∪ S.wsh m ρ))}
    (hg : ∃ x ∈ S.rest m ρ t ∪ S.wsh m ρ, S.cls _ (S.org x) = g) :
    ∃ i < m, i ∉ I ∧ S.F m ρ t i = g := by
  classical
  have h := M.glued
  have R := C.row.run M
  obtain ⟨x, hx, hxg⟩ := hg
  rcases mem_union.1 hx with hx | hx
  · set B := (S.rest m ρ t).filter fun x => S.cls (S.rest m ρ t ∪ S.wsh m ρ) (S.org x) = g with hB
    have hY : S.TSet (S.rest m ρ t) := TSet.compl h (C.tsetK M)
    have h1 : S.TSet B := by
      refine ⟨(filter_subset _ _).trans hY.1, fun y hy => ?_⟩
      obtain ⟨h1, h2⟩ := mem_filter.1 hy
      refine mem_filter.2 ⟨hY.2 y h1, ?_⟩
      rw [← h2]
      exact cls_side (mem_union_left _ h1)
    have h2 : B ≠ S.A := by
      intro e
      have h3 : ρ 0 ∈ B := e ▸ C.row.memA C.row.pos
      exact (mem_rest.1 (mem_filter.1 h3).1).2.1 (Reg.mem_band.2 ⟨0, C.row.pos, mem_tri_self⟩)
    have h3 := M.two_exits h1 ⟨x, mem_filter.2 ⟨hx, hxg⟩⟩ h2
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (show 1 < (S.exits B).card by omega)
    have h4 : ∃ y ∈ S.exits B, S.lk y ∉ t := by
      by_contra hc
      push Not at hc
      have ha' := mem_exits.1 ha
      have hb' := mem_exits.1 hb
      have a1 := mem_rest.1 (mem_filter.1 ha'.1).1
      have b1 := mem_rest.1 (mem_filter.1 hb'.1).1
      refine hab (C.one a b ha'.2.1 hb'.2.1 (hc a ha) (hc b hb) ?_ ?_)
      · rw [mem_union]; tauto
      · rw [mem_union]; tauto
    obtain ⟨y, hy, hyt⟩ := h4
    obtain ⟨h5, h6, h7⟩ := mem_exits.1 hy
    obtain ⟨h8, h9⟩ := mem_filter.1 h5
    have h10 : S.cls (S.rest m ρ t ∪ S.wsh m ρ) (S.org (S.lk y)) = g := by
      rw [h.org_lk h6, ← h9]
      exact cls_side (mem_union_left _ h8)
    have h11 : S.lk y ∈ S.band m ρ := by
      by_contra hc
      exact h7 (mem_filter.2 ⟨mem_rest.2 ⟨h6.2.1, hc, hyt⟩, h10⟩)
    obtain ⟨i, hi, h12⟩ := Reg.mem_band.1 h11
    have h13 : S.lk y = S.nx (ρ i) := R.eq_nx h hi h12 (h6.symm h)
      (by rw [h.lk2 y h6.1]; exact (mem_rest.1 h8).2.1)
    refine ⟨i, hi, fun hiI => ?_, ?_⟩
    · have h14 := (C.inn i hiI).2 (h13 ▸ h6.symm h)
      rw [← h13, h.lk2 y h6.1] at h14
      exact (mem_rest.1 h8).2.2 h14
    · rw [F, ← h13]
      exact h10
  · obtain ⟨i, hi, h1, _⟩ := mem_wsh.1 hx
    refine ⟨i, hi, fun hiI => (C.inn i hiI).1 (h1 ▸ hx), ?_⟩
    rw [F, ← h1]
    exact hxg

/-- **The links that leave a component** lead to `t` or end at `z` and lead to a triangle at a place
in `I`. -/
theorem lobe_exit (_hx : x ∈ S.wind ρ I t) (hy : y ∈ S.exits (S.lobe ρ I t x)) :
    S.lk y ∈ t ∨ ∃ a b, (a, b) ∈ brd m I ∧ y = S.gate ρ a b ∧ ρ b ∈ S.lobe ρ I t x := by
  have h := M.glued
  have R := C.row.run M
  obtain ⟨h1, h2, h3⟩ := mem_exits.1 hy
  have hyN := lobe_sub h1
  by_cases c : S.lk y ∈ t
  · exact Or.inl c
  refine Or.inr ?_
  have h4 : ∃ a ∈ I, S.lk y ∈ S.tri (ρ a) := by
    by_contra hc
    push Not at hc
    exact h3 (C.lobe_link M h1 h2 (mem_wind.2 ⟨h2.2.1, hc, c⟩))
  obtain ⟨a, haI, h5⟩ := h4
  have ha := C.sub a haI
  have hls := h2.symm h
  have hlk : S.lk (S.lk y) = y := h.lk2 y h2.1
  rcases mem_tri.1 h5 with e | e | e
  · have h6 := (R.link_iff h ha).1 (e ▸ hls)
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have h7 : y = S.pv (ρ b) := by rw [← hlk, e, R.lk_succ h ha]
    have h8 : b ∉ I := fun hb => (mem_wind.1 hyN).2.1 b hb (h7 ▸ pv_mem_tri)
    refine ⟨b + 1, b, mem_brd.2 ⟨haI, by omega, h8, Or.inr rfl⟩, ?_, ?_⟩
    · rw [gate, ite_eq_right (by omega), h7]
    · rw [← h.nx_pv (C.row.memA (by omega : b < m)), ← h7]
      exact (C.tset_lobe M).2 y h1
  · exfalso
    have h6 := (C.inn a haI).2 (e ▸ hls)
    rw [← e, hlk] at h6
    exact (mem_wind.1 hyN).2.2 h6
  · have h6 := (R.link_pv ha).1 (e ▸ hls)
    have h7 : y = ρ (a + 1) := by rw [← hlk, e, R.lk_pv h6]
    have h8 : a + 1 ∉ I := fun hb => (mem_wind.1 hyN).2.1 _ hb (h7 ▸ mem_tri_self)
    refine ⟨a, a + 1, mem_brd.2 ⟨haI, h6, h8, Or.inl rfl⟩, ?_, h7 ▸ h1⟩
    rw [gate, ite_eq_left rfl, h7]

end Cut

/-- **What the count gives.** `lobe (ρ (i + 1))` is the component that contains the interval between
the post `i` and the next post `j`, going round. For `j ≤ i` it contains the first and the last
interval. -/
structure Windows (S : Reg D V) (m : ℕ) (ρ : ℕ → D) (I : Finset ℕ) (t : Finset D) : Prop where
  /-- every loaded wall opposite `z` has one demand, and there are no other demands in the fan -/
  wish : ∀ x ∈ S.band m ρ, S.dm x = if x ∈ S.wsh m ρ then 1 else 0
  nb : ∀ i ∈ I, 0 < i ∧ i + 1 < m ∧ i + 1 ∉ I ∧ i - 1 ∉ I
  place : ∀ i j l, Nxt I i j → l < m → l ∉ I → (ρ l ∈ S.lobe ρ I t (ρ (i + 1)) ↔ InW i j l)
  same : ∀ i j, Nxt I i j → S.lobe ρ I t (ρ (i + 1)) = S.lobe ρ I t (ρ (j - 1))
  ex : ∀ i j, Nxt I i j → ∀ x ∈ S.exits (S.lobe ρ I t (ρ (i + 1))),
    S.lk x ∈ t ∨ x = ρ (i + 1) ∨ x = S.pv (ρ (j - 1))
  inj : ∀ i ∈ I, ∀ j ∈ I, S.lobe ρ I t (ρ (i + 1)) = S.lobe ρ I t (ρ (j + 1)) → i = j
  all : ∀ x ∈ S.wind ρ I t, ∃ i ∈ I, x ∈ S.lobe ρ I t (ρ (i + 1))
  /-- the component is exactly what belongs to its group -/
  win : ∀ i ∈ I, S.lobe ρ I t (ρ (i + 1)) = S.win m ρ I t (S.F m ρ t (i + 1))
  group : ∀ i ∈ I, S.clv (S.rest m ρ t) (S.wsh m ρ) (S.F m ρ t (i + 1)) % 18 = 12

/-! `Min.windows`: if `z` completes good sets of the groups to a good set of `S` (`close`), if the
weights are those of the two propositions (`val`), and if every component has at least two links at
`z` to the triangles at the places `I` (`two`), then the components are as described in `Windows`.
-/

theorem Min.windows (M : Min r S d k) (C : S.Cut z m ρ I t)
    (close : ∀ (T : Reg D V) (G : Finset V), Reach r d S T → Same (S.band m ρ ∪ t) S T →
      (∀ x ∈ S.rest m ρ t, (S.res (S.rest m ρ t)).Leaf x → Same (S.tri x) S T) → z ∈ G →
      (∀ q ∈ S.wsh m ρ, S.org q ∈ G ∨ S.dst q ∈ G) →
      (∀ x ∈ S.rest m ρ t, (T.res (S.rest m ρ t)).Fed G x) →
      (d ∈ S.rest m ρ t → T.Hit G d) → T.Good G d)
    (val : (S.res (S.rest m ρ t)).val6 + 6 * (I.card + (S.wsh m ρ).card + 1) +
      6 * (∑ x ∈ S.band m ρ, S.dm x) = 18 * k + 6)
    (two : ∀ x ∈ S.wind ρ I t,
      2 ≤ ((brd m I).filter fun p => ρ p.2 ∈ S.lobe ρ I t x).card) :
    S.Windows m ρ I t := by
  classical
  -- the demands in the fan
  have q1 : ∑ x ∈ S.band m ρ, (if x ∈ S.wsh m ρ then 1 else 0) = (S.wsh m ρ).card := by
    rw [← card_filter]
    congr 1
    ext x
    rw [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Reg.wsh_band h, h⟩⟩
  have q2 : ∀ x ∈ S.band m ρ, (if x ∈ S.wsh m ρ then 1 else 0) ≤ S.dm x := by
    intro x _
    split_ifs with h
    · obtain ⟨_, _, _, _, h1⟩ := Reg.mem_wsh.1 h
      exact h1
    · exact Nat.zero_le _
  have q3 := sum_le_sum q2
  rw [q1] at q3
  -- the number of groups
  have s1 := M.step (K := S.band m ρ ∪ t) (Q := S.wsh m ρ)
    (n := I.card + ((∑ x ∈ S.band m ρ, S.dm x) - (S.wsh m ρ).card)) z (C.tsetK M) C.neK
    (fun q hq => ⟨mem_union_left _ (Reg.wsh_band hq), by
      obtain ⟨_, _, _, h, _⟩ := Reg.mem_wsh.1 hq
      exact h⟩)
    close
    (by
      change (S.res (S.rest m ρ t)).val6 + _ + _ ≤ _
      omega)
  change _ ≤ (S.clss (S.rest m ρ t ∪ S.wsh m ρ)).card ∧
    ((S.clss (S.rest m ρ t ∪ S.wsh m ρ)).card ≤ _ → _ ∧
      ∀ g ∈ S.clss (S.rest m ρ t ∪ S.wsh m ρ),
        S.clv (S.rest m ρ t) (S.wsh m ρ) g % 18 = 12) at s1
  obtain ⟨s1, s2⟩ := s1
  -- groups and components
  have hP : ∀ i, i ∈ range m \ I ↔ i < m ∧ i ∉ I := fun i => by rw [mem_sdiff, mem_range]
  have c1 : (S.clss (S.rest m ρ t ∪ S.wsh m ρ)).card ≤
      ((range m \ I).image (S.F m ρ t)).card := by
    refine card_le_card fun g hg => ?_
    obtain ⟨i, h2, h3, h4⟩ := C.group_place M (mem_clss.1 hg)
    exact mem_image.2 ⟨i, (hP i).2 ⟨h2, h3⟩, h4⟩
  obtain ⟨c2, c3⟩ := factor_card (P := range m \ I) (cl := fun i => S.lobe ρ I t (ρ i))
    (F := S.F m ρ t) (by
      intro i hi j hj e
      obtain ⟨hi, hiI⟩ := (hP i).1 hi
      obtain ⟨hj, hjI⟩ := (hP j).1 hj
      refine C.F_eq M hi (C.lobe_win M (C.F_win M hj hjI) ?_)
      have e : S.lobe ρ I t (ρ i) = S.lobe ρ I t (ρ j) := e
      exact e ▸ Reg.Cut.lobe_self (C.rho_wind M hi hiI))
  -- the counting
  have adj : ∀ i, i ∉ I → i + 1 ∉ I → i + 1 < m →
      S.lobe ρ I t (ρ i) = S.lobe ρ I t (ρ (i + 1)) := fun i h1 h2 h3 => C.lobe_succ M h3 h1 h2
  obtain ⟨p1, p2, p3, p4⟩ := posts (m := m) (I := I) (fun i => S.lobe ρ I t (ρ i)) adj
    (by
      intro i hi hiI
      have h1 := C.rho_wind M hi hiI
      refine (two _ h1).trans (card_le_card fun p hp => ?_)
      obtain ⟨h2, h3⟩ := mem_filter.1 hp
      obtain ⟨_, h4, h5, _⟩ := mem_brd.1 (show (p.1, p.2) ∈ brd m I from h2)
      exact mem_filter.2 ⟨h2, (C.mem_lobe_iff M h1 (C.rho_wind M h4 h5)).1 h3⟩)
    (by omega)
  have q4 : ∑ x ∈ S.band m ρ, S.dm x = (S.wsh m ρ).card := by omega
  have c4 := c3 (by omega)
  obtain ⟨_, s3⟩ := s2 (by omega)
  have hsucc : ∀ i ∈ I, i + 1 < m ∧ i + 1 ∉ I := fun i hi => ⟨(p2 i hi).2.1, (p2 i hi).2.2.1⟩
  have hwin : ∀ i ∈ I, ρ (i + 1) ∈ S.wind ρ I t := fun i hi =>
    C.rho_wind M (hsucc i hi).1 (hsucc i hi).2
  have hall : ∀ x ∈ S.wind ρ I t, ∃ i ∈ I, x ∈ S.lobe ρ I t (ρ (i + 1)) := by
    intro x hx
    have h1 := two x hx
    obtain ⟨p, hp⟩ := card_pos.1 (lt_of_lt_of_le Nat.two_pos h1)
    obtain ⟨h2, h3⟩ := mem_filter.1 hp
    obtain ⟨_, h4, h5, _⟩ := mem_brd.1 (show (p.1, p.2) ∈ brd m I from h2)
    obtain ⟨i, hi, h6⟩ := p4 p.2 h4 h5
    have h6 : S.lobe ρ I t (ρ p.2) = S.lobe ρ I t (ρ (i + 1)) := h6
    exact ⟨i, hi, h6 ▸ (C.lobe_eq M hx h3).symm ▸ Reg.Cut.lobe_self hx⟩
  refine ⟨fun x hx => ?_, p2, fun i j l hn hl hlI => ?_, fun i j hn => (p3 i j hn).1,
    fun i j hn x hx => ?_, fun i hi j hj e => posts_inj (cl := fun i => S.lobe ρ I t (ρ i)) p2 p3
      hi hj e, hall, fun i hi => ?_,
    fun i hi => s3 _ (Reg.mem_clss.2 ?_)⟩
  · exact ((sum_eq_sum_iff_of_le q2).1 (q1.trans q4.symm) x hx).symm
  · rw [C.mem_lobe_iff M (hwin i hn.1) (C.rho_wind M hl hlI)]
    exact posts_window adj p2 p3 hn hl hlI
  · rcases C.lobe_exit M (hwin i hn.1) hx with h1 | ⟨a, b, h1, h2, h3⟩
    · exact Or.inl h1
    · refine Or.inr ?_
      have h4 := mem_brd.1 h1
      have h5 := (p3 i j hn).2 a b h1
        ((C.mem_lobe_iff M (hwin i hn.1) (C.rho_wind M h4.2.1 h4.2.2.1)).1 h3)
      have h6 := p2 j hn.2.1
      rw [Prod.mk.injEq, Prod.mk.injEq] at h5
      rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (by rw [h2, Reg.gate, ite_eq_left rfl])
      · exact Or.inr (by rw [h2, Reg.gate, ite_eq_right (by omega)])
  · have h0 := hsucc i hi
    refine Subset.antisymm (C.lobe_win M (C.F_win M h0.1 h0.2)) fun x hx => ?_
    rcases (C.mem_win M).1 hx with ⟨h1, h2⟩ | ⟨l, hl, hlI, h1, h2⟩
    · obtain ⟨a, ha, h3⟩ := hall x (C.rest_wind h1)
      have h4 := hsucc a ha
      rcases (C.mem_win M).1 (C.lobe_win M (C.F_win M h4.1 h4.2) h3) with h5 | ⟨l, hl, _, _, h5⟩
      · have h6 := c4 (a + 1) ((hP _).2 h4) (i + 1) ((hP _).2 h0) (h5.2.symm.trans h2)
        have h6 : S.lobe ρ I t (ρ (a + 1)) = S.lobe ρ I t (ρ (i + 1)) := h6
        exact h6 ▸ h3
      · exact ((Reg.mem_rest.1 h1).2.1 (Reg.mem_band.2 ⟨l, hl, h5⟩)).elim
    · have h6 := c4 l ((hP _).2 ⟨hl, hlI⟩) (i + 1) ((hP _).2 h0) h1
      have h6 : S.lobe ρ I t (ρ l) = S.lobe ρ I t (ρ (i + 1)) := h6
      rw [← h6]
      exact (C.tset_lobe M).tri_sub (Reg.Cut.lobe_self (C.rho_wind M hl hlI)) h2
  · have h0 := hsucc i hi
    rcases C.out (i + 1) h0.1 h0.2 with h1 | h1
    · exact ⟨_, mem_union_right _ h1, rfl⟩
    · refine ⟨_, mem_union_left _ (C.lk_rest M h0.1 h1.1 h0.2), ?_⟩
      rw [M.glued.org_lk h1.1]
      exact C.F_dst M h0.1 h0.2

end Reg
end VertexGuards
