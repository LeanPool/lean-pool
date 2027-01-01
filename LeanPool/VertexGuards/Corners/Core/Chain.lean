/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.PieceA
public import LeanPool.VertexGuards.Corners.Core.Values

/-! # The plain triangles with a common apex

`S` is a smallest counterexample, `z` a vertex. The file proves Proposition 5.3,
Corollary 5.4, and Lemma 5.5.

* `Min.one_wish`, `Min.wish_end`: at most one loaded wall ends at `z`, and if one does, then `z` is
  the apex of no plain triangle.
* `Min.chain`, `Min.chain_exits`: take the plain triangles with apex `z` out. As many components are
  left, and each has exactly two links to them, both at `z`.
* `Min.chain_val`: their weights modulo 3.
* `Min.one_line`: the walls opposite `z` lie on one boundary curve.

`v0 z` is the number of plain triangles with apex `z`. The paper calls `z` a hub if there are at
least two; most statements here also hold for one. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {S T : Reg D V} {r : Rule V} {d c : D} {k : ℕ} {x y : D}
  {z : V} {m : ℕ} {ρ : ℕ → D} {I : Finset ℕ} {t K : Finset D} {i j l : ℕ} {G : Finset V}

/-! ## Putting good sets together -/

theorem Same.three (h : Same K S T) (hK : S.TSet K) (hx : x ∈ K) :
    T.nx x = S.nx x ∧ T.pv x = S.pv x ∧ T.tri x = S.tri x :=
  ⟨h.nx x hx, h.pv hK.2 hx, h.tri hK.2 hx⟩

theorem Same.hit (h : Same K S T) (hK : S.TSet K) (hx : x ∈ K) (hG : S.Hit G x) : T.Hit G x := by
  obtain ⟨y, hy, hyG⟩ := hG
  refine ⟨y, (h.tri hK.2 hx).symm ▸ hy, ?_⟩
  rwa [h.org y (hK.tri_sub hx hy)]

theorem Min.good_lift (M : Min r S d k) (hK : S.TSet K) (hr : Reach r d S T) (hs : Same K S T)
    (h1 : ∀ x ∈ K, T.Fed G x) (h2 : ∀ x ∈ S.A \ K, (T.res (S.A \ K)).Fed G x)
    (hd : T.Hit G d) : T.Good G d := by
  have hT := (M.reach hr).glued
  have hA := hr.frame.1
  refine ⟨hd, fun x hx => ?_⟩
  by_cases hc : x ∈ K
  · exact h1 x hc
  · have h3 : T.TSet (S.A \ K) := hA ▸ Reg.TSet.compl hT (hs.tset hK hA)
    have h4 : x ∈ S.A \ K := mem_sdiff.2 ⟨hA ▸ hx, hc⟩
    exact Reg.Fed.lift hT h3.1 h4 (h2 x h4)

/-- a set that contains `z` hits the whole fan of `z` and satisfies the demands there, if it
satisfies those on the walls opposite `z` -/
theorem Row.fed (M : Min r S d k) (R : S.Row z m ρ) (hr : Reach r d S T) (hK : S.TSet K)
    (hs : Same K S T) (hsub : S.band m ρ ⊆ K) (hz : z ∈ G)
    (hq : ∀ q ∈ S.wsh m ρ, S.org q ∈ G ∨ S.dst q ∈ G)
    (hx : x ∈ S.band m ρ) :
    T.Hit G x ∧ T.Fed G x := by
  have h := M.glued
  obtain ⟨i, hi, hxi⟩ := Reg.mem_band.1 hx
  have h1 : S.Hit G x := ⟨ρ i, h.mem_tri_symm (R.memA hi) hxi, by rwa [R.org_eq hi]⟩
  have h2 : T.Hit G x := hs.hit hK (hsub hx) h1
  obtain ⟨_, _, h3, h4⟩ := hr.frame
  refine ⟨h2, Or.inl h2, fun _ => h2, fun h5 => ?_, fun h5 => ?_⟩
  · have e1 : T.org x = S.org x := hs.org x (hsub hx)
    have e2 : T.dst x = S.dst x := by
      change T.org (T.nx x) = S.org (S.nx x)
      rw [hs.nx x (hsub hx), hs.org _ (hK.2 x (hsub hx))]
    rw [e1, e2]
    rw [h3] at h5
    rcases mem_tri.1 hxi with e | e | e
    · exact Or.inl (by rwa [e, R.org_eq hi])
    · refine hq x (mem_wsh.2 ⟨i, hi, e, ⟨h.tri_sub (R.memA hi) hxi, h.dmW x ?_ h5⟩, h5⟩)
      exact h.tri_sub (R.memA hi) hxi
    · exact Or.inr (by rwa [e, h.dst_pv (R.memA hi), R.org_eq hi])
  · rw [h4, M.no_am x (h.tri_sub (R.memA hi) hxi)] at h5
    exact (Nat.lt_irrefl 0 h5).elim

/-! ## The plain triangles with apex `z` -/

open Classical in
/-- the places of the plain triangles with apex `z`: the side opposite `z` is a wall without demand
-/
def pst (S : Reg D V) (m : ℕ) (ρ : ℕ → D) : Finset ℕ :=
  (range m).filter fun i => S.Post (S.nx (ρ i))

theorem mem_pst : i ∈ S.pst m ρ ↔ i < m ∧ S.Post (S.nx (ρ i)) := by
  simp only [pst, mem_filter, mem_range]

theorem Row.v0_eq (R : S.Row z m ρ) : S.v0 z = (S.pst m ρ).card := by
  classical
  have e : ((S.outs z).filter fun x => S.Post (S.nx x)) = (S.pst m ρ).image ρ := by
    ext x
    rw [mem_filter, mem_image, mem_outs]
    constructor
    · rintro ⟨h1, h3⟩
      obtain ⟨i, hi, e⟩ := (R.mem x).1 h1
      exact ⟨i, mem_pst.2 ⟨hi, e ▸ h3⟩, e⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨h1, h2⟩ := mem_pst.1 hi
      exact ⟨⟨R.memA h1, R.org_eq h1⟩, h2⟩
  have e2 : S.v0 z = ((S.outs z).filter fun x => S.Post (S.nx x)).card := by
    unfold v0
    congr!
  rw [e2, e, card_image_of_injOn]
  intro i hi j hj e
  exact R.index_inj (mem_pst.1 (mem_coe.1 hi)).1 (mem_pst.1 (mem_coe.1 hj)).1 e

/-- the first of the two situations of `Cut`: only the fan of `z` is taken out -/
theorem Row.cut (M : Min r S d k) (R : S.Row z m ρ) : S.Cut z m ρ (S.pst m ρ) ∅ where
  row := R
  sub := fun _ hi => (mem_pst.1 hi).1
  ts := ⟨empty_subset _, fun _ hx => (notMem_empty _ hx).elim⟩
  dis := fun _ hx => (notMem_empty _ hx).elim
  out := fun i hi hiI => by
    by_cases hl : S.Link (S.nx (ρ i))
    · exact Or.inr ⟨hl, notMem_empty _⟩
    · refine Or.inl (mem_wsh.2 ⟨i, hi, rfl, ?_⟩)
      have hA := M.glued.nxA _ (R.memA hi)
      exact ⟨⟨hA, hl⟩, Nat.pos_of_ne_zero fun h0 => hiI (mem_pst.2 ⟨hi, ⟨hA, hl⟩, h0⟩)⟩
  inn := fun i hi => by
    obtain ⟨_, h1, h2⟩ := mem_pst.1 hi
    refine ⟨fun hc => ?_, fun hl => (h1.2 hl).elim⟩
    obtain ⟨_, _, _, _, h3⟩ := mem_wsh.1 hc
    omega
  one := fun _ _ _ _ hx => (notMem_empty _ hx).elim

/-- a wall opposite `z` has no demand or is loaded -/
theorem Row.wall_count (M : Min r S d k) (R : S.Row z m ρ) :
    ((range m).filter fun i => ¬ S.Link (S.nx (ρ i))).card =
      (S.pst m ρ).card + (S.wsh m ρ).card := by
  classical
  have h := M.glued
  have e1 : (S.wsh m ρ).card = ((range m).filter fun i =>
      S.Wall (S.nx (ρ i)) ∧ 0 < S.dm (S.nx (ρ i))).card := by
    refine card_image_of_injOn fun i hi j hj e => ?_
    have hi := mem_range.1 (mem_filter.1 (mem_coe.1 hi)).1
    have hj := mem_range.1 (mem_filter.1 (mem_coe.1 hj)).1
    have e : S.nx (ρ i) = S.nx (ρ j) := e
    exact R.index_inj hi hj (h.nx_inj (R.memA hi) (R.memA hj) e)
  rw [e1, ← card_union_of_disjoint]
  · congr 1
    ext i
    simp only [mem_filter, mem_union, mem_pst, mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      have hA := h.nxA _ (R.memA h1)
      rcases Nat.eq_zero_or_pos (S.dm (S.nx (ρ i))) with h0 | h0
      · exact Or.inl ⟨h1, ⟨hA, h2⟩, h0⟩
      · exact Or.inr ⟨h1, ⟨hA, h2⟩, h0⟩
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2.2⟩
  · refine disjoint_left.2 fun i h1 h2 => ?_
    have h3 := (mem_pst.1 h1).2.2
    have h4 := (mem_filter.1 h2).2.2
    omega

/-- the weight of the rest when the fan of `z` is taken out; the first step in the proof of
Lemma 5.1 -/
theorem Row.value_pst (M : Min r S d k) (R : S.Row z m ρ) :
    (S.res (S.rest m ρ ∅)).val6 + 6 * ((S.pst m ρ).card + (S.wsh m ρ).card + 1) +
      6 * (∑ x ∈ S.band m ρ, S.dm x) + 12 * (∑ x ∈ S.band m ρ, S.am x) = 18 * k + 6 := by
  have h1 := (R.run M).value M.glued fun i hi hl => R.opp_band M hi hl
  rw [R.wall_count M, M.val] at h1
  rw [rest, union_empty]
  exact h1

/-- the sides opposite `z` follow one another -/
theorem Row.dst_nx (M : Min r S d k) (R : S.Row z m ρ) (hi : i + 1 < m) :
    S.dst (S.nx (ρ i)) = S.org (S.nx (ρ (i + 1))) := by
  change S.org (S.pv (ρ i)) = S.dst (ρ (i + 1))
  rw [← (R.run M).lk_pv hi, M.glued.dst_lk (R.step i hi).1]

/-- **There are at most as many groups as places in `I`, and one more.** -/
theorem Cut.groups_le (M : Min r S d k) (C : S.Cut z m ρ I t) :
    (S.clss (S.rest m ρ t ∪ S.wsh m ρ)).card ≤ I.card + 1 := by
  classical
  set E := S.rest m ρ t ∪ S.wsh m ρ with hE
  have hU : ∀ i < m, S.F m ρ t i ∈ insert (S.F m ρ t 0)
        (I.image fun i => S.cls E (S.dst (S.nx (ρ i)))) ∧
      S.cls E (S.dst (S.nx (ρ i))) ∈ insert (S.F m ρ t 0)
        (I.image fun i => S.cls E (S.dst (S.nx (ρ i)))) := by
    intro i
    have h1 : ∀ i < m, S.F m ρ t i ∈ insert (S.F m ρ t 0)
          (I.image fun i => S.cls E (S.dst (S.nx (ρ i)))) →
        S.cls E (S.dst (S.nx (ρ i))) ∈ insert (S.F m ρ t 0)
          (I.image fun i => S.cls E (S.dst (S.nx (ρ i)))) := by
      intro i hi h2
      by_cases hiI : i ∈ I
      · exact mem_insert_of_mem (mem_image.2 ⟨i, hiI, rfl⟩)
      · rwa [C.F_dst M hi hiI]
    induction i with
    | zero => exact fun hi => ⟨mem_insert_self _ _, h1 0 hi (mem_insert_self _ _)⟩
    | succ i ih =>
      intro hi
      have h2 := (ih (by omega)).2
      rw [C.row.dst_nx M hi] at h2
      exact ⟨h2, h1 _ hi h2⟩
  refine (card_le_card (t := insert (S.F m ρ t 0)
    (I.image fun i => S.cls E (S.dst (S.nx (ρ i))))) fun g hg => ?_).trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1))
  obtain ⟨i, hi, _, h2⟩ := C.group_place M (mem_clss.1 hg)
  exact h2 ▸ (hU i hi).1

/-- the assumption `close` of `Min.step` holds when only the fan of `z` is taken out -/
theorem Row.close (M : Min r S d k) (R : S.Row z m ρ) (T : Reg D V) (G : Finset V)
    (h1 : Reach r d S T) (h2 : Same (S.band m ρ ∪ ∅) S T) (h4 : z ∈ G)
    (h6 : ∀ q ∈ S.wsh m ρ, S.org q ∈ G ∨ S.dst q ∈ G)
    (h7 : ∀ x ∈ S.rest m ρ ∅, (T.res (S.rest m ρ ∅)).Fed G x)
    (h8 : d ∈ S.rest m ρ ∅ → T.Hit G d) : T.Good G d := by
  have hK := (R.cut M).tsetK M
  have h9 : ∀ y ∈ S.band m ρ ∪ ∅, T.Hit G y ∧ T.Fed G y := fun y hy =>
    R.fed M h1 hK h2 subset_union_left h4 h6 (by simpa using hy)
  refine M.good_lift hK h1 h2 (fun y hy => (h9 y hy).2) h7 ?_
  by_cases hd : d ∈ S.band m ρ ∪ ∅
  · exact (h9 d hd).1
  · exact h8 (mem_sdiff.2 ⟨M.hd, hd⟩)

theorem Row.am_zero (M : Min r S d k) (R : S.Row z m ρ) : ∑ x ∈ S.band m ρ, S.am x = 0 :=
  sum_eq_zero fun x hx => M.no_am x (((R.run M).tset M.glued).1 hx)

/-- at most one demand in the fan is not on a side opposite `z` -/
theorem Min.wishes (M : Min r S d k) (R : S.Row z m ρ) :
    ∑ x ∈ S.band m ρ, S.dm x ≤ (S.wsh m ρ).card + 1 := by
  have C := R.cut M
  have a3 := R.value_pst M
  rw [R.am_zero M] at a3
  by_contra hc
  have s1 := (M.step (K := S.band m ρ ∪ ∅) (Q := S.wsh m ρ)
    (n := (S.pst m ρ).card + ((∑ x ∈ S.band m ρ, S.dm x) - (S.wsh m ρ).card)) z
    (C.tsetK M) C.neK
    (fun q hq => ⟨mem_union_left _ (Reg.wsh_band hq), by
      obtain ⟨_, _, _, h, _⟩ := Reg.mem_wsh.1 hq
      exact h⟩)
    (fun T G h1 h2 _ h4 h6 h7 h8 => R.close M T G h1 h2 h4 h6 h7 h8)
    (by
      change (S.res (S.rest m ρ ∅)).val6 + _ + _ ≤ _
      omega)).1
  have s2 := C.groups_le M
  change _ ≤ (S.clss (S.rest m ρ ∅ ∪ S.wsh m ρ)).card at s1
  omega

/-- **At most one loaded wall ends at `z`**: Proposition 5.3(a), first sentence. -/
theorem Min.one_wish (M : Min r S d k) (R : S.Row z m ρ) :
    S.dm (ρ 0) + S.dm (S.pv (ρ (m - 1))) ≤ 1 := by
  have h1 := M.wishes R
  have h2 : ρ 0 ∉ insert (S.pv (ρ (m - 1))) (S.wsh m ρ) := by
    rw [mem_insert]
    rintro (e | e)
    · refine M.ends_ne (R.memA R.pos) ?_
      have h3 : S.dst (S.pv (ρ (m - 1))) = z := by
        rw [M.glued.dst_pv (R.memA (by have := R.pos; omega)), R.org_eq (by have := R.pos; omega)]
      rw [R.org_eq R.pos, e, h3]
    · exact R.rho_not_wsh M R.pos e
  have h3 := R.pos
  have h4 : S.pv (ρ (m - 1)) ∉ S.wsh m ρ := R.pv_not_wsh M (by omega)
  have h5 : insert (ρ 0) (insert (S.pv (ρ (m - 1))) (S.wsh m ρ)) ⊆ S.band m ρ := by
    refine insert_subset (Reg.mem_band.2 ⟨0, h3, Reg.mem_tri_self⟩) (insert_subset
      (Reg.mem_band.2 ⟨m - 1, by omega, Reg.pv_mem_tri⟩) fun x hx => Reg.wsh_band hx)
  have h6 := sum_le_sum_of_subset (f := S.dm) h5
  rw [sum_insert h2, sum_insert h4] at h6
  have h7 : ∑ _x ∈ S.wsh m ρ, 1 ≤ ∑ x ∈ S.wsh m ρ, S.dm x := sum_le_sum fun y hy => by
    obtain ⟨_, _, _, _, h⟩ := Reg.mem_wsh.1 hy
    exact h
  rw [← card_eq_sum_ones] at h7
  omega

/-- **Proposition 5.3(b).** Let `z` be the apex of a plain triangle, and take all plain
triangles with apex `z` out. The components of the rest are as described in `Windows`. -/
theorem Min.chain (M : Min r S d k) (R : S.Row z m ρ) (hv : 1 ≤ S.v0 z) :
    S.Windows m ρ (S.pst m ρ) ∅ := by
  classical
  have C := R.cut M
  refine M.windows C (fun T G h1 h2 _ h4 h6 h7 h8 => R.close M T G h1 h2 h4 h6 h7 h8) ?_ ?_
  · have a3 := R.value_pst M
    rwa [R.am_zero M, Nat.mul_zero, Nat.add_zero] at a3
  · intro x hx
    rw [R.v0_eq] at hv
    obtain ⟨p, hp⟩ := card_pos.1 hv
    have h1 := M.two_exits (C.tset_lobe M (x := x)) ⟨x, Reg.Cut.lobe_self hx⟩ fun e =>
      (Reg.mem_wind.1 (Reg.Cut.lobe_sub (e.symm ▸ R.memA (C.sub p hp)))).2.1 p hp Reg.mem_tri_self
    refine h1.trans ((card_le_card (t := ((brd m (S.pst m ρ)).filter fun p =>
      ρ p.2 ∈ S.lobe ρ (S.pst m ρ) ∅ x).image fun p => S.gate ρ p.1 p.2) fun y hy => ?_).trans
      card_image_le)
    rcases C.lobe_exit M hx hy with h2 | ⟨a, b, h2, h3, h4⟩
    · exact (notMem_empty _ h2).elim
    · exact mem_image.2 ⟨(a, b), mem_filter.2 ⟨h2, h4⟩, h3.symm⟩

/-- **Proposition 5.3(a), second sentence**: if a loaded wall ends at `z`, then `z` is
the apex of no plain triangle. -/
theorem Min.wish_end (M : Min r S d k) (R : S.Row z m ρ)
    (h : S.dm (ρ 0) ≠ 0 ∨ S.dm (S.pv (ρ (m - 1))) ≠ 0) : S.v0 z = 0 := by
  by_contra hc
  have W := M.chain R (by omega)
  have h3 := R.pos
  have h1 := W.wish (ρ 0) (Reg.mem_band.2 ⟨0, h3, Reg.mem_tri_self⟩)
  have h2 := W.wish (S.pv (ρ (m - 1))) (Reg.mem_band.2 ⟨m - 1, by omega, Reg.pv_mem_tri⟩)
  rw [ite_eq_right (R.rho_not_wsh M h3)] at h1
  rw [ite_eq_right (R.pv_not_wsh M (by omega))] at h2
  omega

/-- the links from a component to the two posts beside its interval; they are different -/
theorem Windows.gates (M : Min r S d k) (C : S.Cut z m ρ I t) (W : S.Windows m ρ I t)
    (hn : Nxt I i j) :
    ρ (i + 1) ∈ S.exits (S.lobe ρ I t (ρ (i + 1))) ∧
      S.pv (ρ (j - 1)) ∈ S.exits (S.lobe ρ I t (ρ (i + 1))) ∧ ρ (i + 1) ≠ S.pv (ρ (j - 1)) := by
  have hi := W.nb i hn.1
  have hj := W.nb j hn.2.1
  have hjm := C.sub j hn.2.1
  have R := C.row.run M
  refine ⟨Reg.mem_exits.2 ⟨Reg.Cut.lobe_self (C.rho_wind M hi.2.1 hi.2.2.1),
    R.link_succ M.glued hi.2.1, W.lk_first M C hn.1⟩, Reg.mem_exits.2 ⟨?_,
    (R.link_pv (by omega)).2 (by omega), W.lk_last M C hn.2.1⟩, fun e => ?_⟩
  · rw [W.same i j hn]
    exact (C.tset_lobe M).pv_mem (Reg.Cut.lobe_self (C.rho_wind M (by omega) hj.2.2.2))
  · exact C.row.pv_ne M (show j - 1 < m by omega) (e ▸ C.row.org_eq hi.2.1)

/-- **Each component has exactly two links to the plain triangles with apex `z`, both at `z`**: the
end of Proposition 5.3(b). -/
theorem Min.chain_exits (M : Min r S d k) (R : S.Row z m ρ) (hv : 1 ≤ S.v0 z)
    (hn : Nxt (S.pst m ρ) i j) :
    S.exits (S.lobe ρ (S.pst m ρ) ∅ (ρ (i + 1))) = {ρ (i + 1), S.pv (ρ (j - 1))} := by
  have W := M.chain R hv
  obtain ⟨h1, h2, _⟩ := W.gates M (R.cut M) hn
  refine Subset.antisymm (fun x hx => ?_) (insert_subset h1 (singleton_subset_iff.2 h2))
  rw [mem_insert, mem_singleton]
  exact (W.ex i j hn x hx).resolve_left (notMem_empty _)

/-- The weights in Corollary 5.4: 1 modulo 3 for a component with one inner interval, 2
modulo 3 for the one with the first and the last interval. -/
theorem Min.chain_val (M : Min r S d k) (R : S.Row z m ρ) (hv : 1 ≤ S.v0 z)
    (hn : Nxt (S.pst m ρ) i j) :
    (i < j → (S.res (S.lobe ρ (S.pst m ρ) ∅ (ρ (i + 1)))).val6 % 18 = 0) ∧
      (j ≤ i → (S.res (S.lobe ρ (S.pst m ρ) ∅ (ρ (i + 1)))).val6 % 18 = 6) :=
  ⟨(M.chain R hv).inner M (R.cut M) M.no_am hn, (M.chain R hv).outer M (R.cut M) M.no_am hn⟩

/-- **Lemma 5.5.** The walls opposite `z` of the plain triangles with apex `z` lie on
one boundary curve, and this is not the curve of `z`. -/
theorem Min.one_line (M : Min r S d k) {ln : V → ℕ} {o : ℕ} (hP : S.Piece ln o)
    (R : S.Row z m ρ) : ∀ i ∈ S.pst m ρ, ln (S.org (S.nx (ρ i))) ≠ ln z ∧
      ∀ j ∈ S.pst m ρ, ln (S.org (S.nx (ρ i))) = ln (S.org (S.nx (ρ j))) := by
  classical
  intro i hi
  have h := M.glued
  have hv : 1 ≤ S.v0 z := by
    rw [R.v0_eq]
    exact card_pos.2 ⟨i, hi⟩
  have W := M.chain R hv
  have C := R.cut M
  have hwall : ∀ i ∈ S.pst m ρ, ln (S.org (S.pv (ρ i))) = ln (S.org (S.nx (ρ i))) := fun i hi =>
    hP.wall _ (Reg.mem_pst.1 hi).2.1
  refine ⟨fun e => ?_, posts_const (fun i => ln (S.org (S.nx (ρ i)))) (fun i j hn hij => ?_) i hi⟩
  · have h1 := (W.nb i hi).2.1
    refine M.two_lines hP (R.step i h1).1 ?_
    rw [hwall i hi, e, h.dst_pv (R.memA (C.sub i hi)), R.org_eq (C.sub i hi)]
  · have hi := W.nb i hn.1
    have hj := W.nb j hn.2.1
    have hjm := C.sub j hn.2.1
    have g := W.gates M C hn
    have e1 : S.dst (S.pv (ρ (j - 1))) = z := by
      rw [h.dst_pv (R.memA (by omega)), R.org_eq (by omega)]
    have e2 := Reg.two_exits_line h (C.tset_lobe M) (M.chain_exits R hv hn) g.2.2 hP.lab
      (show ln (S.org (ρ (i + 1))) = ln (S.dst (S.pv (ρ (j - 1)))) by rw [e1, R.org_eq hi.2.1])
      (M.two_lines hP (Reg.mem_exits.1 g.1).2.1).symm
    have e2 : ln (S.org (S.pv (ρ (j - 1)))) = ln (S.org (S.nx (ρ (i + 1)))) := e2
    have e3 := R.dst_nx M (show j - 1 + 1 < m by omega)
    rw [show j - 1 + 1 = j by omega] at e3
    change ln (S.org (S.nx (ρ i))) = ln (S.org (S.nx (ρ j)))
    rw [← e3, ← hwall i hn.1]
    have e4 : S.org (S.pv (ρ i)) = S.org (S.nx (ρ (i + 1))) := R.dst_nx M hi.2.1
    rw [e4]
    exact e2.symm

end Reg
end VertexGuards
