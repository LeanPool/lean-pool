/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.PieceA
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Nat.Find
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Linarith

/-! # The fan of a vertex

A *row* in the code is a fan in the paper: the triangles at a vertex `z`, in their order around `z`.
This file shows that every vertex has a fan (`Piece.exists_row`), that two links that are reflex at
`z` follow one another in it (`Row.marks`), that no link opposite `z` leads to a triangle of the fan
(`Neat.opp`), and it counts the weight of what is left without the fan (`Row.value_eq`). The last
point is the beginning of the proof of Lemma 5.1.

**The picture.** `r 0, .., r (m - 1)` are the darts that start at `z`, one for each triangle of the
fan, in order. The triangle of `r i` is `z u w` with `r i : z → u`, `nx (r i) : u → w` (the side
*opposite* `z`) and `pv (r i) : w → z`. The next dart is `r (i + 1) = lk (pv (r i)) : z → w`. The
fan begins with the wall `r 0` and ends with the wall `pv (r (m - 1))`.

`Neat` collects what is used here of a smallest counterexample. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

/-! ## One step around a vertex, both ways -/
section Plain
variable {D V : Type} {S : Reg D V} {x y : D} {z : V} {m n : ℕ} {r : ℕ → D}

/-- the partner of `x` ends where `x` starts -/
theorem Glued.dst_lk (h : S.Glued) (hx : S.Link x) : S.dst (S.lk x) = S.org x :=
  h.org_back hx

/-- a step around a vertex undoes a step back -/
theorem Glued.rot_back (h : S.Glued) (hx : S.Link x) : S.rot (S.back x) = x := by
  have e1 : S.pv (S.nx (S.lk x)) = S.lk x := h.pv_nx hx.2.1
  change S.lk (S.pv (S.nx (S.lk x))) = x
  rw [e1]
  exact h.lk2 x hx.1

/-- the next dart of the fan starts at the same vertex -/
theorem Glued.org_rot (h : S.Glued) (hx : x ∈ S.A) (hl : S.Link (S.pv x)) :
    S.org (S.rot x) = S.org x := by
  have e1 : S.org (S.lk (S.pv x)) = S.dst (S.pv x) := h.ends (S.pv x) hl
  have e2 : S.dst (S.pv x) = S.org x := h.dst_pv hx
  exact e1.trans e2

/-- darts that follow one another around a vertex, beginning with a wall, are different -/
theorem run_ne (h : S.Glued) (h0 : S.Wall (r 0)) (hA : ∀ i ≤ n, r i ∈ S.A)
    (hs : ∀ i < n, S.Link (S.pv (r i)) ∧ r (i + 1) = S.rot (r i)) :
    ∀ i j, i < j → j ≤ n → r i ≠ r j := by
  intro i
  induction i with
  | zero =>
    intro j hj hjn e
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    obtain ⟨k1, k2⟩ := hs k (by omega)
    have h2 : S.Link (r (k + 1)) := by
      rw [k2]
      exact k1.symm h
    rw [← e] at h2
    exact h0.2 h2
  | succ i ih =>
    intro j hj hjn e
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    obtain ⟨a1, a2⟩ := hs i (by omega)
    obtain ⟨k1, k2⟩ := hs k (by omega)
    have mi : r i ∈ S.A := hA i (by omega)
    have mk : r k ∈ S.A := hA k (by omega)
    have h3 : S.lk (S.pv (r i)) = S.lk (S.pv (r k)) := a2.symm.trans (e.trans k2)
    have h4 : S.pv (r i) = S.pv (r k) := h.lk_inj a1.1 k1.1 h3
    have h5 : S.nx (r i) = S.nx (r k) := h.nx_inj (h.nxA _ mi) (h.nxA _ mk) h4
    exact ih k (by omega) (by omega) (h.nx_inj mi mk h5)

/-! ## The fan -/

/-- `c` is a wall without a demand -/
def Post (S : Reg D V) (c : D) : Prop := S.Wall c ∧ S.dm c = 0

/-- `r 0, .., r (m - 1)` is the fan of `z` in its order; see the picture above -/
structure Row (S : Reg D V) (z : V) (m : ℕ) (r : ℕ → D) : Prop where
  mem : ∀ x, (x ∈ S.A ∧ S.org x = z) ↔ ∃ i < m, r i = x
  inj : Set.InjOn r (Set.Iio m)
  pos : 0 < m
  first : S.Wall (r 0)
  last : S.Wall (S.pv (r (m - 1)))
  step : ∀ i, i + 1 < m → S.Link (S.pv (r i)) ∧ r (i + 1) = S.rot (r i)

/-! Simple consequences -/

theorem Row.memA (R : S.Row z m r) {i : ℕ} (hi : i < m) : r i ∈ S.A :=
  ((R.mem (r i)).2 ⟨i, hi, rfl⟩).1

theorem Row.org_eq (R : S.Row z m r) {i : ℕ} (hi : i < m) : S.org (r i) = z :=
  ((R.mem (r i)).2 ⟨i, hi, rfl⟩).2

theorem Row.index (R : S.Row z m r) (hx : x ∈ S.A) (e : S.org x = z) : ∃ i < m, r i = x :=
  (R.mem x).1 ⟨hx, e⟩

theorem Row.index_inj (R : S.Row z m r) {i j : ℕ} (hi : i < m) (hj : j < m) (e : r i = r j) :
    i = j :=
  R.inj (Set.mem_Iio.2 hi) (Set.mem_Iio.2 hj) e

theorem Row.link_pv (R : S.Row z m r) {i : ℕ} (hi : i + 1 < m) : S.Link (S.pv (r i)) :=
  (R.step i hi).1

theorem Row.succ (R : S.Row z m r) {i : ℕ} (hi : i + 1 < m) : r (i + 1) = S.lk (S.pv (r i)) :=
  (R.step i hi).2

theorem Row.link_succ (h : S.Glued) (R : S.Row z m r) {i : ℕ} (hi : i + 1 < m) :
    S.Link (r (i + 1)) := by
  rw [R.succ hi]
  exact (R.link_pv hi).symm h

theorem Row.lk_succ (h : S.Glued) (R : S.Row z m r) {i : ℕ} (hi : i + 1 < m) :
    S.lk (r (i + 1)) = S.pv (r i) := by
  rw [R.succ hi]
  exact h.lk2 _ (R.link_pv hi).1

/-- only the first dart of the fan is a wall -/
theorem Row.wall_iff (h : S.Glued) (R : S.Row z m r) {i : ℕ} (hi : i < m) :
    S.Wall (r i) ↔ i = 0 := by
  constructor
  · intro hw
    by_contra hne
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact hw.2 (R.link_succ h hi)
  · intro e
    rw [e]
    exact R.first

/-- only the last side of the fan is a wall -/
theorem Row.wall_pv_iff (R : S.Row z m r) {i : ℕ} (hi : i < m) :
    S.Wall (S.pv (r i)) ↔ i = m - 1 := by
  constructor
  · intro hw
    by_contra hne
    have h1 : i + 1 < m := by omega
    exact hw.2 (R.link_pv h1)
  · intro e
    rw [e]
    exact R.last

/-- two neighbors in the fan have the vertex `w` of the picture in common -/
theorem Row.name_succ (h : S.Glued) (R : S.Row z m r) {i : ℕ} (hi : i + 1 < m) :
    S.dst (r (i + 1)) = S.org (S.pv (r i)) := by
  have e1 : S.org (S.lk (r (i + 1))) = S.dst (r (i + 1)) := h.ends _ (R.link_succ h hi)
  rw [R.lk_succ h hi] at e1
  exact e1.symm

/-- a vertex has only one fan -/
theorem Row.unique (h : S.Glued) (R : S.Row z m r) {m' : ℕ} {r' : ℕ → D} (R' : S.Row z m' r') :
    m = m' ∧ ∀ i < m, r i = r' i := by
  have p : 0 < m := R.pos
  have p' : 0 < m' := R'.pos
  have h0 : r 0 = r' 0 := by
    obtain ⟨j, hj, e⟩ := R'.index (R.memA p) (R.org_eq p)
    have hw : S.Wall (r' j) := by
      rw [e]
      exact R.first
    have hj0 : j = 0 := (R'.wall_iff h hj).1 hw
    rw [hj0] at e
    exact e.symm
  have key : ∀ i, i < m → i < m' → r i = r' i := by
    intro i
    induction i with
    | zero => exact fun _ _ => h0
    | succ i ih =>
      intro h1 h2
      have e : r i = r' i := ih (by omega) (by omega)
      rw [R.succ h1, R'.succ h2, e]
  have hm : m = m' := by
    rcases Nat.lt_trichotomy m m' with h1 | h1 | h1
    · exfalso
      have e : r (m - 1) = r' (m - 1) := key (m - 1) (by omega) (by omega)
      have l : S.Link (S.pv (r' (m - 1))) := R'.link_pv (i := m - 1) (by omega)
      rw [← e] at l
      exact R.last.2 l
    · exact h1
    · exfalso
      have e : r (m' - 1) = r' (m' - 1) := key (m' - 1) (by omega) (by omega)
      have l : S.Link (S.pv (r (m' - 1))) := R.link_pv (i := m' - 1) (by omega)
      rw [e] at l
      exact R'.last.2 l
  exact ⟨hm, fun i hi => key i hi (by omega)⟩

end Plain

variable {D V : Type} [DecidableEq D] {S : Reg D V} {ln : V → ℕ} {o : ℕ} {x y : D} {z : V}
  {m : ℕ} {r : ℕ → D}

instance decPost (S : Reg D V) (c : D) : Decidable (S.Post c) :=
  inferInstanceAs (Decidable (S.Wall c ∧ S.dm c = 0))

/-! ## Every vertex has a fan -/

/-- **Every vertex of a complex has a fan** that begins and ends with a wall, if different vertices
have different names. The vertex is given by a dart that starts there. -/
theorem Piece.exists_row (h : S.Piece ln o) (hE : S.Exact) (hx : x ∈ S.A) :
    ∃ m r, S.Row (S.org x) m r := by
  have hg : S.Glued := h.toGlued
  obtain ⟨w, hw, hwz⟩ := h.name_has_wall hx
  obtain ⟨r, h0, hs⟩ : ∃ r : ℕ → D, r 0 = w ∧ ∀ i, r (i + 1) = S.rot (r i) :=
    ⟨fun i => S.rot^[i] w, rfl, fun i => Function.iterate_succ_apply' S.rot i w⟩
  have hw0 : S.Wall (r 0) := by
    rw [h0]
    exact hw
  -- the fan ends: otherwise two of its darts are equal
  have hend : ∃ n, S.Wall (S.pv (r n)) := by
    by_contra hno
    have hA : ∀ n, r n ∈ S.A := by
      intro n
      induction n with
      | zero => exact hw0.1
      | succ n ih =>
        have h1 : S.Link (S.pv (r n)) := by
          by_contra hl
          exact hno ⟨n, ⟨hg.pvA ih, hl⟩⟩
        rw [hs n]
        exact h1.2.1
    have hl : ∀ n, S.Link (S.pv (r n)) := by
      intro n
      by_contra hl
      exact hno ⟨n, ⟨hg.pvA (hA n), hl⟩⟩
    have hc : S.A.card < (Finset.range (S.A.card + 1)).card := by
      rw [Finset.card_range]
      omega
    have hm : Set.MapsTo r (Finset.range (S.A.card + 1) : Set ℕ) (S.A : Set D) :=
      fun n _ => Finset.mem_coe.2 (hA n)
    obtain ⟨i, _, j, _, hij, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hm
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact run_ne (n := j) hg hw0 (fun k _ => hA k) (fun k _ => ⟨hl k, hs k⟩) i j h1 le_rfl e
    · exact run_ne (n := i) hg hw0 (fun k _ => hA k) (fun k _ => ⟨hl k, hs k⟩) j i h1 le_rfl
        e.symm
  obtain ⟨N, hN, hmin⟩ : ∃ N, S.Wall (S.pv (r N)) ∧ ∀ i < N, ¬ S.Wall (S.pv (r i)) :=
    ⟨Nat.find hend, Nat.find_spec hend, fun _ hi => Nat.find_min hend hi⟩
  -- the darts up to the end
  have hAN : ∀ i ≤ N, r i ∈ S.A ∧ S.org (r i) = S.org x := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [h0]
      exact ⟨hw.1, hwz⟩
    | succ i ih =>
      intro hi
      obtain ⟨a1, a2⟩ := ih (by omega)
      have h1 : S.Link (S.pv (r i)) := by
        by_contra hl
        exact hmin i (by omega) ⟨hg.pvA a1, hl⟩
      rw [hs i]
      exact ⟨h1.2.1, (hg.org_rot a1 h1).trans a2⟩
  have hl : ∀ i < N, S.Link (S.pv (r i)) := by
    intro i hi
    by_contra hl
    exact hmin i hi ⟨hg.pvA (hAN i hi.le).1, hl⟩
  -- every dart at the vertex is one of them: go back from it to the wall `w`
  have hmem : ∀ y ∈ S.A, S.org y = S.org x → ∃ i < N + 1, r i = y := by
    intro y hy hyz
    obtain ⟨n, b1, b2, b3⟩ := h.exists_first hy
    have e : S.back^[n] y = w := hE _ _ b1 hw (b2.trans (hyz.trans hwz.symm))
    have key : ∀ k ≤ n, r k = S.back^[n - k] y := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [h0, Nat.sub_zero, e]
      | succ k ih =>
        intro hk
        have l : S.Link (S.back^[n - (k + 1)] y) := b3 _ (by omega)
        have e1 : n - k = n - (k + 1) + 1 := by omega
        have e2 : r k = S.back (S.back^[n - (k + 1)] y) := by
          rw [ih (by omega), e1, back_succ]
        rw [hs k, e2]
        exact hg.rot_back l
    have hnN : n ≤ N := by
      by_contra hlt
      have l : S.Link (S.back^[n - (N + 1)] y) := b3 _ (by omega)
      have e1 : n - N = n - (N + 1) + 1 := by omega
      have e2 : r N = S.back (S.back^[n - (N + 1)] y) := by
        rw [key N (by omega), e1, back_succ]
      have e3 : S.pv (r N) = S.lk (S.back^[n - (N + 1)] y) := by
        rw [e2]
        exact hg.pv_nx l.2.1
      rw [e3] at hN
      exact hN.2 (l.symm hg)
    have e4 : S.back^[n - n] y = y := congrArg (fun k => S.back^[k] y) (Nat.sub_self n)
    exact ⟨n, by omega, (key n le_rfl).trans e4⟩
  have hinj : ∀ i j, i < N + 1 → j < N + 1 → r i = r j → i = j := by
    intro i j hi hj e
    have k := run_ne (n := N) hg hw0 (fun k hk => (hAN k hk).1) fun k hk => ⟨hl k hk, hs k⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact k i j h1 (by omega) e
    · exact k j i h1 (by omega) e.symm
  have hback : ∀ y, (∃ i < N + 1, r i = y) → y ∈ S.A ∧ S.org y = S.org x := by
    intro y hy
    obtain ⟨i, hi, e⟩ := hy
    rw [← e]
    exact hAN i (by omega)
  have hlast : S.Wall (S.pv (r (N + 1 - 1))) := by
    rw [Nat.add_sub_cancel]
    exact hN
  exact ⟨N + 1, r,
    { mem := fun y => ⟨fun hy => hmem y hy.1 hy.2, hback y⟩
      inj := fun i hi j hj e => hinj i j (Set.mem_Iio.1 hi) (Set.mem_Iio.1 hj) e
      pos := Nat.succ_pos N
      first := hw0
      last := hlast
      step := fun i hi => ⟨hl i (by omega), hs i⟩ }⟩

/-! ## The darts at a vertex, the triangles of its fan, sums over them -/

open Classical in
/-- the darts that start at `z`, one for each triangle at `z` -/
def outs (S : Reg D V) (z : V) : Finset D := S.A.filter fun x => S.org x = z

omit [DecidableEq D] in
theorem mem_outs : x ∈ S.outs z ↔ x ∈ S.A ∧ S.org x = z := by
  classical
  unfold outs
  classical
  exact Finset.mem_filter

/-- all sides of the triangles at `z`: the fan of `z` as a set of triangles, called `K` in
Section 5 -/
def kite (S : Reg D V) (z : V) : Finset D := (S.outs z).biUnion S.tri

theorem mem_kite : y ∈ S.kite z ↔ ∃ x ∈ S.outs z, y ∈ S.tri x := by
  unfold kite
  exact Finset.mem_biUnion

/-- the number of walls without a demand opposite `z`: the number of plain triangles with apex
`z` -/
def v0 (S : Reg D V) (z : V) : ℕ := ((S.outs z).filter fun x => S.Post (S.nx x)).card

/-- the number of loaded walls opposite `z` -/
def w0 (S : Reg D V) (z : V) : ℕ := ((S.outs z).filter fun x => 0 < S.dm (S.nx x)).card

/-- the loaded walls opposite `z` -/
def wopp (S : Reg D V) (z : V) : Finset D :=
  ((S.outs z).filter fun x => 0 < S.dm (S.nx x)).image S.nx

/-- the number of demands at `z` -/
def amz (S : Reg D V) (z : V) : ℕ := ∑ x ∈ S.outs z, S.am x

/-- the number of demands at the other vertices that are written on a side of the fan -/
def amo (S : Reg D V) (z : V) : ℕ := ∑ x ∈ S.kite z \ S.outs z, S.am x

/-- the fan consists of the triangles that a guard at `z` hits -/
theorem Glued.mem_kite_hit (h : S.Glued) : y ∈ S.kite z ↔ y ∈ S.A ∧ S.Hit {z} y := by
  constructor
  · intro hy
    obtain ⟨x, hx, hyx⟩ := mem_kite.1 hy
    obtain ⟨hxA, hxz⟩ := mem_outs.1 hx
    exact ⟨h.tri_sub hxA hyx, x, h.mem_tri_symm hxA hyx, Finset.mem_singleton.2 hxz⟩
  · intro hy
    obtain ⟨hyA, x, hxy, hx⟩ := hy
    have hxz : S.org x = z := Finset.mem_singleton.1 hx
    exact mem_kite.2 ⟨x, mem_outs.2 ⟨h.tri_sub hyA hxy, hxz⟩, h.mem_tri_symm hyA hxy⟩

theorem tri_sub_kite (hx : x ∈ S.A) (e : S.org x = z) : S.tri x ⊆ S.kite z :=
  fun _ hy => mem_kite.2 ⟨x, mem_outs.2 ⟨hx, e⟩, hy⟩

theorem outs_sub_kite : S.outs z ⊆ S.kite z :=
  fun x hx => mem_kite.2 ⟨x, hx, mem_tri_self⟩

/-- the fan consists of whole triangles -/
theorem Glued.tset_kite (h : S.Glued) : S.TSet (S.kite z) := by
  constructor
  · intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_kite.1 hy
    exact h.tri_sub (mem_outs.1 hx).1 hyx
  · intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_kite.1 hy
    exact mem_kite.2 ⟨x, hx, (h.tset_tri (mem_outs.1 hx).1).2 y hyx⟩

/-- If the vertices of every triangle are different, only one side of a triangle starts at a given
vertex. The hypothesis `hc` is `Neat.corners` below -/
theorem Glued.one_at (h : S.Glued) (hc : ∀ x ∈ S.A, S.org x ≠ S.dst x) (hx : x ∈ S.A)
    (hy : y ∈ S.tri x) (e : S.org y = S.org x) : y = x := by
  rcases mem_tri.1 hy with e1 | e1 | e1
  · exact e1
  · exfalso
    rw [e1] at e
    have k : S.dst x = S.org x := e
    exact hc x hx k.symm
  · exfalso
    rw [e1] at e
    have k : S.dst (S.pv x) = S.org x := h.dst_pv hx
    exact hc (S.pv x) (h.pvA hx) (e.trans k.symm)

/-- a sum over the fan, triangle by triangle -/
theorem Glued.sum_kite {M : Type*} [AddCommMonoid M] (h : S.Glued)
    (hc : ∀ x ∈ S.A, S.org x ≠ S.dst x) (z : V) (f : D → M) :
    ∑ y ∈ S.kite z, f y = ∑ x ∈ S.outs z, (f x + f (S.nx x) + f (S.pv x)) := by
  have hd : Set.PairwiseDisjoint (S.outs z : Set D) S.tri := by
    intro a ha b hb hab
    change Disjoint (S.tri a) (S.tri b)
    obtain ⟨a1, a2⟩ := mem_outs.1 (Finset.mem_coe.1 ha)
    obtain ⟨b1, b2⟩ := mem_outs.1 (Finset.mem_coe.1 hb)
    refine Finset.disjoint_left.2 fun u hu hu' => hab ?_
    have e1 : S.tri a = S.tri b := (h.tri_eq a1 hu).symm.trans (h.tri_eq b1 hu')
    have h1 : a ∈ S.tri b := by
      rw [← e1]
      exact mem_tri_self
    exact h.one_at hc b1 h1 (a2.trans b2.symm)
  have h1 : ∑ y ∈ S.kite z, f y = ∑ x ∈ S.outs z, ∑ y ∈ S.tri x, f y := by
    unfold kite
    exact Finset.sum_biUnion hd
  rw [h1]
  exact Finset.sum_congr rfl fun x hx => Eul.sum_tri h (mem_outs.1 hx).1 f

/-- three darts for each triangle of the fan -/
theorem Glued.kite_card (h : S.Glued) (hc : ∀ x ∈ S.A, S.org x ≠ S.dst x) (z : V) :
    (S.kite z).card = 3 * (S.outs z).card := by
  have h1 : ∑ _y ∈ S.kite z, (1 : ℕ) = ∑ _x ∈ S.outs z, (1 + 1 + 1 : ℕ) :=
    h.sum_kite hc z fun _ => (1 : ℕ)
  have h2 : (S.kite z).card = ∑ _y ∈ S.kite z, (1 : ℕ) := Finset.card_eq_sum_ones (S.kite z)
  have h3 : ∑ _x ∈ S.outs z, (1 + 1 + 1 : ℕ) = (S.outs z).card * 3 :=
    Finset.sum_const_nat fun _ _ => rfl
  rw [h2, h1, h3, Nat.mul_comm]

theorem Row.outs_eq (R : S.Row z m r) : S.outs z = (Finset.range m).image r := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, e⟩ := (R.mem x).1 (mem_outs.1 hx)
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, e⟩
  · intro hx
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 hx
    exact mem_outs.2 ((R.mem x).2 ⟨i, Finset.mem_range.1 hi, e⟩)

omit [DecidableEq D] in
theorem Row.injOn (R : S.Row z m r) : Set.InjOn r (Finset.range m : Set ℕ) := by
  classical
  rw [Finset.coe_range]
  exact R.inj

omit [DecidableEq D] in
theorem Row.card_outs (R : S.Row z m r) : (S.outs z).card = m := by
  classical
  rw [R.outs_eq, Finset.card_image_of_injOn R.injOn, Finset.card_range]

omit [DecidableEq D] in
theorem Row.sum_outs {M : Type*} [AddCommMonoid M] (R : S.Row z m r) (f : D → M) :
    ∑ x ∈ S.outs z, f x = ∑ i ∈ Finset.range m, f (r i) := by
  classical
  rw [R.outs_eq]
  exact Finset.sum_image R.injOn

omit [DecidableEq D] in
/-- the angle at `z` as a sum over the darts at `z` -/
theorem tot_outs (S : Reg D V) (z : V) : S.tot z = ∑ x ∈ S.outs z, S.ang x := by
  classical
  have h1 : (S.A.filter fun x => S.org x = z) = S.outs z := by
    ext x
    rw [Finset.mem_filter, mem_outs]
  rw [S.tot_eq z, h1]

omit [DecidableEq D] in
/-- the angle at `z` as a sum along the fan -/
theorem Row.tot_eq_sum (R : S.Row z m r) : S.tot z = ∑ i ∈ Finset.range m, S.ang (r i) := by
  classical
  rw [tot_outs]
  exact R.sum_outs S.ang

/-! ## Links that are reflex at `z` -/

omit [DecidableEq D] in
/-- when the link between two neighbors in the fan is reflex at `z` -/
theorem Row.mk_iff (h : S.Glued) (R : S.Row z m r) {i : ℕ} (hi : i + 1 < m) :
    S.Mk (r (i + 1)) ↔ 1 ≤ S.ang (r i) + S.ang (r (i + 1)) := by
  classical
  have e : S.nx (S.lk (r (i + 1))) = r i := by
    rw [R.lk_succ h hi]
    exact h.nx_pv (R.memA (by omega))
  constructor
  · intro k
    have k2 : 1 ≤ S.ang (r (i + 1)) + S.ang (S.nx (S.lk (r (i + 1)))) := k.2
    rw [e] at k2
    linarith
  · intro k
    have k2 : 1 ≤ S.ang (r (i + 1)) + S.ang (S.nx (S.lk (r (i + 1)))) := by
      rw [e]
      linarith
    exact ⟨R.link_succ h hi, k2⟩

/-- **Two links that are reflex at `z` follow one another in the fan**, as in
equation (2.2). Otherwise four triangles of the fan have angles at `z` with a sum of at
least 360 degrees. -/
theorem Row.marks (h : S.Piece ln o) (R : S.Row z m r) {i j : ℕ} (hij : i < j) (hj : j < m)
    (hi : S.Mk (r i)) (hj' : S.Mk (r j)) : j = i + 1 := by
  have hg : S.Glued := h.toGlued
  by_contra hne
  have hi0 : i ≠ 0 := by
    intro e
    rw [e] at hi
    exact R.first.2 hi.1
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, j = b + 1 := ⟨j - 1, by omega⟩
  have k1 : 1 ≤ S.ang (r a) + S.ang (r (a + 1)) := (R.mk_iff hg (by omega)).1 hi
  have k2 : 1 ≤ S.ang (r b) + S.ang (r (b + 1)) := (R.mk_iff hg (by omega)).1 hj'
  -- four different triangles with angles of at least 2 in all
  have n1 : a ∉ ({a + 1, b, b + 1} : Finset ℕ) := by
    intro hm
    rcases Finset.mem_insert.1 hm with e | hm
    · omega
    · rcases Finset.mem_insert.1 hm with e | hm
      · omega
      · have e := Finset.mem_singleton.1 hm
        omega
  have n2 : a + 1 ∉ ({b, b + 1} : Finset ℕ) := by
    intro hm
    rcases Finset.mem_insert.1 hm with e | hm
    · omega
    · have e := Finset.mem_singleton.1 hm
      omega
  have n3 : b ≠ b + 1 := by omega
  have s1 : ∑ i ∈ ({a, a + 1, b, b + 1} : Finset ℕ), S.ang (r i) =
      S.ang (r a) + (S.ang (r (a + 1)) + (S.ang (r b) + S.ang (r (b + 1)))) := by
    rw [Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_pair n3]
  have s2 : ({a, a + 1, b, b + 1} : Finset ℕ) ⊆ Finset.range m := by
    intro k hk
    refine Finset.mem_range.2 ?_
    rcases Finset.mem_insert.1 hk with e | hk
    · omega
    · rcases Finset.mem_insert.1 hk with e | hk
      · omega
      · rcases Finset.mem_insert.1 hk with e | hk
        · omega
        · have e := Finset.mem_singleton.1 hk
          omega
  have s3 : ∑ i ∈ ({a, a + 1, b, b + 1} : Finset ℕ), S.ang (r i) ≤
      ∑ i ∈ Finset.range m, S.ang (r i) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg s2 fun k hk _ => ?_
    exact (h.pos _ (R.memA (Finset.mem_range.1 hk))).le
  have s4 : S.tot z < 2 := h.lt2 z
  rw [R.tot_eq_sum] at s4
  linarith

/-! ## No link opposite `z` leads to a triangle of the fan -/

/-- What this file uses of a smallest counterexample: it is a complex, different vertices have
different names, there are no leaves, the two ends of a link lie on different boundary curves
(Corollary 4.3(a), (b)), and two vertices are joined by at most one link
(Lemma 4.5(a)). -/
structure Neat (S : Reg D V) (ln : V → ℕ) (o : ℕ) : Prop where
  piece : S.Piece ln o
  ex : S.Exact
  no_leaf : ∀ x, ¬ S.Leaf x
  two_lines : ∀ x, S.Link x → ln (S.org x) ≠ ln (S.dst x)
  no_double : ∀ x y, S.Link x → S.Link y → S.org x = S.org y → S.dst x = S.dst y → x = y

/-- a triangle with two walls is a leaf -/
theorem Glued.leaf_of_two (h : S.Glued) (hx : x ∈ S.A) {a b : D} (ha : a ∈ S.tri x)
    (hb : b ∈ S.tri x) (hab : a ≠ b) (na : ¬ S.Link a) (nb : ¬ S.Link b) : S.Leaf x := by
  have h1 : ((S.tri x).filter fun y => S.Link y).card +
      ((S.tri x).filter fun y => ¬ S.Link y).card = (S.tri x).card :=
    Finset.card_filter_add_card_filter_not (s := S.tri x) (fun y => S.Link y)
  have h2 : ({a, b} : Finset D) ⊆ (S.tri x).filter fun y => ¬ S.Link y := by
    intro u hu
    rcases Finset.mem_insert.1 hu with e | hu
    · rw [e]
      exact Finset.mem_filter.2 ⟨ha, na⟩
    · rw [Finset.mem_singleton.1 hu]
      exact Finset.mem_filter.2 ⟨hb, nb⟩
  have h3 : ({a, b} : Finset D).card = 2 := Finset.card_pair hab
  have h4 : ({a, b} : Finset D).card ≤ ((S.tri x).filter fun y => ¬ S.Link y).card :=
    Finset.card_le_card h2
  have h5 : (S.tri x).card = 3 := h.tri_card hx
  have h6 : ((S.tri x).filter fun y => S.Link y).card ≤ 1 := by omega
  exact ⟨hx, h6⟩

/-- no side joins a vertex to itself (Lemma 4.5(a)). For the three vertices of a
triangle, apply this to `x`, `nx x`, `pv x` -/
theorem Neat.corners (N : S.Neat ln o) (hx : x ∈ S.A) : S.org x ≠ S.dst x := by
  have hg : S.Glued := N.piece.toGlued
  intro e
  by_cases hl : S.Link x
  · exact N.two_lines x hl (congrArg ln e)
  · -- a wall from a vertex to itself: the two other sides are links with the same two ends
    have n1 : x ≠ S.nx x := fun k => hg.nx1 x hx k.symm
    have n2 : x ≠ S.pv x := fun k => hg.pv_ne hx k.symm
    have l1 : S.Link (S.nx x) := by
      by_contra l
      exact N.no_leaf x (hg.leaf_of_two hx mem_tri_self nx_mem_tri n1 hl l)
    have l2 : S.Link (S.pv x) := by
      by_contra l
      exact N.no_leaf x (hg.leaf_of_two hx mem_tri_self pv_mem_tri n2 hl l)
    have a1 : S.org (S.lk (S.pv x)) = S.dst (S.pv x) := hg.ends _ l2
    have a2 : S.dst (S.pv x) = S.org x := hg.dst_pv hx
    have a3 : S.dst (S.lk (S.pv x)) = S.org (S.pv x) := hg.dst_lk l2
    have o1 : S.org (S.nx x) = S.org (S.lk (S.pv x)) := e.symm.trans (a1.trans a2).symm
    have o2 : S.dst (S.nx x) = S.dst (S.lk (S.pv x)) := a3.symm
    have k : S.nx x = S.lk (S.pv x) := N.no_double _ _ l1 (l2.symm hg) o1 o2
    have k2 : S.lk (S.pv x) ∉ S.tri x := N.piece.lk_not_mem_tri' hx pv_mem_tri l2
    rw [← k] at k2
    exact k2 nx_mem_tri

/-- the same for all darts, in the form in which `Glued.sum_kite` needs it -/
theorem Neat.corners' (N : S.Neat ln o) : ∀ x ∈ S.A, S.org x ≠ S.dst x :=
  fun _ hx => N.corners hx

/-- `x : z → u` in one triangle and `pv y : u → z` in another: both are walls or both are links -/
theorem Neat.opp_same (N : S.Neat ln o) (hx : x ∈ S.A) (hy : y ∈ S.A) (e : S.org x = S.org y)
    (u : S.dst x = S.org (S.pv y)) : S.Link x ↔ S.Link (S.pv y) := by
  have hg : S.Glued := N.piece.toGlued
  have a2 : S.dst (S.pv y) = S.org y := hg.dst_pv hy
  constructor
  · intro l1
    by_contra l2
    have k : ln (S.dst (S.pv y)) = ln (S.org (S.pv y)) := N.piece.wall _ ⟨hg.pvA hy, l2⟩
    rw [a2, ← e, ← u] at k
    exact N.two_lines x l1 k
  · intro l2
    by_contra l1
    have k : ln (S.dst x) = ln (S.org x) := N.piece.wall _ ⟨hx, l1⟩
    rw [u, e, ← a2] at k
    exact N.two_lines _ l2 k

/-- if both are links, they are glued to each other, and the fan of `u` closes up -/
theorem Neat.opp_aux (N : S.Neat ln o) (hy : y ∈ S.A) (e : S.org x = S.org y)
    (u : S.dst x = S.org (S.pv y)) (hl : S.Link (S.nx x)) (g : S.lk (S.nx x) = S.nx y)
    (l1 : S.Link x) (l2 : S.Link (S.pv y)) : False := by
  have hg : S.Glued := N.piece.toGlued
  have a1 : S.org (S.lk (S.pv y)) = S.org y := (hg.ends _ l2).trans (hg.dst_pv hy)
  have a2 : S.dst (S.lk (S.pv y)) = S.org (S.pv y) := hg.dst_lk l2
  have k : x = S.lk (S.pv y) :=
    N.no_double _ _ l1 (l2.symm hg) (e.trans a1.symm) (u.trans a2.symm)
  -- the fan of `dst x` would be `nx x`, `pv y`, `nx x`, ..
  have b1 : S.back (S.nx x) = S.pv y := by
    have k3 : S.nx (S.lk (S.nx x)) = S.nx (S.nx y) := congrArg S.nx g
    exact k3
  have b2 : S.back (S.pv y) = S.nx x := by
    change S.nx (S.lk (S.pv y)) = S.nx x
    rw [← k]
  have m1 : S.nx x ∈ ({S.nx x, S.pv y} : Finset D) := Finset.mem_insert_self _ _
  have m2 : S.pv y ∈ ({S.nx x, S.pv y} : Finset D) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have two : ∀ c ∈ ({S.nx x, S.pv y} : Finset D), c = S.nx x ∨ c = S.pv y := by
    intro c hc
    rcases Finset.mem_insert.1 hc with e1 | e1
    · exact Or.inl e1
    · exact Or.inr (Finset.mem_singleton.1 e1)
  refine N.piece.no_cycle (O := {S.nx x, S.pv y}) (v := S.dst x) ⟨S.nx x, m1⟩ ?_ ?_ ?_
  · intro c hc
    rcases two c hc with e1 | e1
    · rw [e1]
      exact hl
    · rw [e1]
      exact l2
  · intro c hc
    rcases two c hc with e1 | e1
    · have k3 : S.org c = S.org (S.nx x) := congrArg S.org e1
      exact k3
    · rw [e1]
      exact u.symm
  · intro c hc
    rcases two c hc with e1 | e1
    · rw [e1, b1]
      exact m2
    · rw [e1, b2]
      exact m1

/-- **No link opposite `z` leads to a triangle of the fan of `z`** (Lemma 4.5(c)).
`x : z → u` and `y : z → w` are two darts at the same vertex; the sides opposite `z` in their
triangles are not glued to each other. -/
theorem Neat.opp (N : S.Neat ln o) (hx : x ∈ S.A) (hy : y ∈ S.A) (e : S.org x = S.org y)
    (hl : S.Link (S.nx x)) : S.lk (S.nx x) ≠ S.nx y := by
  intro g
  have hg : S.Glued := N.piece.toGlued
  have hl' : S.Link (S.nx y) := by
    rw [← g]
    exact hl.symm hg
  have g' : S.lk (S.nx y) = S.nx x := by
    rw [← g]
    exact hg.lk2 _ hl.1
  -- the two other vertices
  have u : S.dst x = S.org (S.pv y) := by
    have k : S.org (S.lk (S.nx y)) = S.dst (S.nx y) := hg.ends _ hl'
    rw [g'] at k
    exact k
  have w : S.dst y = S.org (S.pv x) := by
    have k : S.org (S.lk (S.nx x)) = S.dst (S.nx x) := hg.ends _ hl
    rw [g] at k
    exact k
  by_cases l1 : S.Link x
  · exact N.opp_aux hy e u hl g l1 ((N.opp_same hx hy e u).1 l1)
  · by_cases l3 : S.Link y
    · exact N.opp_aux hx e.symm w hl' g' l3 ((N.opp_same hy hx e.symm w).1 l3)
    · -- the triangle of `x` has two walls
      have l4 : ¬ S.Link (S.pv x) := fun l => l3 ((N.opp_same hy hx e.symm w).2 l)
      have n2 : x ≠ S.pv x := fun k => hg.pv_ne hx k.symm
      exact N.no_leaf x (hg.leaf_of_two hx mem_tri_self pv_mem_tri n2 l1 l4)

/-- the same with places in the fan -/
theorem Row.opp (N : S.Neat ln o) (R : S.Row z m r) {i j : ℕ} (hi : i < m) (hj : j < m)
    (hl : S.Link (S.nx (r i))) : S.lk (S.nx (r i)) ≠ S.nx (r j) :=
  N.opp (R.memA hi) (R.memA hj) ((R.org_eq hi).trans (R.org_eq hj).symm) hl

/-- So the triangle behind a link opposite `z` lies outside the fan. The hypotheses `hc` and `ho`
are `Neat.corners'` and `Neat.opp` -/
theorem Glued.lk_opp_not_mem (h : S.Glued) (hc : ∀ x ∈ S.A, S.org x ≠ S.dst x)
    (hx : x ∈ S.outs z) (hl : S.Link (S.nx x))
    (ho : ∀ y ∈ S.outs z, S.lk (S.nx x) ≠ S.nx y) : S.lk (S.nx x) ∉ S.kite z := by
  intro hm
  obtain ⟨hxA, hxz⟩ := mem_outs.1 hx
  obtain ⟨y, hy, hyx⟩ := mem_kite.1 hm
  obtain ⟨hyA, hyz⟩ := mem_outs.1 hy
  rcases mem_tri.1 hyx with e1 | e1 | e1
  · -- the partner would start at `z`; it starts at `w`
    have k1 : S.org (S.lk (S.nx x)) = S.org (S.pv x) := h.ends _ hl
    rw [e1, hyz] at k1
    have k2 : S.dst (S.pv x) = S.org x := h.dst_pv hxA
    exact hc _ (h.pvA hxA) (k1.symm.trans (hxz.symm.trans k2.symm))
  · exact ho y hy e1
  · -- the partner would end at `z`; it ends at `u`
    have k1 : S.dst (S.lk (S.nx x)) = S.dst x := h.dst_lk hl
    have k2 : S.dst (S.pv y) = S.org y := h.dst_pv hyA
    rw [e1, k2, hyz] at k1
    exact hc x hxA (hxz.trans k1)

/-- the same for `Neat` -/
theorem Neat.lk_opp_not_mem (N : S.Neat ln o) (hx : x ∈ S.outs z) (hl : S.Link (S.nx x)) :
    S.lk (S.nx x) ∉ S.kite z := by
  obtain ⟨hxA, hxz⟩ := mem_outs.1 hx
  refine N.piece.toGlued.lk_opp_not_mem N.corners' hx hl fun y hy => ?_
  obtain ⟨hyA, hyz⟩ := mem_outs.1 hy
  exact N.opp hxA hyA (hxz.trans hyz.symm) hl

/-! ## The weight of the rest -/

/-- a link that starts at `z` leads to a triangle of the fan -/
theorem Row.lk_mem (h : S.Glued) (R : S.Row z m r) (hx : x ∈ S.outs z) (hl : S.Link x) :
    S.lk x ∈ S.kite z := by
  obtain ⟨i, hi, e⟩ := (R.mem x).1 (mem_outs.1 hx)
  have h0 : i ≠ 0 := by
    intro h0
    rw [h0] at e
    have hw : S.Wall (r 0) := R.first
    rw [e] at hw
    exact hw.2 hl
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hj : j < m := by omega
  rw [← e, R.lk_succ h hi]
  exact tri_sub_kite (R.memA hj) (R.org_eq hj) pv_mem_tri

/-- a link that ends at `z` leads to a triangle of the fan -/
theorem Row.lk_pv_mem (R : S.Row z m r) (hx : x ∈ S.outs z) (hl : S.Link (S.pv x)) :
    S.lk (S.pv x) ∈ S.kite z := by
  obtain ⟨i, hi, e⟩ := (R.mem x).1 (mem_outs.1 hx)
  have h1 : i + 1 < m := by
    by_contra hn
    have h2 : i = m - 1 := by omega
    have hw : S.Wall (S.pv (r (m - 1))) := R.last
    rw [← h2, e] at hw
    exact hw.2 hl
  have e1 : S.lk (S.pv x) = r (i + 1) := by
    rw [← e]
    exact (R.succ h1).symm
  rw [e1]
  exact tri_sub_kite (R.memA h1) (R.org_eq h1) mem_tri_self

omit [DecidableEq D] in
/-- a number that is 0 at links, added up over the sides that start or end at `z`: only the two
walls count -/
theorem Row.sum_ends (h : S.Glued) (R : S.Row z m r) {f : D → ℕ} (hf : ∀ y, S.Link y → f y = 0) :
    ∑ x ∈ S.outs z, f x = f (r 0) ∧
      ∑ x ∈ S.outs z, f (S.pv x) = f (S.pv (r (m - 1))) := by
  classical
  have p : 0 < m := R.pos
  have k1 : ∀ i ∈ Finset.range m, i ≠ 0 → f (r i) = 0 := by
    intro i hi hne
    have hi' : i < m := Finset.mem_range.1 hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact hf _ (R.link_succ h hi')
  have k2 : ∀ i ∈ Finset.range m, i ≠ m - 1 → f (S.pv (r i)) = 0 := by
    intro i hi hne
    have hi' : i < m := Finset.mem_range.1 hi
    have hi1 : i + 1 < m := by omega
    exact hf _ (R.link_pv hi1)
  have m1 : m - 1 ∈ Finset.range m := Finset.mem_range.2 (by omega)
  have s1 : ∑ i ∈ Finset.range m, f (r i) = f (r 0) :=
    Finset.sum_eq_single_of_mem (f := fun i => f (r i)) 0 (Finset.mem_range.2 p) k1
  have s2 : ∑ i ∈ Finset.range m, f (S.pv (r i)) = f (S.pv (r (m - 1))) :=
    Finset.sum_eq_single_of_mem (f := fun i => f (S.pv (r i))) (m - 1) m1 k2
  exact ⟨(R.sum_outs f).trans s1, (R.sum_outs fun x => f (S.pv x)).trans s2⟩

/-- the same over the whole fan -/
theorem Row.sum_kite (h : S.Glued) (hc : ∀ x ∈ S.A, S.org x ≠ S.dst x) (R : S.Row z m r)
    {f : D → ℕ} (hf : ∀ y, S.Link y → f y = 0) :
    ∑ y ∈ S.kite z, f y =
      f (r 0) + (∑ x ∈ S.outs z, f (S.nx x)) + f (S.pv (r (m - 1))) := by
  obtain ⟨e1, e2⟩ := R.sum_ends h hf
  have e3 : ∑ y ∈ S.kite z, f y = ∑ x ∈ S.outs z, (f x + f (S.nx x) + f (S.pv x)) :=
    h.sum_kite hc z f
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at e3
  omega

/-- the walls of the fan: two at `z`, the others opposite `z` -/
theorem Row.card_walls (h : S.Glued) (hc : ∀ x ∈ S.A, S.org x ≠ S.dst x) (R : S.Row z m r) :
    (S.W ∩ S.kite z).card =
      2 + ((S.outs z).filter fun x => ¬ S.Link (S.nx x)).card := by
  have e0 : S.W ∩ S.kite z = (S.kite z).filter fun y => ¬ S.Link y := by
    ext y
    constructor
    · intro hy
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hy
      exact Finset.mem_filter.2 ⟨h2, (mem_W.1 h1).2⟩
    · intro hy
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
      exact Finset.mem_inter.2 ⟨mem_W.2 ⟨h.tset_kite.1 h1, h2⟩, h1⟩
  have e1 : ((S.kite z).filter fun y => ¬ S.Link y).card = ∑ y ∈ S.kite z, Eul.wI S y :=
    Finset.card_filter (fun y => ¬ S.Link y) (S.kite z)
  have e2 : ∑ y ∈ S.kite z, Eul.wI S y =
      Eul.wI S (r 0) + (∑ x ∈ S.outs z, Eul.wI S (S.nx x)) + Eul.wI S (S.pv (r (m - 1))) :=
    R.sum_kite h hc (f := Eul.wI S) fun _ hy => Eul.wI_link hy
  have e3 : Eul.wI S (r 0) = 1 := Eul.wI_wall R.first.2
  have e4 : Eul.wI S (S.pv (r (m - 1))) = 1 := Eul.wI_wall R.last.2
  have e5 : ((S.outs z).filter fun x => ¬ S.Link (S.nx x)).card =
      ∑ x ∈ S.outs z, Eul.wI S (S.nx x) :=
    Finset.card_filter (fun x => ¬ S.Link (S.nx x)) (S.outs z)
  rw [e0, e1, e2, e3, e4, e5]
  omega

/-- the links that leave the fan are the links opposite `z` -/
theorem Row.card_exits (h : S.Glued) (hc : ∀ x ∈ S.A, S.org x ≠ S.dst x) (R : S.Row z m r)
    (ho : ∀ x ∈ S.outs z, S.Link (S.nx x) → S.lk (S.nx x) ∉ S.kite z) :
    (S.exits (S.kite z)).card = ((S.outs z).filter fun x => S.Link (S.nx x)).card := by
  have e1 : (S.exits (S.kite z)).card = ∑ y ∈ S.kite z, Eul.eI S (S.kite z) y :=
    Finset.card_filter (fun y => S.Link y ∧ S.lk y ∉ S.kite z) (S.kite z)
  have e2 : ∑ y ∈ S.kite z, Eul.eI S (S.kite z) y =
      ∑ x ∈ S.outs z, (Eul.eI S (S.kite z) x + Eul.eI S (S.kite z) (S.nx x) +
        Eul.eI S (S.kite z) (S.pv x)) :=
    h.sum_kite hc z (Eul.eI S (S.kite z))
  have e3 : ((S.outs z).filter fun x => S.Link (S.nx x)).card =
      ∑ x ∈ S.outs z, if S.Link (S.nx x) then 1 else 0 :=
    Finset.card_filter (fun x => S.Link (S.nx x)) (S.outs z)
  rw [e1, e2, e3]
  refine Finset.sum_congr rfl fun x hx => ?_
  have k1 : Eul.eI S (S.kite z) x = 0 := by
    by_cases hl : S.Link x
    · exact Eul.eI_in (R.lk_mem h hx hl)
    · exact Eul.eI_wall hl
  have k2 : Eul.eI S (S.kite z) (S.pv x) = 0 := by
    by_cases hl : S.Link (S.pv x)
    · exact Eul.eI_in (R.lk_pv_mem hx hl)
    · exact Eul.eI_wall hl
  have k3 : Eul.eI S (S.kite z) (S.nx x) = if S.Link (S.nx x) then 1 else 0 := by
    by_cases hl : S.Link (S.nx x)
    · exact (Eul.eI_out hl (ho x hx hl)).trans (ite_eq_left hl).symm
    · exact (Eul.eI_wall hl).trans (ite_eq_right hl).symm
  rw [k1, k2, k3, Nat.zero_add, Nat.add_zero]

/-- the walls opposite `z` carry no demand or are loaded -/
theorem Glued.opp_walls (h : S.Glued) (z : V) :
    ((S.outs z).filter fun x => ¬ S.Link (S.nx x)).card = S.v0 z + S.w0 z := by
  have h1 : (((S.outs z).filter fun x => ¬ S.Link (S.nx x)).filter
        fun x => S.dm (S.nx x) = 0).card +
      (((S.outs z).filter fun x => ¬ S.Link (S.nx x)).filter
        fun x => ¬ S.dm (S.nx x) = 0).card =
      ((S.outs z).filter fun x => ¬ S.Link (S.nx x)).card :=
    Finset.card_filter_add_card_filter_not (fun x => S.dm (S.nx x) = 0)
  have h2 : (((S.outs z).filter fun x => ¬ S.Link (S.nx x)).filter
      fun x => S.dm (S.nx x) = 0) = (S.outs z).filter fun x => S.Post (S.nx x) := by
    ext x
    constructor
    · intro hx
      obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hx
      obtain ⟨k3, k4⟩ := Finset.mem_filter.1 k1
      have k5 : S.nx x ∈ S.A := h.nxA x (mem_outs.1 k3).1
      exact Finset.mem_filter.2 ⟨k3, ⟨⟨k5, k4⟩, k2⟩⟩
    · intro hx
      obtain ⟨k3, k4⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨k3, k4.1.2⟩, k4.2⟩
  have h3 : (((S.outs z).filter fun x => ¬ S.Link (S.nx x)).filter
      fun x => ¬ S.dm (S.nx x) = 0) = (S.outs z).filter fun x => 0 < S.dm (S.nx x) := by
    ext x
    constructor
    · intro hx
      obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 k1).1, Nat.pos_of_ne_zero k2⟩
    · intro hx
      obtain ⟨k3, k4⟩ := Finset.mem_filter.1 hx
      have k5 : S.nx x ∈ S.A := h.nxA x (mem_outs.1 k3).1
      have k6 : ¬ S.Link (S.nx x) := h.dmW (S.nx x) k5 k4
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨k3, k6⟩, Nat.ne_of_gt k4⟩
  have h4 : S.v0 z = ((S.outs z).filter fun x => S.Post (S.nx x)).card := rfl
  have h5 : S.w0 z = ((S.outs z).filter fun x => 0 < S.dm (S.nx x)).card := rfl
  rw [h2, h3] at h1
  rw [h4, h5]
  exact h1.symm

omit [DecidableEq D] in
/-- every loaded wall has at least one demand -/
theorem w0_le (S : Reg D V) (z : V) : S.w0 z ≤ ∑ x ∈ S.outs z, S.dm (S.nx x) := by
  classical
  have h1 : S.w0 z = ∑ x ∈ S.outs z, if 0 < S.dm (S.nx x) then 1 else 0 :=
    Finset.card_filter (fun x => 0 < S.dm (S.nx x)) (S.outs z)
  rw [h1]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hp : 0 < S.dm (S.nx x)
  · rw [ite_eq_left hp]
    exact hp
  · rw [ite_eq_right hp]
    exact Nat.zero_le _

/-- the demands at vertices that are written on sides of the fan -/
theorem sum_am_kite (S : Reg D V) (z : V) : ∑ y ∈ S.kite z, S.am y = S.amz z + S.amo z := by
  have h1 : ∑ y ∈ S.kite z \ S.outs z, S.am y + ∑ y ∈ S.outs z, S.am y =
      ∑ y ∈ S.kite z, S.am y := Finset.sum_sdiff outs_sub_kite
  have h2 : S.amz z = ∑ y ∈ S.outs z, S.am y := rfl
  have h3 : S.amo z = ∑ y ∈ S.kite z \ S.outs z, S.am y := rfl
  omega

omit [DecidableEq D] in
/-- the demands at `z` are written on the first wall of the fan -/
theorem Row.amz_eq (h : S.Glued) (R : S.Row z m r) : S.amz z = S.am (r 0) := by
  classical
  refine (R.sum_ends h (f := S.am) fun y hl => ?_).1
  exact Nat.eq_zero_of_not_pos fun h1 => h.amW y hl.1 h1 hl

/-- `val6` without the fan of `z`, for every gluing in which the vertices of each triangle are
different and no link opposite `z` leads to a triangle of the fan -/
theorem Row.value_eq' (h : S.Glued) (hc : ∀ x ∈ S.A, S.org x ≠ S.dst x) (R : S.Row z m r)
    (ho : ∀ x ∈ S.outs z, S.Link (S.nx x) → S.lk (S.nx x) ∉ S.kite z) :
    (S.res (S.A \ S.kite z)).val6 + 6 * S.w0 z + 6 * (∑ x ∈ S.outs z, S.dm (S.nx x)) +
      12 * S.amo z + 6 * (S.v0 z + S.dm (r 0) + S.dm (S.pv (r (m - 1))) + 1) +
      12 * S.amz z = S.val6 := by
  have tK : S.TSet (S.kite z) := h.tset_kite
  have e1 : (S.res (S.kite z)).val6 + (S.res (S.A \ S.kite z)).val6 =
      S.val6 + 6 * (S.exits (S.kite z)).card := h.val6_split tK
  have e2 : (S.res (S.kite z)).val6 = (S.kite z).card +
      3 * ((S.W ∩ S.kite z).card + (S.exits (S.kite z)).card) +
      6 * (∑ x ∈ S.kite z, S.dm x) + 12 * (∑ x ∈ S.kite z, S.am x) := val6_res tK.1
  have e3 : (S.kite z).card = 3 * (S.outs z).card := h.kite_card hc z
  have e4 : (S.W ∩ S.kite z).card =
      2 + ((S.outs z).filter fun x => ¬ S.Link (S.nx x)).card := R.card_walls h hc
  have e5 : (S.exits (S.kite z)).card = ((S.outs z).filter fun x => S.Link (S.nx x)).card :=
    R.card_exits h hc ho
  have e6 : ((S.outs z).filter fun x => S.Link (S.nx x)).card +
      ((S.outs z).filter fun x => ¬ S.Link (S.nx x)).card = (S.outs z).card :=
    Finset.card_filter_add_card_filter_not (s := S.outs z) (fun x => S.Link (S.nx x))
  have e7 : ((S.outs z).filter fun x => ¬ S.Link (S.nx x)).card = S.v0 z + S.w0 z :=
    h.opp_walls z
  have hdm : ∀ y, S.Link y → S.dm y = 0 := fun y hl =>
    Nat.eq_zero_of_not_pos fun h1 => h.dmW y hl.1 h1 hl
  have e8 : ∑ y ∈ S.kite z, S.dm y =
      S.dm (r 0) + (∑ x ∈ S.outs z, S.dm (S.nx x)) + S.dm (S.pv (r (m - 1))) :=
    R.sum_kite h hc hdm
  have e9 : ∑ y ∈ S.kite z, S.am y = S.amz z + S.amo z := sum_am_kite S z
  omega

/-- the fan has three darts for each of its `m` triangles -/
theorem Row.kite_card (N : S.Neat ln o) (R : S.Row z m r) : (S.kite z).card = 3 * m := by
  have h1 : (S.kite z).card = 3 * (S.outs z).card := N.piece.toGlued.kite_card N.corners' z
  rw [R.card_outs] at h1
  exact h1

/-- **The weight without the fan of `z`.** For a region with several components, `val6` is six times
the sum of their weights minus their number. So this is the first sum in the proof of
Lemma 5.1, here for any number of demands: `v0 z` is the number of plain triangles with
apex `z`, the demands on `r 0` and on `pv (r (m - 1))` are those on walls that end at `z`, and
`w0 z` is the number of loaded walls opposite `z`. -/
theorem Row.value_eq (N : S.Neat ln o) (R : S.Row z m r) :
    (S.res (S.A \ S.kite z)).val6 + 6 * S.w0 z + 6 * (∑ x ∈ S.outs z, S.dm (S.nx x)) +
      12 * S.amo z + 6 * (S.v0 z + S.dm (r 0) + S.dm (S.pv (r (m - 1))) + 1) +
      12 * S.amz z = S.val6 :=
  R.value_eq' N.piece.toGlued N.corners' fun _ hx hl => N.lk_opp_not_mem hx hl

/-- the same as an inequality: a loaded wall opposite `z` counts twice -/
theorem Row.value (N : S.Neat ln o) (R : S.Row z m r) :
    (S.res (S.A \ S.kite z)).val6 + 12 * S.w0 z + 12 * S.amo z +
      6 * (S.v0 z + S.dm (r 0) + S.dm (S.pv (r (m - 1))) + 1) + 12 * S.amz z ≤ S.val6 := by
  have h1 := R.value_eq N
  have h2 : S.w0 z ≤ ∑ x ∈ S.outs z, S.dm (S.nx x) := w0_le S z
  omega

/-! ### The loaded walls opposite `z`, as a set -/

theorem mem_wopp {q : D} :
    q ∈ S.wopp z ↔ ∃ x ∈ S.outs z, 0 < S.dm (S.nx x) ∧ S.nx x = q := by
  unfold wopp
  constructor
  · intro hq
    obtain ⟨x, hx, e⟩ := Finset.mem_image.1 hq
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact ⟨x, h1, h2, e⟩
  · intro hq
    obtain ⟨x, h1, h2, e⟩ := hq
    exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨h1, h2⟩, e⟩

theorem Glued.card_wopp (h : S.Glued) (z : V) : (S.wopp z).card = S.w0 z := by
  unfold wopp w0
  refine Finset.card_image_of_injOn ?_
  intro a ha b hb e
  have a1 : a ∈ S.A := (mem_outs.1 (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).1).1
  have b1 : b ∈ S.A := (mem_outs.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).1).1
  exact h.nx_inj a1 b1 e

/-- they are the loaded walls of the fan that do not end at `z` -/
theorem Glued.mem_wopp_iff (h : S.Glued) (hc : ∀ x ∈ S.A, S.org x ≠ S.dst x) {q : D} :
    q ∈ S.wopp z ↔ q ∈ S.kite z ∧ 0 < S.dm q ∧ S.org q ≠ z ∧ S.dst q ≠ z := by
  constructor
  · intro hq
    obtain ⟨x, hx, h1, e⟩ := mem_wopp.1 hq
    obtain ⟨hxA, hxz⟩ := mem_outs.1 hx
    rw [← e]
    refine ⟨mem_kite.2 ⟨x, hx, nx_mem_tri⟩, h1, fun k => ?_, fun k => ?_⟩
    · have k1 : S.dst x = z := k
      exact hc x hxA (hxz.trans k1.symm)
    · have k1 : S.org (S.pv x) = z := k
      have k2 : S.dst (S.pv x) = S.org x := h.dst_pv hxA
      exact hc _ (h.pvA hxA) (k1.trans (hxz.symm.trans k2.symm))
  · intro hq
    obtain ⟨h1, h2, h3, h4⟩ := hq
    obtain ⟨x, hx, hqx⟩ := mem_kite.1 h1
    obtain ⟨hxA, hxz⟩ := mem_outs.1 hx
    rcases mem_tri.1 hqx with e | e | e
    · exfalso
      rw [e] at h3
      exact h3 hxz
    · refine mem_wopp.2 ⟨x, hx, ?_, e.symm⟩
      rw [← e]
      exact h2
    · exfalso
      rw [e, h.dst_pv hxA] at h4
      exact h4 hxz

end Reg
end VertexGuards
