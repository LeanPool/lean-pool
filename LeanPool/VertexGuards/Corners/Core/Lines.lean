/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.Reg
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.ByContra

/-! # Boundary curves, counted

In this half of the proof there are no surfaces, so boundary curves are described by functions. A
*label* (`Lab`) is a function on the darts that is constant around every vertex and along every
wall, hence along every boundary curve. Main results, all of them without angles:

* `euler_le`: for a connected region, triangles + number of values of a label ≤ links + 2 (compare
  Lemma 2.2). The proof takes away one triangle after the other.
* `cut_parity`: Lemma 5.2, the links between two parts have an even number of ends on
  every curve.
* `exit_of_same_line`: if both ends of a link lie on the same curve, the link is the only one
  between two parts. This replaces equation (2.1) in the proof of
  Corollary 4.3(b).
* `Lab.finest`: a label with as many values as `euler_le` allows separates any two darts that some
  other label separates.

The helpers for `euler_le` and `cut_parity` are in the namespace `VertexGuards.Reg.Eul`. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

/-! ## Labels -/
section Plain
variable {D V : Type} {α β : Type*}

/-- `f` has one value along every boundary curve: it is the same for all darts that start at a
vertex, and at both ends of a wall -/
def Lab (S : Reg D V) (f : D → α) : Prop :=
  (∀ x, S.Link x → f (S.nx (S.lk x)) = f x) ∧ ∀ x, S.Wall x → f (S.nx x) = f x

variable {S : Reg D V} {f : D → α} {x : D}

/-- a function of a label is a label -/
theorem Lab.comp (hf : S.Lab f) (g : α → β) : S.Lab fun y => g (f y) :=
  ⟨fun y hy => congrArg g (hf.1 y hy), fun y hy => congrArg g (hf.2 y hy)⟩

/-- two labels together are a label -/
theorem Lab.prod {g : D → β} (hf : S.Lab f) (hg : S.Lab g) : S.Lab fun y => (f y, g y) :=
  ⟨fun y hy => Prod.ext (hf.1 y hy) (hg.1 y hy), fun y hy => Prod.ext (hf.2 y hy) (hg.2 y hy)⟩

/-- the values of a label at the end of a link, on both sides of the link -/
theorem Lab.lk (h : S.Glued) (hf : S.Lab f) (hx : S.Link x) : f (S.lk x) = f (S.nx x) := by
  have h2 : S.lk (S.lk x) = x := h.lk2 x hx.1
  have h3 : S.Link (S.lk x) := Link.symm h hx
  have h4 : f (S.nx (S.lk (S.lk x))) = f (S.lk x) := hf.1 (S.lk x) h3
  rw [h2] at h4
  exact h4.symm

/-- a label of `S` is a label of the part `B` if it has the same value at both ends of every new
wall. Here the new walls are written out; `Lab.res` below says it with `exits` -/
theorem Lab.res' {B : Finset D} (hB : S.TSet B) (hf : S.Lab f)
    (hx : ∀ y ∈ B, S.Link y → S.lk y ∉ B → f (S.nx y) = f y) : (S.res B).Lab f := by
  constructor
  · intro y hy
    have h1 : y ∈ B := hy.1
    have h2 : S.lk y ∈ B := hy.2.1
    have h3 : S.lk y ≠ y := hy.2.2
    have h4 : S.Link y := ⟨hB.1 h1, hB.1 h2, h3⟩
    exact hf.1 y h4
  · intro y hy
    have hyB : y ∈ B := hy.1
    by_cases hl : S.Link y
    · have h1 : S.lk y ∉ B := fun hm => hy.2 ⟨hyB, hm, hl.2.2⟩
      exact hx y hyB hl h1
    · exact hf.2 y ⟨hB.1 hyB, hl⟩

end Plain

variable {D V : Type} [DecidableEq D] {S : Reg D V} {α β : Type*} {f : D → α} {x y : D}
  {B : Finset D}

/-- a label of `S` is a label of the part `B` if it has the same value at both ends of every link
that leaves `B` -/
theorem Lab.res (hB : S.TSet B) (hf : S.Lab f) (hx : ∀ y ∈ S.exits B, f (S.nx y) = f y) :
    (S.res B).Lab f :=
  Lab.res' hB hf fun y hy hl hn => hx y (mem_exits.2 ⟨hy, hl, hn⟩)

/-! ## A triangle that can be taken away -/

namespace Eul

/-- `exists_peel` with the number of darts outside `Y` as a variable, for the induction -/
theorem peel_aux (h : S.Glued) (hc : S.Conn) : ∀ (n : ℕ) (Y : Finset D), (S.A \ Y).card = n →
    S.TSet Y → (S.res Y).Conn → Y ≠ S.A → ∃ y ∈ S.A \ Y, (S.res (S.A \ S.tri y)).Conn := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Y hn hY hYc hne
  have hYn : Y.Nonempty := hYc.1
  obtain ⟨x, hx⟩ := hc.exit hY hYn hne
  obtain ⟨hxY, hl, hlY⟩ := mem_exits.1 hx
  have hlA : S.lk x ∈ S.A := hl.2.1
  have ht : S.TSet (S.tri (S.lk x)) := h.tset_tri hlA
  have hself : S.lk x ∈ S.tri (S.lk x) := mem_tri_self
  -- `Y` and the triangle behind `x`
  have hU : (S.res (Y ∪ S.tri (S.lk x))).Conn :=
    Conn.union h hY ht hYc (h.tri_conn hlA) hxY hl hself
  have hUt : S.TSet (Y ∪ S.tri (S.lk x)) := hY.union ht
  have hdis : ∀ y ∈ Y, y ∉ S.tri (S.lk x) := by
    intro y hy hyt
    have h1 : S.tri y = S.tri (S.lk x) := h.tri_eq hlA hyt
    have h2 : S.tri y ⊆ Y := hY.tri_sub hy
    rw [h1] at h2
    exact hlY (h2 hself)
  have hmem : S.lk x ∈ S.A \ Y := Finset.mem_sdiff.2 ⟨hlA, hlY⟩
  by_cases hall : Y ∪ S.tri (S.lk x) = S.A
  · -- nothing else is left
    have hYe : S.A \ S.tri (S.lk x) = Y := by
      ext y
      constructor
      · intro hy
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hy
        rw [← hall] at h1
        rcases Finset.mem_union.1 h1 with h3 | h3
        · exact h3
        · exact absurd h3 h2
      · intro hy
        exact Finset.mem_sdiff.2 ⟨hY.1 hy, hdis y hy⟩
    refine ⟨S.lk x, hmem, ?_⟩
    rw [hYe]
    exact hYc
  · -- the larger set
    have hsub : S.A \ (Y ∪ S.tri (S.lk x)) ⊆ (S.A \ Y).erase (S.lk x) := by
      intro y hy
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hy
      have h3 : y ∉ Y := fun hm => h2 (Finset.mem_union_left _ hm)
      have h4 : y ≠ S.lk x := by
        intro e
        rw [e] at h2
        exact h2 (Finset.mem_union_right _ hself)
      exact Finset.mem_erase.2 ⟨h4, Finset.mem_sdiff.2 ⟨h1, h3⟩⟩
    have h5 := Finset.card_le_card hsub
    have h6 := Finset.card_erase_lt_of_mem hmem
    have h7 : (S.A \ (Y ∪ S.tri (S.lk x))).card < n := by omega
    obtain ⟨y, hy, hyc⟩ := ih _ h7 (Y ∪ S.tri (S.lk x)) rfl hUt hU hall
    obtain ⟨h8, h9⟩ := Finset.mem_sdiff.1 hy
    exact ⟨y, Finset.mem_sdiff.2 ⟨h8, fun hm => h9 (Finset.mem_union_left _ hm)⟩, hyc⟩

end Eul

/-- if `Y` is connected and not all of `S`, there is a triangle outside `Y` such that `S` without
this triangle is connected -/
theorem exists_peel (h : S.Glued) (hc : S.Conn) {Y : Finset D} (hY : S.TSet Y)
    (hYc : (S.res Y).Conn) (hne : Y ≠ S.A) :
    ∃ y ∈ S.A \ Y, (S.res (S.A \ S.tri y)).Conn :=
  Eul.peel_aux h hc _ Y rfl hY hYc hne

/-! ## The bound for the number of boundary curves -/

namespace Eul

/-! ### Inside one triangle -/

/-- 1 if `y` is no link, otherwise 0 -/
def wI (S : Reg D V) (y : D) : ℕ := if ¬ S.Link y then 1 else 0
/-- 1 if `y` is glued to a side outside `t`, otherwise 0 -/
def eI (S : Reg D V) (t : Finset D) (y : D) : ℕ := if S.Link y ∧ S.lk y ∉ t then 1 else 0
/-- 1 if two values are equal, otherwise 0 -/
def qI [DecidableEq α] (a b : α) : ℕ := if a = b then 1 else 0

theorem wI_wall (hl : ¬ S.Link y) : wI S y = 1 := ite_eq_left hl
theorem wI_link (hl : S.Link y) : wI S y = 0 := by
  have hn : ¬ ¬ S.Link y := fun hn => hn hl
  exact ite_eq_right hn
theorem eI_out {t : Finset D} (hl : S.Link y) (ht : S.lk y ∉ t) : eI S t y = 1 := by
  have hp : S.Link y ∧ S.lk y ∉ t := ⟨hl, ht⟩
  exact ite_eq_left hp
theorem eI_in {t : Finset D} (ht : S.lk y ∈ t) : eI S t y = 0 := by
  have hn : ¬ (S.Link y ∧ S.lk y ∉ t) := fun hn => hn.2 ht
  exact ite_eq_right hn
theorem eI_wall {t : Finset D} (hl : ¬ S.Link y) : eI S t y = 0 := by
  have hn : ¬ (S.Link y ∧ S.lk y ∉ t) := fun hn => hl hn.1
  exact ite_eq_right hn
theorem qI_eq [DecidableEq α] {a b : α} (e : a = b) : qI a b = 1 := ite_eq_left e
theorem qI_ne [DecidableEq α] {a b : α} (e : a ≠ b) : qI a b = 0 := ite_eq_right e

/-- a sum over a triangle -/
theorem sum_tri {M : Type*} [AddCommMonoid M] (h : S.Glued) (hx : x ∈ S.A) (g : D → M) :
    ∑ y ∈ S.tri x, g y = g x + g (S.nx x) + g (S.pv x) := by
  have h1 : x ≠ S.nx x := fun e => h.nx1 x hx e.symm
  have h2 : S.nx x ≠ S.pv x := h.nx_ne_pv hx
  have h3 : x ≠ S.pv x := fun e => h.pv_ne hx e.symm
  have h4 : x ∉ ({S.nx x, S.pv x} : Finset D) := by
    intro hm
    rcases Finset.mem_insert.1 hm with e | e
    · exact h1 e
    · exact h3 (Finset.mem_singleton.1 e)
  have h5 : S.tri x = insert x ({S.nx x, S.pv x} : Finset D) := rfl
  rw [h5, Finset.sum_insert h4, Finset.sum_pair h2, add_assoc]

/-- the number of walls of a triangle -/
theorem card_walls_tri (h : S.Glued) (hx : x ∈ S.A) :
    ((S.tri x).filter fun y => ¬ S.Link y).card =
      wI S x + wI S (S.nx x) + wI S (S.pv x) := by
  have h1 : ∑ y ∈ S.tri x, wI S y = wI S x + wI S (S.nx x) + wI S (S.pv x) :=
    sum_tri h hx (wI S)
  rw [Finset.card_filter]
  exact h1

/-- the number of links that leave a triangle -/
theorem card_exits_tri (h : S.Glued) (hx : x ∈ S.A) :
    (S.exits (S.tri x)).card =
      eI S (S.tri x) x + eI S (S.tri x) (S.nx x) + eI S (S.tri x) (S.pv x) := by
  have h1 : S.exits (S.tri x) =
      (S.tri x).filter fun y => S.Link y ∧ S.lk y ∉ S.tri x := rfl
  have h2 : ∑ y ∈ S.tri x, eI S (S.tri x) y =
      eI S (S.tri x) x + eI S (S.tri x) (S.nx x) + eI S (S.tri x) (S.pv x) :=
    sum_tri h hx (eI S (S.tri x))
  rw [h1, Finset.card_filter]
  exact h2

/-- the values of a label at a triangle -/
theorem image_tri [DecidableEq α] (S : Reg D V) (f : D → α) (x : D) :
    (S.tri x).image f = {f x, f (S.nx x), f (S.pv x)} := by
  have e : S.tri x = ({x, S.nx x, S.pv x} : Finset D) := rfl
  rw [e, Finset.image_insert, Finset.image_insert, Finset.image_singleton]

/-- three values, `n` different ones: `n ≤ 1`, or `n` + number of equalities ≤ 3 -/
theorem card_three [DecidableEq α] (u v w : α) :
    ({u, v, w} : Finset α).card ≤ 1 ∨
      ({u, v, w} : Finset α).card + qI u v + qI v w + qI w u ≤ 3 := by
  by_cases huv : u = v
  · have e1 : ({u, v, w} : Finset α) = {v, w} := by
      rw [huv]
      exact Finset.insert_eq_of_mem (Finset.mem_insert_self v {w})
    by_cases hvw : v = w
    · have e2 : ({v, w} : Finset α) = {w} := by
        rw [hvw]
        exact Finset.insert_eq_of_mem (Finset.mem_singleton_self w)
      have e3 : ({u, v, w} : Finset α).card = 1 :=
        (congrArg Finset.card (e1.trans e2)).trans (Finset.card_singleton w)
      refine Or.inl ?_
      omega
    · have hwu : w ≠ u := fun e => hvw (huv.symm.trans e.symm)
      have h2 : ({v, w} : Finset α).card ≤ 2 := Finset.card_le_two
      refine Or.inr ?_
      rw [e1, qI_eq huv, qI_ne hvw, qI_ne hwu]
      omega
  · by_cases hvw : v = w
    · have e2 : ({v, w} : Finset α) = {w} := by
        rw [hvw]
        exact Finset.insert_eq_of_mem (Finset.mem_singleton_self w)
      have hwu : w ≠ u := fun e => huv (hvw.trans e).symm
      have h2 : ({u, w} : Finset α).card ≤ 2 := Finset.card_le_two
      refine Or.inr ?_
      rw [e2, qI_ne huv, qI_eq hvw, qI_ne hwu]
      omega
    · by_cases hwu : w = u
      · have e3 : ({u, v, w} : Finset α) = {v, w} := by
          rw [← hwu]
          exact Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
        have h2 : ({v, w} : Finset α).card ≤ 2 := Finset.card_le_two
        refine Or.inr ?_
        rw [e3, qI_ne huv, qI_ne hvw, qI_eq hwu]
        omega
      · have h3 : ({u, v, w} : Finset α).card ≤ 3 := Finset.card_le_three
        refine Or.inr ?_
        rw [qI_ne huv, qI_ne hvw, qI_ne hwu]
        omega

/-- **The four kinds of a side `a` of the triangle `t = {a, b, c}`**, in numbers: a wall; glued to a
side outside `t`; glued to the next side `b`; glued to the side `c` before it. (That a triangle is
not glued to itself is not known here.) -/
theorem side_num [DecidableEq α] (h : S.Glued) (hf : S.Lab f) {t : Finset D} {a b c : D}
    (ha : a ∈ S.A) (hab : S.nx a = b) (hbc : S.nx b = c)
    (ht : ∀ z, z ∈ t ↔ z = a ∨ z = b ∨ z = c) :
    (wI S a = 1 ∧ eI S t a = 0 ∧ qI (f a) (f b) = 1) ∨
    (wI S a = 0 ∧ eI S t a = 1) ∨
    (wI S a = 0 ∧ eI S t a = 0 ∧ wI S b = 0 ∧ eI S t b = 0 ∧ qI (f c) (f a) = 1) ∨
    (wI S a = 0 ∧ eI S t a = 0 ∧ wI S c = 0 ∧ eI S t c = 0 ∧ qI (f b) (f c) = 1) := by
  by_cases hl : S.Link a
  · have hw : wI S a = 0 := wI_link hl
    by_cases hat : S.lk a ∈ t
    · -- glued to a side of the same triangle; the partner is glued to `a`
      have he : eI S t a = 0 := eI_in hat
      have h2 : S.lk (S.lk a) = a := h.lk2 a ha
      have hl' : S.Link (S.lk a) := Link.symm h hl
      have hin : S.lk (S.lk a) ∈ t := by
        rw [h2]
        exact (ht a).2 (Or.inl rfl)
      have hw' : wI S (S.lk a) = 0 := wI_link hl'
      have he' : eI S t (S.lk a) = 0 := eI_in hin
      rcases (ht (S.lk a)).1 hat with e | e | e
      · exact absurd e hl.2.2
      · have h3 : f (S.nx (S.lk a)) = f a := hf.1 a hl
        rw [e, hbc] at h3
        rw [e] at hw' he'
        exact Or.inr (Or.inr (Or.inl ⟨hw, he, hw', he', qI_eq h3⟩))
      · have h3 : f (S.lk a) = f (S.nx a) := hf.lk h hl
        rw [e, hab] at h3
        rw [e] at hw' he'
        exact Or.inr (Or.inr (Or.inr ⟨hw, he, hw', he', qI_eq h3.symm⟩))
    · exact Or.inr (Or.inl ⟨hw, eI_out hl hat⟩)
  · have h3 : f (S.nx a) = f a := hf.2 a ⟨ha, hl⟩
    rw [hab] at h3
    exact Or.inl ⟨wI_wall hl, eI_wall hl, qI_eq h3.symm⟩

/-- The count for one triangle, in pure numbers. For the sides `a`, `b`, `c` in this order: `w` =
wall, `e` = glued to a side outside; `p`, `q`, `r` = the values at `a, b`, at `b, c`, at `c, a` are
equal; `n` = number of values. With `j` = number of links that leave the triangle:
`2 n + walls ≤ 5 + j`, and `2 n + walls ≤ 3 + j` if `1 ≤ j`. -/
theorem table {n wa wb wc ea eb ec p q r : ℕ} (hn : n ≤ 1 ∨ n + p + q + r ≤ 3)
    (ha : (wa = 1 ∧ ea = 0 ∧ p = 1) ∨ (wa = 0 ∧ ea = 1) ∨
      (wa = 0 ∧ ea = 0 ∧ wb = 0 ∧ eb = 0 ∧ r = 1) ∨ (wa = 0 ∧ ea = 0 ∧ wc = 0 ∧ ec = 0 ∧ q = 1))
    (hb : (wb = 1 ∧ eb = 0 ∧ q = 1) ∨ (wb = 0 ∧ eb = 1) ∨
      (wb = 0 ∧ eb = 0 ∧ wc = 0 ∧ ec = 0 ∧ p = 1) ∨ (wb = 0 ∧ eb = 0 ∧ wa = 0 ∧ ea = 0 ∧ r = 1))
    (hc : (wc = 1 ∧ ec = 0 ∧ r = 1) ∨ (wc = 0 ∧ ec = 1) ∨
      (wc = 0 ∧ ec = 0 ∧ wa = 0 ∧ ea = 0 ∧ q = 1) ∨ (wc = 0 ∧ ec = 0 ∧ wb = 0 ∧ eb = 0 ∧ p = 1)) :
    2 * n + (wa + wb + wc) ≤ 5 + (ea + eb + ec) ∧
      (1 ≤ ea + eb + ec → 2 * n + (wa + wb + wc) ≤ 3 + (ea + eb + ec)) := by
  have ba : wa ≤ p ∧ wa + ea ≤ 1 ∧ (p + q + r = 0 → ea = 1) := by
    rcases ha with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
  have bb : wb ≤ q ∧ wb + eb ≤ 1 ∧ (p + q + r = 0 → eb = 1) := by
    rcases hb with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
  have bc : wc ≤ r ∧ wc + ec ≤ 1 ∧ (p + q + r = 0 → ec = 1) := by
    rcases hc with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
  by_cases small : n ≤ 1
  · omega
  have bound : n + p + q + r ≤ 3 := hn.resolve_left small
  by_cases three : n = 3
  · have zero : p + q + r = 0 := by omega
    have exits : ea + eb + ec = 3 := by rw [ba.2.2 zero, bb.2.2 zero, bc.2.2 zero]
    omega
  have two : n = 2 := by omega
  refine ⟨by omega, fun some_exit => ?_⟩
  suffices wa + wb + wc = 0 ∨ 2 ≤ ea + eb + ec by omega
  by_cases no_wall : wa + wb + wc = 0
  · exact Or.inl no_wall
  right
  have unique_wall : wa = 1 ∨ wb = 1 ∨ wc = 1 := by omega
  rcases unique_wall with wall | wall | wall
  · have labels : p = 1 ∧ q = 0 ∧ r = 0 ∧ ea = 0 := by omega
    have b_link : eb = 1 ∨ eb = 0 ∧ ec = 0 := by
      rcases hb with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
    have c_link : ec = 1 ∨ ec = 0 ∧ eb = 0 := by
      rcases hc with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
    omega
  · have labels : q = 1 ∧ r = 0 ∧ p = 0 ∧ eb = 0 := by omega
    have c_link : ec = 1 ∨ ec = 0 ∧ ea = 0 := by
      rcases hc with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
    have a_link : ea = 1 ∨ ea = 0 ∧ ec = 0 := by
      rcases ha with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
    omega
  · have labels : r = 1 ∧ p = 0 ∧ q = 0 ∧ ec = 0 := by omega
    have a_link : ea = 1 ∨ ea = 0 ∧ eb = 0 := by
      rcases ha with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
    have b_link : eb = 1 ∨ eb = 0 ∧ ea = 0 := by
      rcases hb with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega
    omega

/-- **The count for one triangle**: values of a label, walls, and links that leave the triangle -/
theorem tri_count [DecidableEq α] (h : S.Glued) (hf : S.Lab f) (hx : x ∈ S.A) :
    2 * ((S.tri x).image f).card + ((S.tri x).filter fun y => ¬ S.Link y).card
        ≤ 5 + (S.exits (S.tri x)).card ∧
      (1 ≤ (S.exits (S.tri x)).card →
        2 * ((S.tri x).image f).card + ((S.tri x).filter fun y => ¬ S.Link y).card
          ≤ 3 + (S.exits (S.tri x)).card) := by
  have hbA : S.nx x ∈ S.A := h.nxA x hx
  have hcA : S.pv x ∈ S.A := h.pvA hx
  have hab : S.nx x = S.nx x := rfl
  have hbc : S.nx (S.nx x) = S.pv x := rfl
  have hca : S.nx (S.pv x) = x := h.nx_pv hx
  have t1 : ∀ z, z ∈ S.tri x ↔ z = x ∨ z = S.nx x ∨ z = S.pv x := fun z => mem_tri
  have t2 : ∀ z, z ∈ S.tri x ↔ z = S.nx x ∨ z = S.pv x ∨ z = x := by
    intro z
    rw [t1 z]
    constructor
    · rintro (e | e | e)
      · exact Or.inr (Or.inr e)
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    · rintro (e | e | e)
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
      · exact Or.inl e
  have t3 : ∀ z, z ∈ S.tri x ↔ z = S.pv x ∨ z = x ∨ z = S.nx x := by
    intro z
    rw [t1 z]
    constructor
    · rintro (e | e | e)
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
      · exact Or.inl e
    · rintro (e | e | e)
      · exact Or.inr (Or.inr e)
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
  have k1 := side_num (f := f) h hf hx hab hbc t1
  have k2 := side_num (f := f) h hf hbA hbc hca t2
  have k3 := side_num (f := f) h hf hcA hca hab t3
  have hn := card_three (f x) (f (S.nx x)) (f (S.pv x))
  have hi : (S.tri x).image f = {f x, f (S.nx x), f (S.pv x)} := image_tri S f x
  rw [← hi] at hn
  rw [card_walls_tri h hx, card_exits_tri h hx]
  exact table hn k1 k2 k3

/-- a triangle that is not glued to itself has at most as many values as links, if it has a link -/
theorem image_tri_le [DecidableEq α] (h : S.Glued) (hf : S.Lab f) (hx : x ∈ S.A)
    (hno : ∀ y ∈ S.tri x, S.Link y → S.lk y ∉ S.tri x) (hj : 1 ≤ (S.exits (S.tri x)).card) :
    ((S.tri x).image f).card ≤ (S.exits (S.tri x)).card := by
  have h1 := (tri_count h hf hx).2 hj
  have h2 : (S.tri x).filter (fun y => S.Link y) = S.exits (S.tri x) := by
    ext y
    constructor
    · intro hy
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hy
      exact mem_exits.2 ⟨h3, h4, hno y h3 h4⟩
    · intro hy
      obtain ⟨h3, h4, _⟩ := mem_exits.1 hy
      exact Finset.mem_filter.2 ⟨h3, h4⟩
  have h5 : ((S.tri x).filter fun y => S.Link y).card +
      ((S.tri x).filter fun y => ¬ S.Link y).card = (S.tri x).card :=
    Finset.card_filter_add_card_filter_not (s := S.tri x) (fun y => S.Link y)
  have h6 : (S.tri x).card = 3 := h.tri_card hx
  rw [h2, h6] at h5
  omega

/-! ### The rest `S.A \ B` -/

/-- if all values that occur in `B` are replaced by one value `m`, the result is a label of the
rest -/
theorem lab_rest [DecidableEq α] (h : S.Glued) (hf : S.Lab f) (hB : S.TSet B) {M : Finset α}
    (hM : ∀ y ∈ B, f y ∈ M) (m : α) :
    (S.res (S.A \ B)).Lab fun y => if f y ∈ M then m else f y := by
  have hg : S.Lab fun y => if f y ∈ M then m else f y := hf.comp fun a => if a ∈ M then m else a
  refine Lab.res (TSet.compl h hB) hg ?_
  intro u hu
  obtain ⟨huR, hl, hlR⟩ := mem_exits.1 hu
  have hlB : S.lk u ∈ B := by
    by_contra hn
    exact hlR (Finset.mem_sdiff.2 ⟨hl.2.1, hn⟩)
  have h1 : f u ∈ M := by
    have e : f (S.nx (S.lk u)) = f u := hf.1 u hl
    have e' : f (S.nx (S.lk u)) ∈ M := hM _ (hB.2 _ hlB)
    rw [e] at e'
    exact e'
  have h2 : f (S.nx u) ∈ M := by
    have e : f (S.lk u) = f (S.nx u) := hf.lk h hl
    have e' : f (S.lk u) ∈ M := hM _ hlB
    rw [e] at e'
    exact e'
  change (if f (S.nx u) ∈ M then m else f (S.nx u)) = if f u ∈ M then m else f u
  rw [ite_eq_left h1, ite_eq_left h2]

/-- the number of values on all darts, and on the rest after this replacement -/
theorem card_image_rest [DecidableEq α] {A : Finset D} {M : Finset α} (hM : ∀ y ∈ B, f y ∈ M)
    {m : α} (hm : m ∈ M) {u : D} (hu : u ∈ A \ B) (hfu : f u ∈ M) :
    (A.image f).card + 1 ≤
      ((A \ B).image fun y => if f y ∈ M then m else f y).card + M.card := by
  have h0 : (if f u ∈ M then m else f u) = m := ite_eq_left hfu
  have h1 : m ∈ (A \ B).image fun y => if f y ∈ M then m else f y :=
    Finset.mem_image.2 ⟨u, hu, h0⟩
  have h2 : A.image f ⊆
      M ∪ ((A \ B).image fun y => if f y ∈ M then m else f y).erase m := by
    intro a ha
    obtain ⟨y, hy, hya⟩ := Finset.mem_image.1 ha
    by_cases haM : a ∈ M
    · exact Finset.mem_union_left _ haM
    · have h3 : f y ∉ M := by
        rw [hya]
        exact haM
      have h4 : y ∈ A \ B := Finset.mem_sdiff.2 ⟨hy, fun hyB => h3 (hM y hyB)⟩
      have h5 : a ≠ m := by
        intro e
        rw [e] at haM
        exact haM hm
      have h6 : (if f y ∈ M then m else f y) = f y := ite_eq_right h3
      have h7 : a ∈ (A \ B).image fun y => if f y ∈ M then m else f y :=
        Finset.mem_image.2 ⟨y, h4, h6.trans hya⟩
      exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨h5, h7⟩)
  have h7 := Finset.card_le_card h2
  have h8 := Finset.card_union_le M (((A \ B).image fun y => if f y ∈ M then m else f y).erase m)
  have h9 := Finset.card_erase_add_one h1
  omega

/-- the walls of the rest: those of `B` go, and every link that leaves `B` makes a new one -/
theorem card_W_rest (h : S.Glued) (hB : S.TSet B) :
    (S.res (S.A \ B)).W.card + (B.filter fun y => ¬ S.Link y).card =
      S.W.card + (S.exits B).card := by
  have h1 : (S.res (S.A \ B)).W.card = (S.W ∩ (S.A \ B)).card + (S.exits (S.A \ B)).card :=
    card_W_res Finset.sdiff_subset
  have h2 : (S.exits (S.A \ B)).card = (S.exits B).card := h.exits_compl hB
  have h3 : (S.W ∩ (S.A \ B)).card + (S.W ∩ B).card = S.W.card := card_W_cut S B
  have h4 : S.W ∩ B = B.filter fun y => ¬ S.Link y := by
    ext y
    constructor
    · intro hy
      obtain ⟨h5, h6⟩ := Finset.mem_inter.1 hy
      exact Finset.mem_filter.2 ⟨h6, (mem_W.1 h5).2⟩
    · intro hy
      obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hy
      exact Finset.mem_inter.2 ⟨mem_W.2 ⟨hB.1 h5, h6⟩, h5⟩
  rw [h4] at h3
  omega

/-! ### The two cases of the induction -/

/-- `S` is one triangle -/
theorem euler_one [DecidableEq α] (h : S.Glued) (hf : S.Lab f) (hx : x ∈ S.A)
    (hall : S.tri x = S.A) : 6 * (S.A.image f).card + 3 * S.W.card ≤ S.A.card + 12 := by
  have h1 := (tri_count h hf hx).1
  have h2 : (S.exits (S.tri x)).card = 0 := by
    rw [Finset.card_eq_zero]
    refine Finset.eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨_, hl, hn⟩ := mem_exits.1 hy
    rw [hall] at hn
    exact hn hl.2.1
  have h3 : (S.tri x).card = 3 := h.tri_card hx
  have h4 : ((S.tri x).filter fun y => ¬ S.Link y) = S.W := by
    have e : S.W = S.A.filter fun y => ¬ S.Link y := rfl
    rw [e, hall]
  rw [h2, h4, hall] at h1
  rw [hall] at h3
  omega

/-- the triangle of `y` is taken away, and the bound is known for the rest -/
theorem euler_step [DecidableEq α] (h : S.Glued) (hc : S.Conn) (hf : S.Lab f) (hy : y ∈ S.A)
    (hne : S.tri y ≠ S.A)
    (key : 6 * ((S.A \ S.tri y).image fun z =>
        if f z ∈ (S.tri y).image f then f y else f z).card +
      3 * (S.res (S.A \ S.tri y)).W.card ≤ (S.A \ S.tri y).card + 12) :
    6 * (S.A.image f).card + 3 * S.W.card ≤ S.A.card + 12 := by
  have ht : S.TSet (S.tri y) := h.tset_tri hy
  have hself : y ∈ S.tri y := mem_tri_self
  -- a link `v` leaves the triangle
  obtain ⟨v, hv⟩ := hc.exit ht ⟨y, hself⟩ hne
  obtain ⟨hvt, hvl, hvo⟩ := mem_exits.1 hv
  have hu : S.lk v ∈ S.A \ S.tri y := Finset.mem_sdiff.2 ⟨hvl.2.1, hvo⟩
  have hM : ∀ z ∈ S.tri y, f z ∈ (S.tri y).image f := fun z hz => Finset.mem_image_of_mem f hz
  have hfu : f (S.lk v) ∈ (S.tri y).image f := by
    rw [hf.lk h hvl]
    exact hM _ (ht.2 v hvt)
  have hpos : 1 ≤ (S.exits (S.tri y)).card := Finset.one_le_card.2 ⟨v, hv⟩
  have c1 := (tri_count h hf hy).2 hpos
  have c2 := card_image_rest (A := S.A) hM (hM y hself) hu hfu
  have c3 := card_W_rest h ht
  have c4 : (S.A \ S.tri y).card + (S.tri y).card = S.A.card :=
    Finset.card_sdiff_add_card_eq_card ht.1
  have c5 : (S.tri y).card = 3 := h.tri_card hy
  omega

/-- `euler_le` with the number of darts as a variable, for the induction -/
theorem euler_aux [DecidableEq α] : ∀ (n : ℕ) (T : Reg D V) (g : D → α), T.A.card = n →
    T.Glued → T.Conn → T.Lab g →
    6 * (T.A.image g).card + 3 * T.W.card ≤ T.A.card + 12 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T g hn h hc hg
  have hne : T.A.Nonempty := hc.1
  obtain ⟨x, hx⟩ := hne
  by_cases hall : T.tri x = T.A
  · exact euler_one h hg hx hall
  · obtain ⟨y, hyY, hRc⟩ := exists_peel h hc (h.tset_tri hx) (h.tri_conn hx) hall
    have hy : y ∈ T.A := (Finset.mem_sdiff.1 hyY).1
    have ht : T.TSet (T.tri y) := h.tset_tri hy
    have hRt : T.TSet (T.A \ T.tri y) := TSet.compl h ht
    have hRg : (T.res (T.A \ T.tri y)).Glued := h.res hRt
    have hRn : (T.A \ T.tri y).Nonempty := hRc.1
    have hyA : T.tri y ≠ T.A := by
      intro e
      obtain ⟨z, hz⟩ := hRn
      rw [e] at hz
      exact (Finset.mem_sdiff.1 hz).2 (Finset.mem_sdiff.1 hz).1
    have hM : ∀ z ∈ T.tri y, g z ∈ (T.tri y).image g := fun z hz => Finset.mem_image_of_mem g hz
    have hRl : (T.res (T.A \ T.tri y)).Lab fun z =>
        if g z ∈ (T.tri y).image g then g y else g z := lab_rest h hg ht hM (g y)
    have c4 : (T.A \ T.tri y).card + (T.tri y).card = T.A.card :=
      Finset.card_sdiff_add_card_eq_card ht.1
    have c5 : (T.tri y).card = 3 := h.tri_card hy
    have hlt : (T.A \ T.tri y).card < n := by omega
    -- the bound for the rest, in the words of `T`
    have key : 6 * ((T.A \ T.tri y).image fun z =>
          if g z ∈ (T.tri y).image g then g y else g z).card +
        3 * (T.res (T.A \ T.tri y)).W.card ≤ (T.A \ T.tri y).card + 12 :=
      ih (T.A \ T.tri y).card hlt (T.res (T.A \ T.tri y))
        (fun z => if g z ∈ (T.tri y).image g then g y else g z) rfl hRg hRc hRl
    exact euler_step h hc hg hy hyA key

end Eul

/-- **Triangles + curves ≤ links + 2**: in a connected region, a label has at most links - triangles
+ 2 values (with `F` triangles and `L` links, `A` has `3 F` darts and `W` has `3 F - 2 L`). For a
complex there is equality, `Piece.euler`; this is Lemma 2.2. -/
theorem euler_le [DecidableEq α] (h : S.Glued) (hc : S.Conn) (hf : S.Lab f) :
    6 * (S.A.image f).card + 3 * S.W.card ≤ S.A.card + 12 :=
  Eul.euler_aux _ S f rfl h hc hf

/-! ## Parity at the links that leave a part -/

namespace Eul

theorem add_self_two : ∀ a : ZMod 2, a + a = 0 := by decide

/-- a function to `ZMod 2` that is 1 at `a` only -/
theorem exists_ind (a : α) : ∃ φ : α → ZMod 2, φ a = 1 ∧ ∀ b, b ≠ a → φ b = 0 := by
  classical
  refine ⟨fun b => if b = a then 1 else 0, ?_, ?_⟩
  · change (if a = a then (1 : ZMod 2) else 0) = 1
    exact ite_eq_left rfl
  · intro b hb
    change (if b = a then (1 : ZMod 2) else 0) = 0
    exact ite_eq_right hb

/-- if `F` is 0 on the walls of `B`, agrees on both darts of every link, and adds up to 0 over `B`,
then it adds up to 0 over the links that leave `B` -/
theorem sum_exits (h : S.Glued) (F : D → ZMod 2) (hW : ∀ z ∈ B, ¬ S.Link z → F z = 0)
    (hL : ∀ z ∈ B, S.Link z → F (S.lk z) = F z) (hT : ∑ z ∈ B, F z = 0) :
    ∑ z ∈ S.exits B, F z = 0 := by
  -- the walls
  have h2 : ∑ z ∈ B with ¬ S.Link z, F z = 0 := by
    refine Finset.sum_eq_zero fun z hz => ?_
    obtain ⟨hzB, hzl⟩ := Finset.mem_filter.1 hz
    exact hW z hzB hzl
  -- the links inside `B`
  obtain ⟨I, hI⟩ : ∃ I : Finset D,
      I = (B.filter fun z => S.Link z).filter fun z => S.lk z ∈ B := ⟨_, rfl⟩
  have mI : ∀ z, z ∈ I ↔ (z ∈ B ∧ S.Link z) ∧ S.lk z ∈ B := by
    intro z
    rw [hI, Finset.mem_filter, Finset.mem_filter]
  have hI1 : ∀ z ∈ I, S.Link z ∧ S.lk z ∈ I := by
    intro z hz
    obtain ⟨⟨hzB, hzl⟩, hzo⟩ := (mI z).1 hz
    have e : S.lk (S.lk z) = z := h.lk2 z hzl.1
    have h3 : S.lk (S.lk z) ∈ B := by
      rw [e]
      exact hzB
    exact ⟨hzl, (mI (S.lk z)).2 ⟨⟨hzo, Link.symm h hzl⟩, h3⟩⟩
  have hI2 : ∀ z ∈ I, F (S.lk z) = F z := by
    intro z hz
    obtain ⟨⟨hzB, hzl⟩, _⟩ := (mI z).1 hz
    exact hL z hzB hzl
  have h3 : ∑ z ∈ I, F z = 0 := Link.pair_sum h I hI1 F hI2
  -- the links that leave `B` are the other links
  have h4 : ((B.filter fun z => S.Link z).filter fun z => ¬ S.lk z ∈ B) = S.exits B := by
    ext z
    constructor
    · intro hz
      obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hz
      obtain ⟨h7, h8⟩ := Finset.mem_filter.1 h5
      exact mem_exits.2 ⟨h7, h8, h6⟩
    · intro hz
      obtain ⟨h5, h6, h7⟩ := mem_exits.1 hz
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h5, h6⟩, h7⟩
  have h5 : (∑ z ∈ B with S.Link z, F z) + (∑ z ∈ B with ¬ S.Link z, F z) = ∑ z ∈ B, F z :=
    Finset.sum_filter_add_sum_filter_not B (fun z => S.Link z) F
  have h6 : (∑ z ∈ (B.filter fun z => S.Link z).filter (fun z => S.lk z ∈ B), F z) +
      (∑ z ∈ (B.filter fun z => S.Link z).filter (fun z => ¬ S.lk z ∈ B), F z) =
        ∑ z ∈ B with S.Link z, F z :=
    Finset.sum_filter_add_sum_filter_not (B.filter fun z => S.Link z) (fun z => S.lk z ∈ B) F
  rw [← hI, h4, h3, zero_add] at h6
  rw [h2, hT, add_zero, ← h6] at h5
  exact h5

end Eul

/-- **Lemma 5.2.** The links between `B` and the rest have an even number of ends on
every boundary curve: take for `f` the number of the curve and for `φ` the function that is 1 on one
of them. -/
theorem cut_parity (h : S.Glued) (hB : S.TSet B) (hf : S.Lab f) (φ : α → ZMod 2) :
    ∑ z ∈ S.exits B, (φ (f z) + φ (f (S.nx z))) = 0 := by
  -- all sides of `B`
  have hT : ∑ z ∈ B, (φ (f z) + φ (f (S.nx z))) = 0 := by
    have e : ∑ z ∈ B, φ (f (S.nx z)) = ∑ z ∈ B, φ (f z) := h.sum_nx hB fun z => φ (f z)
    rw [Finset.sum_add_distrib, e]
    exact Eul.add_self_two _
  have hW : ∀ z ∈ B, ¬ S.Link z → φ (f z) + φ (f (S.nx z)) = 0 := by
    intro z hz hl
    have e : f (S.nx z) = f z := hf.2 z ⟨hB.1 hz, hl⟩
    rw [e]
    exact Eul.add_self_two _
  have hL : ∀ z ∈ B, S.Link z →
      φ (f (S.lk z)) + φ (f (S.nx (S.lk z))) = φ (f z) + φ (f (S.nx z)) := by
    intro z _ hl
    have e1 : f (S.lk z) = f (S.nx z) := hf.lk h hl
    have e2 : f (S.nx (S.lk z)) = f z := hf.1 z hl
    rw [e1, e2]
    exact add_comm _ _
  exact Eul.sum_exits h (fun z => φ (f z) + φ (f (S.nx z))) hW hL hT

/-- if only one link leaves `B`, both of its ends lie on the same curve -/
theorem one_exit_line (h : S.Glued) (hB : S.TSet B) (hx : S.exits B = {x}) (hf : S.Lab f) :
    f (S.nx x) = f x := by
  by_contra hne
  obtain ⟨φ, h1, h0⟩ := Eul.exists_ind (f x)
  have key := cut_parity h hB hf φ
  rw [hx, Finset.sum_singleton, h1, h0 _ hne] at key
  exact absurd key (by decide : ¬ ((1 : ZMod 2) + 0 = 0))

/-- two links leave `B`: if `x` starts on the curve on which `y` ends, and `x` leads to another
curve, then `y` starts on that other curve -/
theorem two_exits_line (h : S.Glued) (hB : S.TSet B) (hx : S.exits B = {x, y}) (hxy : x ≠ y)
    (hf : S.Lab f) (hp : f x = f (S.nx y)) (hq : f (S.nx x) ≠ f x) : f y = f (S.nx x) := by
  by_contra hne
  obtain ⟨φ, h1, h0⟩ := Eul.exists_ind (f (S.nx x))
  have key := cut_parity h hB hf φ
  have e1 : φ (f x) = 0 := h0 _ (Ne.symm hq)
  have e2 : φ (f (S.nx y)) = 0 := by
    rw [← hp]
    exact e1
  have e3 : φ (f y) = 0 := h0 _ hne
  rw [hx, Finset.sum_pair hxy, e1, h1, e3, e2] at key
  exact absurd key (by decide : ¬ ((0 : ZMod 2) + 1 + (0 + 0) = 0))

/-! ## A link with both ends on the same curve cuts `S` in two -/

/-- if both ends of a link have the same value, the function is still a label after the gluing is
undone at this link -/
theorem Lab.unlink (h : S.Glued) (hf : S.Lab f) (hx : S.Link x) (he : f (S.nx x) = f x) :
    (S.unlink x).Lab f := by
  constructor
  · intro z hz
    obtain ⟨h1, h2, h3⟩ := (h.link_unlink hx).1 hz
    have h5 : ¬ (z = x ∨ z = S.lk x) := by
      rintro (e | e)
      · exact h2 e
      · exact h3 e
    have h4 : (S.unlink x).lk z = S.lk z := unlink_lk_ne h5
    change f (S.nx ((S.unlink x).lk z)) = f z
    rw [h4]
    exact hf.1 z h1
  · intro z hz
    have hzA : z ∈ S.A := hz.1
    change f (S.nx z) = f z
    by_cases hl : S.Link z
    · by_cases e1 : z = x
      · rw [e1]
        exact he
      · have e2 : z = S.lk x := by
          by_contra e2
          exact hz.2 ((h.link_unlink hx).2 ⟨hl, e1, e2⟩)
        have h1 : f (S.nx (S.lk x)) = f x := hf.1 x hx
        have h2 : f (S.lk x) = f (S.nx x) := hf.lk h hx
        rw [e2, h1, h2, he]
    · exact hf.2 z ⟨hzA, hl⟩

/-- **A link with both ends on the same curve is the only link that leaves some part.** `flat` says
that the label has as many values as `euler_le` allows. If the gluing is undone at the link and the
result is connected, `euler_le` allows one value fewer, a contradiction. In the smallest
counterexample there is no such part, and this gives Corollary 4.3(b). -/
theorem exit_of_same_line [DecidableEq α] (h : S.Glued) (hc : S.Conn) (hf : S.Lab f)
    (flat : S.A.card + 12 ≤ 6 * (S.A.image f).card + 3 * S.W.card)
    (hx : S.Link x) (he : f (S.nx x) = f x) :
    ∃ B, S.TSet B ∧ B ≠ S.A ∧ S.exits B = {x} := by
  have hUg : (S.unlink x).Glued := h.unlink hx
  have hUl : (S.unlink x).Lab f := hf.unlink h hx he
  have hUw : (S.unlink x).W.card = S.W.card + 2 := h.card_W_unlink hx
  -- if the gluing is undone at `x`, `S` is no longer connected
  have hnc : ¬ (S.unlink x).Conn := by
    intro hUc
    -- `euler_le` speaks of `(S.unlink x).A`; rewriting is quick, unfolding is slow here
    have eA : (S.unlink x).A = S.A := rfl
    have h1 := euler_le hUg hUc hUl
    rw [eA, hUw] at h1
    omega
  obtain ⟨B, hBc, hBn, hBA⟩ :
      ∃ B : Finset D, (S.unlink x).Closed B ∧ B.Nonempty ∧ B ≠ S.A := by
    by_contra hno
    refine hnc ⟨hc.1, fun C hC hn => ?_⟩
    by_contra hCA
    exact hno ⟨C, hC, hn, hCA⟩
  have hBt : S.TSet B := hBc.1
  have hlkx : S.lk (S.lk x) = x := h.lk2 x hx.1
  -- only `x` and its partner can leave `B`
  have hsub : ∀ z ∈ S.exits B, z = x ∨ z = S.lk x := by
    intro z hz
    obtain ⟨hzB, hzl, hzo⟩ := mem_exits.1 hz
    by_contra hno
    have h1 : (S.unlink x).lk z = S.lk z := unlink_lk_ne hno
    have h2 : (S.unlink x).Link z :=
      (h.link_unlink hx).2 ⟨hzl, fun e => hno (Or.inl e), fun e => hno (Or.inr e)⟩
    have h3 : (S.unlink x).lk z ∈ B := hBc.2 z hzB h2
    rw [h1] at h3
    exact hzo h3
  obtain ⟨z, hz⟩ := hc.exit hBt hBn hBA
  by_cases hxe : x ∈ S.exits B
  · -- `B` itself
    have h1 : S.lk x ∉ B := (mem_exits.1 hxe).2.2
    refine ⟨B, hBt, hBA, Finset.ext fun w => ?_⟩
    rw [Finset.mem_singleton]
    constructor
    · intro hw
      rcases hsub w hw with e | e
      · exact e
      · have h2 : w ∈ B := (mem_exits.1 hw).1
        rw [e] at h2
        exact absurd h2 h1
    · intro e
      rw [e]
      exact hxe
  · -- the exit is `lk x`: take the other side
    have hze : z = S.lk x := by
      rcases hsub z hz with e | e
      · rw [e] at hz
        exact absurd hz hxe
      · exact e
    rw [hze] at hz
    obtain ⟨h1, _, h3⟩ := mem_exits.1 hz
    rw [hlkx] at h3
    refine ⟨S.A \ B, TSet.compl h hBt, ?_, Finset.ext fun w => ?_⟩
    · intro e
      obtain ⟨b, hb⟩ := hBn
      have hbA : b ∈ S.A := hBt.1 hb
      rw [← e] at hbA
      exact (Finset.mem_sdiff.1 hbA).2 hb
    · rw [Finset.mem_singleton]
      constructor
      · intro hw
        obtain ⟨hw1, hw2, hw3⟩ := mem_exits.1 hw
        have hw4 : S.lk w ∈ B := by
          by_contra hn
          exact hw3 (Finset.mem_sdiff.2 ⟨hw2.2.1, hn⟩)
        have hw5 : S.lk (S.lk w) = w := h.lk2 w hw2.1
        have hw6 : S.lk (S.lk w) ∉ B := by
          rw [hw5]
          exact (Finset.mem_sdiff.1 hw1).2
        have hw7 : S.lk w ∈ S.exits B := mem_exits.2 ⟨hw4, Link.symm h hw2, hw6⟩
        rcases hsub _ hw7 with e | e
        · rw [e] at hw4
          exact absurd hw4 h3
        · exact hw5.symm.trans ((congrArg S.lk e).trans hlkx)
      · intro e
        rw [e]
        exact mem_exits.2 ⟨Finset.mem_sdiff.2 ⟨hx.1, h3⟩, hx,
          fun hn => (Finset.mem_sdiff.1 hn).2 h1⟩

/-! ## A label with enough values is the finest one -/

/-- If the label `f` has as many values as `euler_le` allows, then every label `g` is a function of
`f`. So the darts with one value of `f` form one boundary curve, and there is no need to say that a
curve is a cycle of walls. -/
theorem Lab.finest [DecidableEq α] (h : S.Glued) (hc : S.Conn)
    (flat : S.A.card + 12 ≤ 6 * (S.A.image f).card + 3 * S.W.card) (hf : S.Lab f)
    {g : D → β} (hg : S.Lab g) : ∀ x ∈ S.A, ∀ y ∈ S.A, f x = f y → g x = g y := by
  classical
  -- the pairs `(f, g)`
  obtain ⟨P, hP⟩ : ∃ P : Finset (α × β), P = S.A.image fun z => (f z, g z) := ⟨_, rfl⟩
  have h1 : 6 * P.card + 3 * S.W.card ≤ S.A.card + 12 := by
    rw [hP]
    exact euler_le h hc (hf.prod hg)
  have hmem : ∀ z ∈ S.A, (f z, g z) ∈ P := by
    intro z hz
    rw [hP]
    exact Finset.mem_image.2 ⟨z, hz, rfl⟩
  -- the projection to `f` is onto
  have h2 : P.image Prod.fst = S.A.image f := by
    ext a
    constructor
    · intro ha
      obtain ⟨p, hp, hpa⟩ := Finset.mem_image.1 ha
      rw [hP] at hp
      obtain ⟨z, hz, hzp⟩ := Finset.mem_image.1 hp
      exact Finset.mem_image.2 ⟨z, hz, (congrArg Prod.fst hzp).trans hpa⟩
    · intro ha
      obtain ⟨z, hz, hza⟩ := Finset.mem_image.1 ha
      exact Finset.mem_image.2 ⟨(f z, g z), hmem z hz, hza⟩
  -- so it is one to one
  have h3 : (P.image Prod.fst).card ≤ P.card := Finset.card_image_le
  have h4 : (P.image Prod.fst).card = P.card := by
    rw [h2] at h3 ⊢
    omega
  have h5 : Set.InjOn Prod.fst (P : Set (α × β)) := Finset.card_image_iff.1 h4
  intro x hx y hy hxy
  have h6 : (f x, g x) = (f y, g y) :=
    h5 (Finset.mem_coe.2 (hmem x hx)) (Finset.mem_coe.2 (hmem y hy)) hxy
  exact congrArg Prod.snd h6

end Reg
end VertexGuards
