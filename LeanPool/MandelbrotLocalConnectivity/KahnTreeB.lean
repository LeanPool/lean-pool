/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Topology.MetricSpace.Infsep
public import Mathlib.Topology.Separation.CompletelyRegular
public import LeanPool.MandelbrotLocalConnectivity.StarRotA
public import LeanPool.MandelbrotLocalConnectivity.AlignModel
public import LeanPool.MandelbrotLocalConnectivity.FirstStep
public import LeanPool.MandelbrotLocalConnectivity.KahnTreeBase
public import LeanPool.MandelbrotLocalConnectivity.NoTwins

/-! # Vertical and horizontal arcs of the superstable model

The fields `vert` and `last` of `AlignM.KahnTree` ([Kah06, Lemma 4.11 with 4.12, 4.13]; [Kah06,
Lemma 5.4, last step of the proof, and 4.9]; [Jas26a, A.5, "Vertical arcs"]) for the
superstable quadratic polynomials with their Hubbard trees `T`. The main theorems are `vert` and
`last`.

* `vert`. The coordinates `Ψ(x + iθ)` of the complement of `T` (`Un`) extend to the boundary. An
  arc off `T` is determined up to homotopy by the component of the angles of its disk where it
  lands
  (`Lf.hom`). The disk `D_1` of the critical value is a leaf of `T` (`leaf_tree`), so it has one
  such component (`uniq_one`). The lifts of a compact arc shrink (`shrink`; Koebe's theorem
  replaces the hyperbolic metric of [Jas26a, Lemma 2.9]), so some lift of a given vertical arc
  lands on `D_1` and is homotopic to an arc off `T` (`forward`). Every arc off `T` is an iterated
  lift of an
  arc off `T` at `D_1` (`backward`).
* `last`. The boundary angles of the disks are finitely many (`bd_fin`). An arc that avoids the
  rays at these angles is pushed along the rays into `T`; its interior goes into the disks or
  avoids them (`Un.retract`).

Accepted textbook hypotheses: `Annul.Schoenflies`, `BasinJordan`, `Prim.JordanFact`,
`Prim.ArcFact`, `Annul.ExtRiemann`, `Fib.Janiszewski`, `CaraExt`, and `ArcSystem` (only for
`last`). -/

@[expose] public section

section Part1

open Set Filter Topology Metric
open MLC.Thurston (z)

namespace MLC.KahnTreeB
open MLC.Prim

/-! ## 1. The disk of the critical value is a leaf of the tree -/

section Tree
variable {a : ℂ} {p : ℕ} {φ : Set ℂ → ℂ → ℂ} (M : Prim.Model a p φ) (hJ : JordanFact)
  (hAF : ArcFact)

local notation "⟦" x ", " y "⟧" => seg (fill a) φ x y

/-- the Hubbard tree, with the closed disks as `closure (U a i)`, `i : ℕ` -/
def Tr (a : ℂ) (φ : Set ℂ → ℂ → ℂ) : Set ℂ :=
  {w | (∃ i, w ∈ closure (U a i)) ∨ ∃ i, w ∈ seg (fill a) φ 0 (z a i)}

include M

lemma comp_V (i : ℕ) : Comp (fill a) (U a i) := U_comp M.pos M.per i
lemma V_fill {i : ℕ} {w : ℂ} (h : w ∈ closure (U a i)) : w ∈ fill a := M.cont.cl_sub (comp_V M i) h
lemma V_compact (i : ℕ) : IsCompact (closure (U a i)) :=
  M.cont.compact.of_isClosed_subset isClosed_closure fun _ h => V_fill M h
lemma z_V (i : ℕ) : z a i ∈ closure (U a i) := subset_closure (z_mem_U M.pos M.per i)
lemma zero_fill : (0 : ℂ) ∈ fill a := M.z_fill 0
lemma V_per (i : ℕ) : U a (i + p) = U a i := by unfold U; rw [z_per M.per]
lemma V_mod (i : ℕ) : U a (i % p) = U a i := by unfold U; rw [z_mod M.per]
lemma V_step {i : ℕ} {w : ℂ} (h : w ∈ closure (U a i)) : f a w ∈ closure (U a (i + 1)) := by
  have := U_image M.pos M.per M.cont.compact i 1 ⟨w, h, rfl⟩
  rwa [add_comm 1 i] at this

lemma V_onto (i : ℕ) : closure (U a (i + 1)) ⊆ f a '' closure (U a i) :=
  by
  have h1 : f a '' U a i = U a (i + 1) :=
    ((comp_V M i).image M.cont.compact).eq_of (comp_V M _)
      ⟨z a (i + 1),
        ⟨z a i, z_mem_U M.pos M.per _, (Function.iterate_succ_apply' _ _ _).symm⟩,
        z_mem_U M.pos M.per _⟩
  rw [← h1]
  exact
    closure_minimal (image_mono subset_closure) ((V_compact M i).image (f_cont a)).isClosed

lemma V_pre {i : ℕ} {w : ℂ} (h : f a w ∈ closure (U a (i + 1))) :
    w ∈ closure (U a i) ∨ -w ∈ closure (U a i) :=
  by
  obtain ⟨u, hu, h'⟩ := V_onto M i h
  rcases f_eq h' with h | h
  · exact Or.inl (h ▸ hu)
  · exact Or.inr (h ▸ hu)

include hAF
lemma segK {x y w : ℂ} (hx : x ∈ fill a) (hy : y ∈ fill a) (h : w ∈ ⟦x, y⟧) : w ∈ fill a :=
  M.seg_fill hAF hx hy h

/-- an arc with its ends in a closed component stays in it -/
lemma seg_V {W : Set ℂ} (hW : Comp (fill a) W) {x y w : ℂ} (hx : x ∈ closure W)
    (hy : y ∈ closure W) (h : w ∈ ⟦x, y⟧) : w ∈ closure W :=
  by
  have hK := M.cont.cl_sub hW
  obtain ⟨⟨γ, s, t, hst, hc, hi, rfl, rfl, e⟩, h2⟩ := M.cont.seg_spec hAF (hK hx) (hK hy)
  rw [← e] at h h2
  obtain ⟨r, hr, rfl⟩ := h
  exact
    M.cont.ordConn hW hc hi (fun r hr => h2.1 ⟨r, hr, rfl⟩) (left_mem_Icc.2 hst)
      (right_mem_Icc.2 hst) hx hy hr.1 hr.2

include hJ
lemma sym {x y : ℂ} (hx : x ∈ fill a) (hy : y ∈ fill a) : ⟦x, y⟧ = ⟦y, x⟧ :=
  (M.cont.seg_symm hJ hAF hx hy).symm

lemma tri {x y w u : ℂ} (hx : x ∈ fill a) (hy : y ∈ fill a) (hw : w ∈ fill a)
    (h : u ∈ ⟦x, y⟧) : u ∈ ⟦x, w⟧ ∨ u ∈ ⟦w, y⟧ :=
  M.cont.seg_triangle hJ hAF hx hw hy h

lemma sub1 {x y w : ℂ} (hx : x ∈ fill a) (hy : y ∈ fill a) (h : w ∈ ⟦x, y⟧) : ⟦x, w⟧ ⊆ ⟦x, y⟧ :=
  M.cont.seg_sub hJ hAF hx hy (M.left hAF hx hy) h
lemma sub2 {x y w : ℂ} (hx : x ∈ fill a) (hy : y ∈ fill a) (h : w ∈ ⟦x, y⟧) : ⟦w, y⟧ ⊆ ⟦x, y⟧ :=
  M.cont.seg_sub hJ hAF hx hy h (M.right hAF hx hy)

lemma tr0 {w : ℂ} (h : w ∈ Tr a φ) : ⟦0, w⟧ ⊆ Tr a φ := fun u hu => by
  rcases h with ⟨i, h⟩ | ⟨i, h⟩
  · rcases tri M hJ hAF (zero_fill M) (V_fill M h) (M.z_fill i) hu with h1 | h1
    · exact Or.inr ⟨i, h1⟩
    · exact Or.inl ⟨i, seg_V M hAF (comp_V M i) (z_V M i) h h1⟩
  · exact Or.inr ⟨i, sub1 M hJ hAF (zero_fill M) (M.z_fill i) h hu⟩

omit hJ in
lemma tr_fill {w : ℂ} (h : w ∈ Tr a φ) : w ∈ fill a := by
  rcases h with ⟨i, h⟩ | ⟨i, h⟩
  · exact V_fill M h
  · exact segK M hAF (zero_fill M) (M.z_fill i) h

/-- the tree is convex -/
lemma tr_seg {w w' : ℂ} (h : w ∈ Tr a φ) (h' : w' ∈ Tr a φ) : ⟦w, w'⟧ ⊆ Tr a φ := fun u hu => by
  have k := tr_fill M hAF h; have k' := tr_fill M hAF h'
  rcases tri M hJ hAF k k' (zero_fill M) hu with h1 | h1
  · rw [sym M hJ hAF k (zero_fill M)] at h1; exact tr0 M hJ hAF h h1
  · exact tr0 M hJ hAF h' h1

/-- no arc of the tree with its ends off the disk `e` meets this disk -/
def Leaf (a : ℂ) (φ : Set ℂ → ℂ → ℂ) (e : ℕ) : Prop :=
  ∀ c ∈ Tr a φ,
    ∀ c' ∈ Tr a φ,
      c ∉ closure (U a e) →
        c' ∉ closure (U a e) → ∀ q ∈ seg (fill a) φ c c', q ∉ closure (U a e)

variable (hd : ∀ i < p, ∀ j < p, i ≠ j → Disjoint (closure (U a i)) (closure (U a j)))
include hd

lemma count {k l : ℕ} (hk : k < p) (hl : l < p) (hkl : k ≠ l) {q : ℂ} (hq : q ∈ ⟦0, z a l⟧)
    (hq' : q ∈ closure (U a k)) :
    {i | i < p ∧ (⟦0, z a k⟧ ∩ closure (U a i)).Nonempty} ⊂
      {i | i < p ∧ (⟦0, z a l⟧ ∩ closure (U a i)).Nonempty} :=
  by
  have k0 := zero_fill M; have kk := M.z_fill k; have kl := M.z_fill l;
  have kq := V_fill M hq'
  have key : ∀ r ∈ ⟦0, z a k⟧, r ∈ ⟦0, q⟧ ∨ r ∈ closure (U a k) := fun r hr =>
    (tri M hJ hAF k0 kk kq hr).imp_right fun h => seg_V M hAF (comp_V M k) hq' (z_V M k) h
  refine (ssubset_iff_of_subset ?_).2 ⟨l, ⟨hl, z a l, M.right hAF k0 kl, z_V M l⟩, ?_⟩
  · rintro i ⟨hi, r, hr, hr'⟩
    refine ⟨hi, ?_⟩
    rcases key r hr with h | h
    · exact ⟨r, sub1 M hJ hAF k0 kl hq h, hr'⟩
    · obtain rfl : i = k := by by_contra hne; exact Set.disjoint_left.1 (hd i hi k hk hne) hr' h
      exact ⟨q, hq, hq'⟩
  · rintro ⟨-, r, hr, hr'⟩
    have h1 :=
      (key r hr).resolve_right fun h => Set.disjoint_left.1 (hd k hk l hl hkl) h hr'
    have kr := V_fill M hr'
    have h2 : q ∈ ⟦0, r⟧ :=
      (tri M hJ hAF k0 kl kr hq).resolve_right fun h =>
        Set.disjoint_left.1 (hd k hk l hl hkl) hq'
          (seg_V M hAF (comp_V M l) hr' (z_V M l) h)
    rw [sym M hJ hAF k0 kq] at h1; rw [sym M hJ hAF k0 kr] at h2
    have := M.cont.seg_antisymm hJ hAF kq k0 h1 h2
    exact Set.disjoint_left.1 (hd k hk l hl hkl) hq' (this ▸ hr')

lemma leaf_ex (hp : 2 ≤ p) : ∃ e, 0 < e ∧ e < p ∧ Leaf a φ e :=
  by
  have fin : ∀ l, {i | i < p ∧ (⟦0, z a l⟧ ∩ closure (U a i)).Nonempty}.Finite := fun l =>
    (finite_Iio p).subset fun i hi => hi.1
  obtain ⟨e, he, hmax⟩ :=
    (Finset.range p).exists_max_image
      (fun l => {i | i < p ∧ (⟦0, z a l⟧ ∩ closure (U a i)).Nonempty}.ncard)
      ⟨0, Finset.mem_range.2 M.pos⟩
  rw [Finset.mem_range] at he
  have k0 := zero_fill M
  have far : ∀ l < p, l ≠ e → ∀ q ∈ ⟦0, z a l⟧, q ∉ closure (U a e) :=
    fun l hl hle q hq hq' =>
    by
    have h1 := ncard_lt_ncard (count M hJ hAF hd he hl (Ne.symm hle) hq hq') (fin l)
    exact absurd (hmax l (Finset.mem_range.2 hl)) (not_le.2 h1)
  have e0 : e ≠ 0 := fun h =>
    far 1 (by omega) (by omega) 0 (M.left hAF k0 (M.z_fill 1)) (h ▸ z_V M 0)
  have far' : ∀ l, l % p ≠ e → ∀ q ∈ ⟦0, z a l⟧, q ∉ closure (U a e) := fun l hle q hq => by
    rw [← z_mod M.per l] at hq; exact far _ (Nat.mod_lt _ M.pos) hle q hq
  refine ⟨e, Nat.pos_of_ne_zero e0, he, fun c hc c' hc' hce hce' q hq => ?_⟩
  have h0 : ∀ c ∈ Tr a φ, c ∉ closure (U a e) → ∀ q ∈ ⟦0, c⟧, q ∉ closure (U a e) :=
    fun c hc hce q hq hq' => by
    have kc := tr_fill M hAF hc
    rcases hc with ⟨i, h⟩ | ⟨i, h⟩
    · have hie : i % p ≠ e := fun h' => hce (by rw [← h', V_mod M]; exact h)
      rcases tri M hJ hAF k0 kc (M.z_fill i) hq with h1 | h1
      · exact far' i hie q h1 hq'
      · have h2 := seg_V M hAF (comp_V M i) (z_V M i) h h1
        rw [← V_mod M] at h2
        exact Set.disjoint_left.1 (hd _ (Nat.mod_lt _ M.pos) e he hie) h2 hq'
    · by_cases hie : i % p = e
      · refine hce (seg_V M hAF (comp_V M e) hq' (z_V M e) ?_)
        have hz : z a e = z a i := by rw [← hie, z_mod M.per]
        rw [hz]
        have ki := M.z_fill i
        obtain ⟨h1, h2⟩ := M.cont.seg_split hJ hAF k0 ki (sub1 M hJ hAF k0 ki h hq)
        rcases h1 ▸ h with h3 | h3
        · have : q = c := by
            rw [sym M hJ hAF k0 (V_fill M hq')] at h3; rw [sym M hJ hAF k0 kc] at hq
            exact (M.cont.seg_antisymm hJ hAF (V_fill M hq') k0 h3 hq).symm
          rw [← this]; exact M.left hAF (V_fill M hq') ki
        · exact h3
      · exact far' i hie q (sub1 M hJ hAF k0 (M.z_fill i) h hq) hq'
  have kc := tr_fill M hAF hc; have kc' := tr_fill M hAF hc'
  rcases tri M hJ hAF kc kc' k0 hq with h1 | h1
  · rw [sym M hJ hAF kc k0] at h1; exact h0 c hc hce q h1
  · exact h0 c' hc' hce' q h1

omit hd in
/-- the image of the tree is in the tree -/
lemma tr_image {w : ℂ} (h : w ∈ Tr a φ) : f a w ∈ Tr a φ := by
  rcases h with ⟨i, h⟩ | ⟨i, h⟩
  · exact Or.inl ⟨_, V_step M h⟩
  · have h1 := (M.lemma_A_2b hJ hAF (zero_fill M) (M.z_fill i) fun _ => Or.inl rfl).2
    have h2 : f a w ∈ ⟦f a 0, f a (z a i)⟧ := h1 ▸ ⟨w, h, rfl⟩
    exact tr_seg M hJ hAF (Or.inl ⟨1, z_V M 1⟩) (Or.inl ⟨i + 1, V_step M (z_V M i)⟩) h2

omit hd in
/-- shortening an arc that leaves the disk `V e` -/
lemma short {e : ℕ} (h0 : (0 : ℂ) ∉ closure (U a e))
    (hn : ∀ x ∈ closure (U a e), -x ∉ closure (U a e)) {c q : ℂ} (hc : c ∈ fill a)
    (hce : c ∉ closure (U a e)) (hq : q ∈ closure (U a e)) :
    ∃ u ∈ ⟦q, c⟧,
      u ∉ closure (U a e) ∧ -u ∉ closure (U a e) ∧ (0 : ℂ) ∉ ⟦q, u⟧ ∧ q ∉ ⟦u, c⟧ :=
  by
  have kq := V_fill M hq
  obtain ⟨y, hy, -, hy'⟩ :=
    M.cont.seg_last hJ hAF kq hc (C := closure (U a e)) (v := q)
      (isClosed_closure.inter (M.cont.seg_spec hAF kq hc).1.isCompact.isClosed)
      ⟨hq, M.left hAF kq hc⟩
  have ky := V_fill M hy.1
  have hyc : y ≠ c := fun h => hce (h ▸ hy.1)
  have hy0 : y ≠ 0 := fun h => h0 (h ▸ hy.1)
  obtain ⟨η, h1, h2⟩ :=
    M.cont.seg_small hJ hAF ky hc (M.left hAF ky hc) (norm_pos_iff.2 hy0)
  obtain ⟨ε, h3, h4⟩ :=
    Metric.isOpen_iff.1 (isClosed_closure (s := U a e)).isOpen_compl (-y) (hn y hy.1)
  obtain ⟨u, hu, huy, hud⟩ := M.cont.seg_near hAF ky hc hyc (lt_min h1 h3)
  have hu' := sub2 M hJ hAF kq hc hy.2 hu
  have ku := segK M hAF kq hc hu'
  have hue : u ∉ closure (U a e) := fun h =>
    huy
      (hy' u ⟨h, hu'⟩
        (by
          obtain ⟨g1, g2⟩ := M.cont.seg_split hJ hAF kq hc hu'
          rcases g1 ▸ hy.2 with h | h
          · exact h
          · have := M.cont.seg_antisymm hJ hAF ky hc hu h
            rw [this]; exact M.right hAF kq ky))
  refine
    ⟨u, hu', hue, ?_, fun h => ?_, fun h =>
      hue (M.cont.seg_antisymm hJ hAF kq hc hu' h ▸ hq)⟩
  · refine h4 ?_
    rw [mem_ball, dist_neg_neg]; exact hud.trans_le (min_le_right _ _)
  · rcases tri M hJ hAF kq ku ky h with h | h
    · exact h0 (seg_V M hAF (comp_V M e) hq hy.1 h)
    · rw [sym M hJ hAF ky ku] at h
      have := h2 u hu (hud.trans_le (min_le_left _ _)) h
      rw [mem_ball, dist_zero_left] at this; exact lt_irrefl _ this

omit hd in
lemma leaf_step {e : ℕ} (h0 : (0 : ℂ) ∉ closure (U a e))
    (hn : ∀ x ∈ closure (U a e), -x ∉ closure (U a e)) (h : Leaf a φ (e + 1)) :
    Leaf a φ e := by
  intro c hc c' hc' hce hce' q hq hqe
  have kc := tr_fill M hAF hc; have kc' := tr_fill M hAF hc'; have kq := V_fill M hqe
  have tq : q ∈ Tr a φ := Or.inl ⟨e, hqe⟩
  obtain ⟨u, u1, u2, u3, u4, u5⟩ := short M hJ hAF h0 hn kc hce hqe
  obtain ⟨v, v1, v2, v3, v4, v5⟩ := short M hJ hAF h0 hn kc' hce' hqe
  have ku := segK M hAF kq kc u1; have kv := segK M hAF kq kc' v1
  have tu := tr_seg M hJ hAF tq hc u1; have tv := tr_seg M hJ hAF tq hc' v1
  have h1 : q ∈ ⟦u, v⟧ := by
    by_contra h2
    rcases tri M hJ hAF kc kc' ku hq with h | h
    · rw [sym M hJ hAF kc ku] at h; exact u5 h
    · exact (tri M hJ hAF ku kc' kv h).elim h2 v5
  have h2 : (0 : ℂ) ∉ ⟦u, v⟧ := fun h =>
    by
    rcases tri M hJ hAF ku kv kq h with h | h
    · rw [sym M hJ hAF ku kq] at h; exact u4 h
    · exact v4 h
  have h3 := (M.lemma_A_2b hJ hAF ku kv fun h => (h2 h).elim).2
  exact
    h _ (tr_image M hJ hAF tu) _ (tr_image M hJ hAF tv) (fun h => (V_pre M h).elim u2 u3)
      (fun h => (V_pre M h).elim v2 v3) (f a q) (h3 ▸ ⟨q, h1, rfl⟩) (V_step M hqe)

/-- **The disk of the critical value is a leaf of the tree.** -/
theorem leaf_one (hp : 2 ≤ p)
    (hn : ∀ i < p, i ≠ 0 → ∀ x ∈ closure (U a i), -x ∉ closure (U a i)) : Leaf a φ 1 :=
  by
  obtain ⟨e, h1, h2, h3⟩ := leaf_ex M hJ hAF hd hp
  have : ∀ k < e, Leaf a φ (e - k) := fun k => by
    induction k with
    | zero => exact fun _ => h3
    | succ k ih =>
      intro hk
      have h4 := ih (by omega)
      rw [show e - k = e - (k + 1) + 1 by omega] at h4
      have h5 : e - (k + 1) < p := by omega
      have h6 : e - (k + 1) ≠ 0 := by omega
      exact
        leaf_step M hJ hAF (fun h => Set.disjoint_left.1 (hd _ h5 0 M.pos h6) h (z_V M 0))
          (hn _ h5 h6) h4
  simpa [show e - (e - 1) = 1 by omega] using this (e - 1) (by omega)

end Tree

/-! ## 2. The tree of `AlignModel` -/

section Bridge
variable {a : ℂ} {p : ℕ} [NeZero p] {φ : Set ℂ → ℂ → ℂ} (M : Prim.Model a p φ)
  (H : Height.Model a p)
include M H

omit [NeZero p] in
lemma U_eq {i : ℕ} (hi : i < p) : U a i = AlignM.UU a p i :=
  by
  have hBU :
    ∀ j,
      ∀ w ∈ interior (fill a),
        w ∈ AlignM.BB a p j ∨ w ∉ closure (AlignM.BB a p j) ∨ p ≤ j :=
    by
    intro j w hw
    rcases Nat.lt_or_ge j p with hj | hj
    swap; · exact Or.inr (Or.inr hj)
    obtain ⟨k, hk⟩ := M.attr w hw
    have hk' : w ∈ AlignM.BB a p (k % p) :=
      by
      have : z a k = (f a)^[k % p] 0 := (z_mod M.per k).symm
      rw [this] at hk
      exact hk.congr fun n => by rw [mul_comm]
    by_cases h : k % p = j
    · exact Or.inl (h ▸ hk')
    · refine Or.inr (Or.inl fun hcl => ?_)
      obtain ⟨v, hv, hv'⟩ :=
        mem_closure_iff.1 hcl _ (AlignM.BB_open H.per (Nat.mod_lt k M.pos)) hk'
      have h1 := tendsto_nhds_unique hv hv'
      refine
        Set.disjoint_left.1 (H.disj _ (Nat.mod_lt k M.pos) _ hj h)
          (subset_closure (mem_connectedComponentIn (AlignM.cen_mem H.per _))) ?_
      rw [h1]; exact subset_closure (mem_connectedComponentIn (AlignM.cen_mem H.per j))
  have hz : z a i ∈ interior (fill a) := z_int M.pos M.per i
  refine
    Subset.antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hz) ?_)
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (AlignM.cen_mem H.per i)) ?_)
  · have h1 : U a i ⊆ interior (fill a) := connectedComponentIn_subset _ _
    refine
      isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
        (AlignM.BB_open H.per hi)
        ⟨z a i, mem_connectedComponentIn hz, AlignM.cen_mem H.per i⟩ ?_
    rintro w ⟨hw, hw'⟩
    rcases hBU i w (h1 hw') with h | h | h
    · exact h
    · exact (h hw).elim
    · omega
  · intro w hw
    have hsub : AlignM.BB a p i ⊆ fill a := fun w hw =>
      by
      obtain ⟨ε, h1, h2⟩ := super_attr M.pos M.per i
      obtain ⟨n, hn⟩ := (hw.eventually (ball_mem_nhds _ h1)).exists
      have h3 : ∀ k, (f a)^[k] w ∈ fill a → w ∈ fill a := fun k => by
        induction k with
        | zero => exact id
        | succ k ih => rw [Function.iterate_succ_apply']; exact fun h => ih (fill_iff.1 h)
      exact h3 _ (h2 _ hn).1
    exact
      mem_interior.2 ⟨_, hsub, AlignM.BB_open H.per hi, connectedComponentIn_subset _ _ hw⟩

lemma V_eq (i : ZMod p) : AlignM.DD a p i = closure (U a i.val) := by rw [U_eq M H i.val_lt]; rfl

lemma V_eq' (i : ℕ) : closure (U a i) = AlignM.DD a p (i : ZMod p) := by
  rw [V_eq M H, ZMod.val_natCast, V_mod M]

omit [NeZero p] in
lemma V_disj : ∀ i < p, ∀ j < p, i ≠ j → Disjoint (closure (U a i)) (closure (U a j)) :=
  fun i hi j hj hij => by rw [U_eq M H hi, U_eq M H hj]; exact H.disj i hi j hj hij

variable (hJ : JordanFact) (hAF : ArcFact)
include hJ hAF

lemma tr_eq : AlignM.tree a p φ = Tr a φ := by
  ext w
  simp only [AlignM.tree, mem_union, mem_iUnion]
  constructor
  · rintro (⟨i, h⟩ | ⟨i, _, j, _, h⟩)
    · exact Or.inl ⟨_, V_eq M H i ▸ h⟩
    · exact tr_seg M hJ hAF (Or.inl ⟨i, z_V M i⟩) (Or.inl ⟨j, z_V M j⟩) h
  · rintro (⟨i, h⟩ | ⟨i, h⟩)
    · exact Or.inl ⟨_, V_eq' M H i ▸ h⟩
    · exact Or.inr ⟨0, M.pos, i % p, Nat.mod_lt _ M.pos, by rw [z_mod M.per]; exact h⟩

variable (hS : Annul.Schoenflies) (hBJ : AlignM.BasinJordan)
include hS hBJ

theorem leaf_tree (hp : 2 ≤ p) :
    ∀ c ∈ AlignM.tree a p φ,
      ∀ c' ∈ AlignM.tree a p φ,
        c ∉ AlignM.DD a p 1 →
          c' ∉ AlignM.DD a p 1 →
            ∀ q ∈ seg (fill a) φ c c', q ∈ AlignM.tree a p φ \ AlignM.DD a p 1 :=
  by
  have h :=
    leaf_one M hJ hAF (V_disj M H) hp fun i hi h0 x hx =>
      by
      rw [V_eq' M H] at hx ⊢
      exact
        AlignM.neg_disj hS hBJ H
          (fun h => h0 (by simpa [ZMod.val_natCast_of_lt hi] using congrArg ZMod.val h)) hx
  have e1 : closure (U a 1) = AlignM.DD a p 1 := by simpa using V_eq' M H 1
  rw [Leaf, e1, ← tr_eq M H hJ hAF] at h
  exact fun c hc c' hc' k k' q hq =>
    ⟨by rw [tr_eq M H hJ hAF] at hc hc' ⊢; exact tr_seg M hJ hAF hc hc' hq,
      h c hc c' hc' k k' q hq⟩

end Bridge

end MLC.KahnTreeB

end Part1

section Part2

open Set Filter Topology Metric
open scoped unitInterval

namespace MLC.KahnTreeB
open MLC.AmpFinal (Proper Hom)
open MLC.AlignM

/-! ## 3. Vertical arcs in the plane -/

section Vert
variable {D : Set ℂ}

/-- a vertical arc: a path from the closed set `D` to `∞`, as a function on `[0,1)` -/
structure VA (D : Set ℂ) (γ : ℝ → ℂ) : Prop where
  cont : ContinuousOn γ (Ico 0 1)
  zero : γ 0 ∈ D
  avoid : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ D
  top : ∀ R : ℝ, ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t < δ → R < ‖γ t‖

/-- a homotopy of vertical arcs -/
structure VL (D : Set ℂ) (K : ℝ × ℝ → ℂ) : Prop where
  cont : ContinuousOn K (Icc 0 1 ×ˢ Ico 0 1)
  zero : ∀ s ∈ Icc (0 : ℝ) 1, K (s, 0) ∈ D
  avoid : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, K (s, t) ∉ D
  top : ∀ R : ℝ, ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t < δ → R < ‖K (s, t)‖

/-- a homotopy of vertical arcs whose lower ends only tend to `D` -/
structure VO (D : Set ℂ) (K : ℝ × ℝ → ℂ) : Prop where
  cont : ContinuousOn K (Icc 0 1 ×ˢ Ioo 0 1)
  avoid : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, K (s, t) ∉ D
  src :
    ∀ O,
      IsOpen O →
        D ⊆ O → ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, t < δ → K (s, t) ∈ O
  top :
    ∀ R : ℝ, ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t < δ → R < ‖K (s, t)‖

/-- the holes: `D` and `∞` -/
def Fs (D : Set ℂ) : Set Sph := (↑) '' D ∪ {OnePoint.infty}

lemma coe_Fs {z : ℂ} : (z : Sph) ∈ Fs D ↔ z ∈ D := by simp [Fs]
lemma infty_Fs : (OnePoint.infty : Sph) ∈ Fs D := Or.inr rfl

lemma VL.slice {K : ℝ × ℝ → ℂ} (h : VL D K) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    VA D fun t => K (s, t) :=
  ⟨h.cont.comp (by fun_prop) fun _ ht => ⟨hs, ht⟩, h.zero s hs, h.avoid s hs, fun R => by
    obtain ⟨δ, h1, h2⟩ := h.top R; exact ⟨δ, h1, h2 s hs⟩⟩

/-- the extension to `t = 1` -/
noncomputable def cap (K : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : Sph :=
  if q.2 < 1 then ((K q : ℂ) : Sph) else OnePoint.infty

lemma VL.cap_cont {K : ℝ × ℝ → ℂ} (h : VL D K) :
    ContinuousOn (cap K) (Icc 0 1 ×ˢ Icc 0 1) :=
  by
  rintro ⟨s, t⟩ ⟨hs, ht⟩
  rcases lt_or_eq_of_le ht.2 with h1 | h1
  · have h2 : ContinuousWithinAt (fun q => ((K q : ℂ) : Sph)) (Icc 0 1 ×ˢ Icc 0 1) (s, t) :=
      by
      refine OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt ?_
      refine (h.cont (s, t) ⟨hs, ht.1, h1⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds ((isOpen_Iio.preimage continuous_snd).mem_nhds h1)] with
        q hq hq'
      exact ⟨hq.1, hq.2.1, hq'⟩
    refine h2.congr_of_eventuallyEq ?_ (ite_eq_left h1)
    filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_Iio.preimage continuous_snd).mem_nhds h1)] with
      q hq
    exact ite_eq_left hq
  · obtain rfl : t = 1 := h1
    have h0 : cap K (s, 1) = OnePoint.infty := ite_eq_right (lt_irrefl _)
    rw [ContinuousWithinAt, h0, tendsto_def]
    intro O hO
    obtain ⟨U, hU, hUo, hU'⟩ := mem_nhds_iff.1 hO
    have h2 := (OnePoint.isOpen_iff_of_mem hU').1 hUo
    obtain ⟨R, hR⟩ := h2.2.isBounded.subset_closedBall 0
    obtain ⟨δ, h3, h4⟩ := h.top R
    have h5 : {q : ℝ × ℝ | max (1 - δ) 0 < q.2} ∈ 𝓝 (s, (1 : ℝ)) :=
      (isOpen_Ioi.preimage continuous_snd).mem_nhds
        (max_lt (by linarith) one_pos : max (1 - δ) 0 < (1 : ℝ))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h5] with q hq hq'
    have h6 : max (1 - δ) 0 < q.2 := hq'
    rw [max_lt_iff] at h6
    refine hU ?_
    by_cases h7 : q.2 < 1
    · rw [cap, ite_eq_left h7]
      by_contra h8
      have h9 := hR (show K q ∈ ((↑) ⁻¹' U : Set ℂ)ᶜ from h8)
      rw [mem_closedBall_zero_iff] at h9
      exact absurd (h4 q.1 hq.1 q.2 ⟨h6.2, h7⟩ (by linarith)) (not_lt.2 h9)
    · rw [cap, ite_eq_right h7]; exact hU'

lemma VA.const {γ : ℝ → ℂ} (h : VA D γ) : VL D fun q => γ q.2 :=
  ⟨h.cont.comp (by fun_prop) fun _ hq => hq.2, fun _ _ => h.zero, fun _ _ => h.avoid, fun R => by
    obtain ⟨δ, h1, h2⟩ := h.top R; exact ⟨δ, h1, fun _ _ => h2⟩⟩

lemma VA.congr {γ γ' : ℝ → ℂ} (h : VA D γ) (e : EqOn γ γ' (Ico 0 1)) : VA D γ' :=
  ⟨h.cont.congr fun t ht => (e ht).symm, e ⟨le_rfl, one_pos⟩ ▸ h.zero, fun t ht =>
    e (Ioo_subset_Ico_self ht) ▸ h.avoid t ht, fun R => by
    obtain ⟨δ, h1, h2⟩ := h.top R
    exact ⟨δ, h1, fun t ht hd => e (Ioo_subset_Ico_self ht) ▸ h2 t ht hd⟩⟩

/-- the vertical arc on the sphere -/
noncomputable def va (γ : ℝ → ℂ) (h : VA D γ) : C(I, Sph) :=
  pathOf (fun t => cap (fun q => γ q.2) (0, t))
    (h.const.cap_cont.comp (by fun_prop) fun _ ht => ⟨i0, ht⟩)

lemma va_of {γ : ℝ → ℂ} (h : VA D γ) {t : I} (ht : (t : ℝ) < 1) : va γ h t = γ t :=
  ite_eq_left (by exact ht)
lemma va_one {γ : ℝ → ℂ} (h : VA D γ) : va γ h 1 = OnePoint.infty := ite_eq_right (lt_irrefl _)
lemma va_zero {γ : ℝ → ℂ} (h : VA D γ) : va γ h 0 = γ 0 := va_of h one_pos

lemma va_congr {γ γ' : ℝ → ℂ} (h : VA D γ) (h' : VA D γ') (e : EqOn γ γ' (Ico 0 1)) :
    va γ h = va γ' h' := by
  ext t
  rcases lt_or_eq_of_le t.property.2 with h1 | h1
  · rw [va_of h h1, va_of h' h1, e ⟨t.property.1, h1⟩]
  · obtain rfl : t = 1 := Subtype.ext h1
    rw [va_one, va_one]

lemma va_proper {γ : ℝ → ℂ} (h : VA D γ) : Proper (Fs D) (va γ h) :=
  ⟨by rw [va_zero]; exact coe_Fs.2 h.zero, by rw [va_one]; exact infty_Fs, fun t h0 h1 =>
    by
    have h2 : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 fun h => h1 (Subtype.ext h)
    rw [va_of h h2, coe_Fs];
    exact h.avoid t ⟨lt_of_le_of_ne t.property.1 fun h => h0 (Subtype.ext h.symm), h2⟩⟩

/-- a homotopy of vertical arcs is a homotopy in the sense of `AmpFinal` -/
lemma VL.hom {K : ℝ × ℝ → ℂ} (h : VL D K) {γ γ' : ℝ → ℂ} (hγ : VA D γ) (hγ' : VA D γ')
    (h0 : ∀ t ∈ Ico (0 : ℝ) 1, K (0, t) = γ t) (h1 : ∀ t ∈ Ico (0 : ℝ) 1, K (1, t) = γ' t) :
    Hom (Fs D) (va γ hγ) (va γ' hγ') :=
  by
  have h2 : LHtp (Fs D) (cap K) :=
    ⟨h.cap_cont, fun s hs t ht => by
      rw [cap, ite_eq_left ht.2, coe_Fs]
      exact h.avoid s hs t ht, fun s hs => by
      rw [cap, ite_eq_left (by exact one_pos), coe_Fs]; exact h.zero s hs, fun s hs => by
      rw [cap, ite_eq_right (lt_irrefl _)]; exact infty_Fs⟩
  refine h2.hom (fun t ht => ?_) fun t ht => ?_ <;> rw [op_of ht] <;>
    rcases lt_or_eq_of_le ht.2 with h3 | h3
  · rw [va_of hγ h3, cap, ite_eq_left h3, h0 t ⟨ht.1, h3⟩]
  · subst h3; exact (ite_eq_right (lt_irrefl _)).trans (va_one hγ).symm
  · rw [va_of hγ' h3, cap, ite_eq_left h3, h1 t ⟨ht.1, h3⟩]
  · subst h3; exact (ite_eq_right (lt_irrefl _)).trans (va_one hγ').symm

/-- a vertical arc of the sphere in the plane -/
lemma va_dn {a : C(I, Sph)} (h : Proper (Fs D) a) (h0 : a 0 ∈ ((↑) '' D : Set Sph))
    (h1 : a 1 = OnePoint.infty) : ∃ hv : VA D (fun t => dn (op a t)), va _ hv = a :=
  by
  have hne : ∀ t ∈ Ico (0 : ℝ) 1, op a t ≠ OnePoint.infty := fun t ht h' =>
    by
    rcases eq_or_lt_of_le ht.1 with h2 | h2
    · rw [← h2, op_zero] at h'; rw [h'] at h0; exact OnePoint.infty_notMem_image_coe h0
    · exact proper_op h ⟨h2, ht.2⟩ (h' ▸ infty_Fs)
  have hv : VA D (fun t => dn (op a t)) :=
    by
    refine
      ⟨dn_cont.comp (op_cont a).continuousOn fun t ht => hne t ht, ?_, fun t ht h' => ?_,
        fun R => ?_⟩
    · obtain ⟨z, hz, h2⟩ := h0
      simp only [op_zero, ← h2, dn_coe]; exact hz
    · exact proper_op h ht (coe_dn (hne t (Ioo_subset_Ico_self ht)) ▸ coe_Fs.2 h')
    · have h2 : ((↑) '' closedBall (0 : ℂ) R : Set Sph)ᶜ ∈ 𝓝 (op a 1) :=
        by
        rw [op_one, h1]
        exact
          (OnePoint.isClosed_image_coe.2
                ⟨isClosed_closedBall, isCompact_closedBall _ _⟩).isOpen_compl.mem_nhds
            OnePoint.infty_notMem_image_coe
      obtain ⟨δ, h3, h4⟩ := Metric.mem_nhds_iff.1 ((op_cont a).continuousAt h2)
      refine ⟨δ, h3, fun t ht hd => ?_⟩
      by_contra! h5
      refine
        h4
          (show t ∈ ball 1 δ by
            rw [mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [ht.2])];
            exact hd)
          ⟨dn (op a t), mem_closedBall_zero_iff.2 h5,
            coe_dn (hne t (Ioo_subset_Ico_self ht))⟩
  refine ⟨hv, ContinuousMap.ext fun t => ?_⟩
  rcases lt_or_eq_of_le t.property.2 with h2 | h2
  · rw [va_of hv h2, coe_dn (hne t ⟨t.property.1, h2⟩), op_coe]
  · obtain rfl : t = 1 := Subtype.ext h2
    rw [va_one, h1]

variable {C : Type*} [TopologicalSpace C] {N : Set ℂ} {e : C × ℝ → ℂ} {θ : ℂ → C}
  {r : ℂ → ℝ} (X : Collar D N e θ r)
include X

lemma slide_VA {γ : ℝ → ℂ} (h : VA D γ) {t₀ : ℝ} (h0 : 0 < t₀) (h1 : t₀ < 1)
    (hN : ∀ t ∈ Ioc 0 t₀, γ t ∈ N \ D) : VL D (slide e θ r γ t₀) :=
  by
  obtain ⟨a1, a2⟩ := X.slide_landed h.cont h.zero h.avoid h0 h1 hN
  refine ⟨a1, a2, fun s hs t ht => ?_, fun R => ?_⟩
  · unfold slide; split_ifs with h2
    · exact
        (X.e_pos _ _
            (comb_mem hs (X.r_pos _ (hN _ ⟨ht.1, h2⟩))
              (div_mem (X.r_pos _ (hN _ ⟨h0, le_rfl⟩)) ht.1 h2))).2
    · exact h.avoid t ht
  · obtain ⟨δ, h2, h3⟩ := h.top R
    refine ⟨min δ (1 - t₀), lt_min h2 (by linarith), fun s hs t ht hd => ?_⟩
    rw [slide_far _ (by have := hd.trans_le (min_le_right _ _); linarith)]
    exact h3 t ht (hd.trans_le (min_le_left _ _))

/--
two vertical arcs that agree after a time before which they stay in the collar are homotopic
-/
theorem hom_slide {γ γ' : ℝ → ℂ} (h : VA D γ) (h' : VA D γ') {t₀ : ℝ} (h0 : 0 < t₀)
    (h1 : t₀ < 1) (hN : ∀ t ∈ Ioc 0 t₀, γ t ∈ N \ D) (hN' : ∀ t ∈ Ioc 0 t₀, γ' t ∈ N \ D)
    (he : ∀ t ∈ Ico t₀ 1, γ t = γ' t) : Hom (Fs D) (va γ h) (va γ' h') :=
  by
  have k := slide_VA X h h0 h1 hN
  have k' := slide_VA X h' h0 h1 hN'
  have z :
    ∀ {γ : ℝ → ℂ},
      VA D γ →
        (∀ t ∈ Ioc 0 t₀, γ t ∈ N \ D) →
          ∀ t ∈ Ico (0 : ℝ) 1, slide e θ r γ t₀ (0, t) = γ t :=
    fun {γ} h hN t ht => by
    unfold slide; split_ifs with h2
    · simp only [zero_mul, max_eq_left ht.1, sub_zero, one_mul, add_zero]
      refine X.right _ ?_
      rcases eq_or_lt_of_le ht.1 with h3 | h3
      · rw [← h3]; exact X.land_mem h.cont h.zero h.avoid
      · exact sub_int (hN t ⟨h3, h2⟩)
    · rfl
  have e1 : ∀ t ∈ Ico (0 : ℝ) 1, slide e θ r γ t₀ (1, t) = slide e θ r γ' t₀ (1, t) :=
    fun t ht => by
    unfold slide; split_ifs with h2
    · simp [max_eq_right h2, he t₀ ⟨le_rfl, h1⟩]
    · exact he t ⟨(not_le.1 h2).le, ht.2⟩
  exact
    (k.hom h (k.slice i1) (z h hN) fun _ _ => rfl).trans
      (k'.hom h' (k.slice i1) (z h' hN') fun t ht => (e1 t ht).symm).symm

/-- landing is not needed for homotopies of vertical arcs -/
theorem VO.hom {K : ℝ × ℝ → ℂ} (h : VO D K) {γ γ' : ℝ → ℂ} (hγ : VA D γ) (hγ' : VA D γ')
    (h0 : ∀ t ∈ Ioo (0 : ℝ) 1, K (0, t) = γ t) (h1 : ∀ t ∈ Ioo (0 : ℝ) 1, K (1, t) = γ' t) :
    Hom (Fs D) (va γ hγ) (va γ' hγ') :=
  by
  obtain ⟨O, o1, o2, o3⟩ := X.nhd 1 one_pos
  obtain ⟨δ, d1, d2⟩ := h.src O o1 o2
  set t₀ := min (δ / 2) (1 / 2) with ht₀
  have p0 : 0 < t₀ := by positivity
  have p1 : t₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have p2 : ∀ t ∈ Ioc 0 t₀, t ∈ Ioo (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans_lt p1⟩
  have hN : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc 0 t₀, K (s, t) ∈ N \ D := fun s hs t ht =>
    by
    have h2 := h.avoid s hs t (p2 t ht)
    exact
      ⟨(o3 _ ⟨d2 s hs t (p2 t ht) (by linarith [ht.2, min_le_left (δ / 2) (1 / 2)]), h2⟩).1,
        h2⟩
  have F := X.slide_family h.cont p0 p1 fun s hs => hN s hs _ ⟨p0, le_rfl⟩
  have k := slide_VA X hγ p0 p1 fun t ht => h0 t (p2 t ht) ▸ hN 0 i0 t ht
  have k' := slide_VA X hγ' p0 p1 fun t ht => h1 t (p2 t ht) ▸ hN 1 i1 t ht
  have m : VL D fun q : ℝ × ℝ => slide e θ r (fun t => K (q.1, t)) t₀ (1, q.2) :=
    by
    refine ⟨F, fun s hs => ?_, fun s hs t ht => ?_, fun R => ?_⟩
    · exact
        (X.slide_land (γ := fun t => K (s, t))
            (h.cont.comp (by fun_prop) fun t ht => ⟨hs, ht⟩) p0 p1
            (hN s hs _ ⟨p0, le_rfl⟩)).2
    · unfold slide; split_ifs with h2
      · exact
          (X.e_pos _ _
              (comb_mem i1 (X.r_pos _ (hN s hs _ ⟨ht.1, h2⟩))
                (div_mem (X.r_pos _ (hN s hs _ ⟨p0, le_rfl⟩)) ht.1 h2))).2
      · exact h.avoid s hs t ht
    · obtain ⟨δ, h2, h3⟩ := h.top R
      refine ⟨min δ (1 - t₀), lt_min h2 (by linarith), fun s hs t ht hd => ?_⟩
      rw [slide_far _ (by have := hd.trans_le (min_le_right _ _); linarith)]
      exact h3 s hs t ht (hd.trans_le (min_le_left _ _))
  have z :
    ∀ {γ : ℝ → ℂ},
      VA D γ →
        (∀ t ∈ Ioc 0 t₀, γ t ∈ N \ D) →
          ∀ t ∈ Ico (0 : ℝ) 1, slide e θ r γ t₀ (0, t) = γ t :=
    fun {γ} h hN t ht => by
    unfold slide; split_ifs with h2
    · simp only [zero_mul, max_eq_left ht.1, sub_zero, one_mul, add_zero]
      refine X.right _ ?_
      rcases eq_or_lt_of_le ht.1 with h3 | h3
      · rw [← h3]; exact X.land_mem h.cont h.zero h.avoid
      · exact sub_int (hN t ⟨h3, h2⟩)
    · rfl
  have g :
    ∀ {γ : ℝ → ℂ} {s : ℝ},
      (∀ t ∈ Ioo (0 : ℝ) 1, K (s, t) = γ t) →
        ∀ t ∈ Ico (0 : ℝ) 1,
          slide e θ r γ t₀ (1, t) = slide e θ r (fun t => K (s, t)) t₀ (1, t) :=
    fun {γ s} h t ht => by
    unfold slide; split_ifs with h2
    · simp [max_eq_right h2, h t₀ ⟨p0, p1⟩]
    · exact (h t ⟨p0.trans (not_le.1 h2), ht.2⟩).symm
  exact
    ((k.hom hγ (m.slice i0) (z hγ fun t ht => h0 t (p2 t ht) ▸ hN 0 i0 t ht) (g h0)).trans
          (m.hom (m.slice i0) (m.slice i1) (fun _ _ => rfl) fun _ _ => rfl)).trans
      (k'.hom hγ' (m.slice i1) (z hγ' fun t ht => h1 t (p2 t ht) ▸ hN 1 i1 t ht)
          (g h1)).symm

end Vert
end MLC.KahnTreeB

end Part2

section Part3

open Set Filter Topology Metric
open MLC.Thurston (z)

namespace MLC.KahnTreeB
open MLC.Prim MLC.AlignM

/-! ## 4. Lifts of a compact path shrink -/

section Shrink
variable {a : ℂ}

lemma grow {w : ℂ} {B : ℝ} (hB : ‖a‖ + 2 ≤ B) (h : B < ‖w‖) : B < ‖f a w‖ := by
  have h1 : f a w = w ^ 2 + a := rfl
  have h2 : ‖w ^ 2‖ ≤ ‖f a w‖ + ‖a‖ := by
    have : w ^ 2 = f a w - a := by rw [h1]; ring
    rw [this]; exact norm_sub_le _ _
  rw [norm_pow] at h2
  nlinarith [norm_nonneg a, norm_nonneg w]

/-- a point whose orbit returns infinitely often to a bounded set is in the filled Julia set
-/
lemma fill_of_freq {w x : ℂ} {R : ℝ} (h : ∃ᶠ n in atTop, (f a)^[n] w ∈ ball x R) :
    w ∈ fill a := by
  by_contra hw
  set B := max (‖a‖ + 2) (‖x‖ + R)
  have h1 : ∃ n, B < ‖(f a)^[n] w‖ := by
    by_contra! h2
    refine hw ?_
    change Bornology.IsBounded (range fun n : ℕ => (f a)^[n] w)
    exact isBounded_iff_forall_norm_le.2 ⟨B, by rintro _ ⟨n, rfl⟩; exact h2 n⟩
  obtain ⟨n, hn⟩ := h1
  have h2 : ∀ k, B < ‖(f a)^[k + n] w‖ := fun k => by
    induction k with
    | zero => simpa using hn
    | succ k ih =>
      rw [show k + 1 + n = (k + n) + 1 by omega, Function.iterate_succ_apply']
      exact grow (le_max_left _ _) ih
  obtain ⟨m, hm, hm'⟩ := (frequently_atTop.1 h) n
  have h3 := h2 (m - n)
  rw [Nat.sub_add_cancel hm] at h3
  have h4 : ‖(f a)^[m] w‖ < ‖x‖ + R :=
    by
    have h5 := norm_sub_norm_le ((f a)^[m] w) x
    have := mem_ball_iff_norm.1 hm'
    linarith
  exact absurd (h3.trans h4) (not_lt.2 (le_max_right _ _))

/-- an inverse branch on a disk off the critical orbit -/
structure Br (a : ℂ) (n : ℕ) (c : ℂ) (R : ℝ) (y : ℂ) (G : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ G (ball c R)
  right : ∀ w ∈ ball c R, (f a)^[n] (G w) = w
  val : G c = y

lemma Br.inj {n : ℕ} {c y : ℂ} {R : ℝ} {G : ℂ → ℂ} (h : Br a n c R y G) :
    InjOn G (ball c R) := fun u hu v hv e => by rw [← h.right u hu, ← h.right v hv, e]

lemma br_exists {n : ℕ} {c y : ℂ} {R : ℝ} (hR : 0 < R)
    (hc : ∀ j, 1 ≤ j → (f a)^[j] 0 ∉ ball c R) (hy : (f a)^[n] y = c) :
    ∃ G, Br a n c R y G :=
  by
  obtain ⟨G, h1, h2, h3⟩ :=
    Quad.NT.exists_inverse_branch a hR n y (fun j h _ => hc j h) (hy ▸ mem_ball_self hR)
  exact ⟨G, h1, h2, hy ▸ h3⟩

/-- the derivative of a branch, from the derivative of the iterate -/
lemma Br.deriv {n : ℕ} {c y : ℂ} {R : ℝ} {G : ℂ → ℂ} (h : Br a n c R y G) {w : ℂ}
    (hw : w ∈ ball c R) : deriv G w * deriv (f a)^[n] (G w) = 1 :=
  by
  have h1 := (h.diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
  have hd : Differentiable ℂ (f a)^[n] :=
    by
    have : Differentiable ℂ (f a) := by unfold f; fun_prop
    exact this.iterate n
  have h2 := (hd (G w)).hasDerivAt.comp w h1
  have h3 : HasDerivAt (fun w => w) 1 w := hasDerivAt_id w
  have h4 : ((f a)^[n] ∘ G) =ᶠ[𝓝 w] fun w => w := by
    filter_upwards [isOpen_ball.mem_nhds hw] with v hv using h.right v hv
  rw [mul_comm]; exact (h2.congr_of_eventuallyEq h4.symm).unique h3

/--
**Expansion at the Julia set**: for `y` in it, `(P^n)'(y)` is large if `P^n(y)` is a given point
off the critical orbit.
-/
lemma expand (hc : IsCompact (fill a)) {x : ℂ} {R : ℝ} (hR : 0 < R)
    (hx : ∀ j, 1 ≤ j → (f a)^[j] 0 ∉ ball x R) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ y ∈ frontier (fill a), (f a)^[n] y = x → ‖deriv (f a)^[n] y‖⁻¹ < δ :=
  by
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨ν, hν, h1⟩ := extraction_of_frequently_atTop hcon
  push Not at h1
  choose y y1 y2 y3 using h1
  obtain ⟨y₀, hy₀, ψ, hψ, hlim⟩ :=
    (hc.of_isClosed_subset isClosed_frontier hc.isClosed.frontier_subset).tendsto_subseq y1
  have key : ∀ k, ball (y k) (R * δ / 4) ⊆ (f a)^[ν k] ⁻¹' ball x R := fun k =>
    by
    obtain ⟨G, hG⟩ := br_exists hR hx (y2 k)
    have h2 := hG.deriv (mem_ball_self hR)
    rw [hG.val] at h2
    have h3 : ‖deriv G x‖ = ‖deriv (f a)^[ν k] (y k)‖⁻¹ := by
      rw [eq_inv_of_mul_eq_one_left h2, norm_inv]
    have h4 := Chart.Koebe.quarter _root_.MLC.koebe hR hG.diff hG.inj
    rw [hG.val, h3] at h4
    intro w hw
    obtain ⟨v, hv, rfl⟩ := h4 (ball_subset_ball (by have := y3 k; gcongr) hw)
    rw [mem_preimage, hG.right v hv]; exact hv
  have h2 : ball y₀ (R * δ / 8) ⊆ fill a := fun w hw =>
    by
    refine fill_of_freq (x := x) (R := R) ?_
    have h3 : ∀ᶠ k in atTop, (f a)^[ν (ψ k)] w ∈ ball x R :=
      by
      filter_upwards [hlim.eventually
          (ball_mem_nhds y₀ (show 0 < R * δ / 8 by positivity))] with
        k hk
      refine key _ ?_
      rw [mem_ball] at hw ⊢
      have h5 : dist (y (ψ k)) y₀ < R * δ / 8 := hk
      calc
        dist w (y (ψ k)) ≤ dist w y₀ + dist y₀ (y (ψ k)) := dist_triangle _ _ _
        _ < R * δ / 4 := by rw [dist_comm y₀]; linarith
    exact (hν.comp hψ).tendsto_atTop.frequently h3.frequently
  exact hy₀.2 (mem_interior.2 ⟨_, h2, isOpen_ball, mem_ball_self (by positivity)⟩)

/-- one step along the path -/
lemma step_path {n : ℕ} {R : ℝ} (hR : 0 < R) {ρ τ : ℝ → ℂ} {s t : ℝ} (hst : s ≤ t)
    (hρ : ∀ u ∈ Icc s t, dist (ρ u) (ρ s) ≤ R / 2)
    (hx : ∀ j, 1 ≤ j → (f a)^[j] 0 ∉ ball (ρ s) R) (hρc : ContinuousOn ρ (Icc s t))
    (hτ : ContinuousOn τ (Icc s t)) (h : ∀ u ∈ Icc s t, (f a)^[n] (τ u) = ρ u) :
    ∀ u ∈ Icc s t,
      dist (τ u) (τ s) ≤ 64 * R * ‖deriv (f a)^[n] (τ s)‖⁻¹ ∧
        ‖deriv (f a)^[n] (τ u)‖⁻¹ ≤ 64 * ‖deriv (f a)^[n] (τ s)‖⁻¹ :=
  by
  obtain ⟨G, hG⟩ := br_exists hR hx (h s ⟨le_rfl, hst⟩)
  have hb : ∀ u ∈ Icc s t, ρ u ∈ ball (ρ s) R := fun u hu =>
    (hρ u hu).trans_lt (by linarith)
  have e : EqOn τ (fun u => G (ρ u)) (Icc s t) :=
    by
    refine
      Surf.lift_unique ((double_f a).cov_iter n) isPreconnected_Icc hτ
        (hG.diff.continuousOn.comp hρc hb) (fun u hu => ?_) (fun u hu h' => ?_)
        ⟨le_rfl, hst⟩ ?_
    · rw [h u hu, hG.right _ (hb u hu)]
    · obtain ⟨k, -, hk⟩ := h'
      rw [h u hu] at hk
      exact
        hx (k + 1) (by omega) (by rw [show (f a)^[k + 1] 0 = ρ u from hk]; exact hb u hu)
    · exact hG.val.symm
  have dn : ∀ u ∈ Icc s t, ‖deriv G (ρ u)‖ = ‖deriv (f a)^[n] (τ u)‖⁻¹ := fun u hu =>
    by
    have h2 := hG.deriv (hb u hu)
    rw [show τ u = G (ρ u) from e hu, eq_inv_of_mul_eq_one_left h2, norm_inv]
  have dd : ∀ w ∈ closedBall (ρ s) (R / 2), ‖deriv G w‖ ≤ 64 * ‖deriv G (ρ s)‖ :=
    fun w hw =>
    by
    have h2 :=
      (Chart.Koebe.dist _root_.MLC.koebe hR hG.diff hG.inj (ρ := 1 / 2) (by norm_num) (w :=
          w) (by rw [mem_closedBall_iff_norm] at hw; linarith)).1
    norm_num at h2; exact h2
  intro u hu
  have hs : s ∈ Icc s t := ⟨le_rfl, hst⟩
  refine ⟨?_, by rw [← dn u hu, ← dn s hs]; exact dd _ (hρ u hu)⟩
  have hcb : closedBall (ρ s) (R / 2) ⊆ ball (ρ s) R := closedBall_subset_ball (by linarith)
  have h3 :=
    (convex_closedBall (ρ s) (R / 2)).norm_image_sub_le_of_norm_deriv_le (f := G)
      (fun w hw => hG.diff.differentiableAt (isOpen_ball.mem_nhds (hcb hw))) dd
      (mem_closedBall_self (by linarith)) (mem_closedBall.2 (hρ u hu))
  rw [show τ u = G (ρ u) from e hu, show τ s = G (ρ s) from e hs, dist_eq_norm, ←
    show τ s = G (ρ s) from e hs]
  rw [show G (ρ s) = τ s from (e hs).symm, dn s hs, ← dist_eq_norm (ρ u)] at h3
  refine h3.trans ?_
  have h4 := hρ u hu
  have h5 : 0 ≤ ‖deriv (f a)^[n] (τ s)‖⁻¹ := by positivity
  calc
    64 * ‖deriv (f a)^[n] (τ s)‖⁻¹ * dist (ρ u) (ρ s) ≤
        64 * ‖deriv (f a)^[n] (τ s)‖⁻¹ * R :=
      by gcongr; linarith
    _ = _ := by ring

/--
**Lifts of a compact path off the critical orbit shrink** if they start on the Julia set. -/
theorem shrink (hc : IsCompact (fill a)) (hfin : (range fun j => (f a)^[j] 0).Finite)
    {ρ : ℝ → ℂ} {b : ℝ} (hb : 0 ≤ b) (hρ : ContinuousOn ρ (Icc 0 b))
    (h0 : ∀ t ∈ Icc 0 b, ∀ j, ρ t ≠ (f a)^[j] 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ∀ τ : ℝ → ℂ,
        ContinuousOn τ (Icc 0 b) →
          (∀ t ∈ Icc 0 b, (f a)^[n] (τ t) = ρ t) →
            τ 0 ∈ frontier (fill a) → ∀ t ∈ Icc 0 b, dist (τ t) (τ 0) < ε :=
  by
  have hcp : IsCompact (ρ '' Icc 0 b) := isCompact_Icc.image_of_continuousOn hρ
  obtain ⟨R, hR, hR'⟩ : ∃ R > 0, ∀ t ∈ Icc 0 b, ∀ j, 1 ≤ j → (f a)^[j] 0 ∉ ball (ρ t) R :=
    by
    obtain ⟨R, h1, h2⟩ :=
      hcp.exists_thickening_subset_open hfin.isClosed.isOpen_compl
        (by rintro _ ⟨t, ht, rfl⟩ ⟨j, hj⟩; exact h0 t ht j hj.symm)
    exact
      ⟨R, h1, fun t ht j _ hj => h2 (mem_thickening_iff.2 ⟨ρ t, ⟨t, ht, rfl⟩, hj⟩) ⟨j, rfl⟩⟩
  obtain ⟨η, hη, hη'⟩ :=
    Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hρ)
      (R / 2) (by linarith)
  obtain ⟨m, hm⟩ := exists_nat_gt (b / η)
  have hm0 : (0 : ℝ) < m := (div_nonneg hb hη.le).trans_lt hm
  have hbm : b / m < η := by rw [div_lt_iff₀ hm0]; rw [div_lt_iff₀ hη] at hm; linarith
  have hbm0 : 0 ≤ b / m := div_nonneg hb hm0.le
  have hC : 0 < ε / (m * (64 * R * 64 ^ m) + 1) := by positivity
  filter_upwards [expand hc hR (hR' 0 ⟨le_rfl, hb⟩) hC] with n hn τ hτ hτρ hτ0 t ht
  have hd := hn _ hτ0 (hτρ 0 ⟨le_rfl, hb⟩)
  set d := ‖deriv (f a)^[n] (τ 0)‖⁻¹
  have hd0 : 0 ≤ d := by positivity
  have key :
    ∀ k : ℕ,
      k ≤ m →
        ∀ u ∈ Icc 0 (k * (b / m)),
          dist (τ u) (τ 0) ≤ k * (64 * R * 64 ^ m * d) ∧
            ‖deriv (f a)^[n] (τ u)‖⁻¹ ≤ 64 ^ k * d :=
    by
    intro k
    induction k with
    | zero =>
      intro _ u hu
      obtain rfl : u = 0 := by simpa using hu
      simp [d]
    | succ k ih =>
      intro hk u hu
      have ih := ih (by omega)
      set s : ℝ := k * (b / m)
      have hs0 : 0 ≤ s := by positivity
      rcases le_total u s with h1 | h1
      · obtain ⟨g1, g2⟩ := ih u ⟨hu.1, h1⟩
        refine ⟨g1.trans ?_, g2.trans ?_⟩
        · push_cast; nlinarith [show 0 ≤ 64 * R * 64 ^ m * d by positivity]
        · rw [pow_succ]; nlinarith [show 0 ≤ 64 ^ k * d by positivity]
      · have hsu : u - s ≤ b / m := by have := hu.2; push_cast at this; simp only [s]; linarith
        have hub : u ≤ b := by
          refine hu.2.trans ?_
          calc
            ((k + 1 : ℕ) : ℝ) * (b / m) ≤ m * (b / m) := by gcongr
            _ = b := by field_simp
        have hsub : Icc s u ⊆ Icc 0 b := Icc_subset_Icc hs0 hub
        have hsm := hsub ⟨le_rfl, h1⟩
        obtain ⟨g1, g2⟩ := ih s ⟨hs0, le_rfl⟩
        obtain ⟨g3, g4⟩ :=
          step_path hR h1
            (fun v hv =>
              (hη' v (hsub hv) s hsm
                  (by
                    rw [Real.dist_eq, abs_of_nonneg (by linarith [hv.1])]
                    linarith [hv.2])).le)
            (hR' s hsm) (hρ.mono hsub) (hτ.mono hsub) (fun v hv => hτρ v (hsub hv)) u
            ⟨h1, le_rfl⟩
        have h64 : (64 : ℝ) ^ k ≤ 64 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
        constructor
        · calc
            dist (τ u) (τ 0) ≤ dist (τ u) (τ s) + dist (τ s) (τ 0) := dist_triangle _ _ _
            _ ≤ 64 * R * (64 ^ m * d) + k * (64 * R * 64 ^ m * d) :=
              by
              refine add_le_add (g3.trans ?_) g1
              gcongr; exact g2.trans (by gcongr)
            _ = _ := by push_cast; ring
        · calc
            _ ≤ 64 * (64 ^ k * d) := g4.trans (by gcongr)
            _ = _ := by ring
  have h1 := (key m le_rfl t ⟨ht.1, by rw [mul_div_cancel₀ _ hm0.ne']; exact ht.2⟩).1
  refine h1.trans_lt ?_
  rw [lt_div_iff₀ (by positivity)] at hd
  nlinarith

end Shrink
end MLC.KahnTreeB

end Part3

section Part4

open Set Filter Topology Metric
open scoped unitInterval
open MLC.Thurston (z)

namespace MLC.KahnTreeB
open MLC.Prim MLC.AlignM
open MLC.AmpFinal (Proper Hom Dj Trivial Sys)

/-! ## 5. Iterated lifts of a vertical arc -/

section Lift

/-- path lifting over `[0,1)` -/
lemma plift {G : ℂ → ℂ} {F : Set ℂ} (hG : IsCoveringMapOn G Fᶜ) {γ : ℝ → ℂ}
    (hγ : ContinuousOn γ (Ico 0 1)) (ha : ∀ t ∈ Ico (0 : ℝ) 1, γ t ∉ F) {y : ℂ}
    (hy : G y = γ 0) :
    ∃ g : ℝ → ℂ, ContinuousOn g (Ico 0 1) ∧ g 0 = y ∧ ∀ t ∈ Ico (0 : ℝ) 1, G (g t) = γ t :=
  by
  let m : ℝ × ℝ → ℝ := fun q => max (q.1 * (2 * q.2 - 1)) 0
  have hm : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, m q ∈ Ico (0 : ℝ) 1 := fun q hq =>
    ⟨le_max_right _ _,
      max_lt
        (by
          obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
          rcases le_total 0 (2 * q.2 - 1) with h | h
          · nlinarith
          · nlinarith)
        one_pos⟩
  obtain ⟨L, l1, l2, l3⟩ :=
    lift_cov hG (H := fun q => γ (m q)) (hγ.comp (by fun_prop) hm)
      (fun s hs t ht => ha _ (hm (s, t) ⟨hs, ht⟩)) (γ := fun _ => y) continuousOn_const
      (fun t _ => by simp [m, hy])
  have h2 : ∀ t ∈ Ico (0 : ℝ) 1, (t + 1) / 2 ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine
    ⟨fun t => L (1, (t + 1) / 2), l1.comp (by fun_prop) fun t ht => ⟨i1, h2 t ht⟩, ?_,
      fun t ht => ?_⟩
  · have e : EqOn (fun s => L (s, 1 / 2)) (fun _ => y) (Icc 0 1) :=
      by
      refine
        Surf.lift_unique hG isPreconnected_Icc (l1.comp (by fun_prop) fun s hs => ⟨hs, ih⟩)
          continuousOn_const (fun s hs => ?_) (fun s hs => ?_) i0 (l3 _ ih)
      · rw [l2 (s, 1 / 2) ⟨hs, ih⟩, hy]; simp [m]
      · rw [l2 (s, 1 / 2) ⟨hs, ih⟩]; exact ha _ (hm _ ⟨hs, ih⟩)
    simpa using e i1
  · rw [l2 (1, (t + 1) / 2) ⟨i1, h2 t ht⟩]
    have : m (1, (t + 1) / 2) = t := by simp only [m]; rw [show 1 * (2 * ((t + 1) / 2) - 1) =
        t by ring, max_eq_left ht.1]
    simp only [this]

lemma VA.not_int {D : Set ℂ} {γ : ℝ → ℂ} (h : VA D γ) : γ 0 ∉ interior D := fun h' =>
  by
  have h2 : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0)) :=
    ((h.cont 0 ⟨le_rfl, one_pos⟩).mono_left
          (nhdsWithin_mono 0 Ioo_subset_Ico_self)).mono_left
      (by rw [nhdsWithin_Ioo_eq_nhdsGT one_pos])
  obtain ⟨t, h3, h4⟩ :=
    ((h2.eventually (isOpen_interior.mem_nhds h')).and
        (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  exact h.avoid t h4 (interior_subset h3)

variable (hS : Annul.Schoenflies) (hBJ : BasinJordan) {a : ℂ} {p : ℕ} [NeZero p]
  {φ : Set ℂ → ℂ → ℂ} (H : Height.Model a p) (M : Prim.Model a p φ)

/-- the union of the disks -/
noncomputable abbrev 𝒟 (a : ℂ) (p : ℕ) : Set ℂ := ⋃ i, DD a p i

lemma Fs_eq : (sys hS hBJ a p φ H).Fl 0 = Fs (𝒟 a p) := by
  change (⋃ j, ((↑) '' DD a p j : Set Sph)) ∪ _ = _; rw [← image_iUnion]; rfl

lemma Dl_eq : (sys hS hBJ a p φ H).Dl 0 = (↑) '' (𝒟 a p) := by
  change (⋃ j, ((↑) '' DD a p j : Set Sph)) = _; rw [← image_iUnion]

include H M in
lemma V_int (i : ℕ) : U a i ⊆ interior (𝒟 a p) := fun _ hw =>
  mem_interior.2
    ⟨U a i, fun _ hv => mem_iUnion.2 ⟨(i : ZMod p), V_eq' M H i ▸ subset_closure hv⟩,
      (comp_V M i).isOpen, hw⟩

include H M in
lemma z_int' (i : ℕ) : z a i ∈ interior (𝒟 a p) := V_int H M i (z_mem_U M.pos M.per i)

include M H in
/-- a vertical arc starts on the Julia set -/
lemma start_J {γ : ℝ → ℂ} (h : VA (𝒟 a p) γ) : γ 0 ∈ frontier (fill a) :=
  by
  obtain ⟨i, hi⟩ := mem_iUnion.1 h.zero
  rw [V_eq M H] at hi
  exact
    ⟨subset_closure (V_fill M hi), fun h' =>
      h.not_int (V_int H M _ ((comp_V M i.val).mem_of_int hi h'))⟩

include H M in
lemma VA.off {γ : ℝ → ℂ} (h : VA (𝒟 a p) γ) (j : ℕ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    γ t ≠ (f a)^[j] 0 := fun h' =>
  by
  have h1 := z_int' H M j
  change (f a)^[j] 0 ∈ _ at h1
  rw [← h'] at h1
  rcases eq_or_lt_of_le ht.1 with h2 | h2
  · exact h.not_int (h2 ▸ h1)
  · exact h.avoid t ⟨h2, ht.2⟩ (interior_subset h1)

lemma fS_va {γ g : ℝ → ℂ} {D : Set ℂ} (h : VA D γ) (h' : VA D g)
    (e : ∀ t ∈ Ico (0 : ℝ) 1, f a (g t) = γ t) : (fS a).comp (va g h') = va γ h :=
  by
  ext t
  rw [ContinuousMap.comp_apply]
  rcases lt_or_eq_of_le t.property.2 with h1 | h1
  · rw [va_of h' h1, va_of h h1, fS_coe, e t ⟨t.property.1, h1⟩]
  · obtain rfl : t = 1 := Subtype.ext h1
    rw [va_one, va_one]; rfl

include M in
theorem lift_step {γ : ℝ → ℂ} (h : VA (𝒟 a p) γ) (hv : (sys hS hBJ a p φ H).VArc 0 (va γ h))
    {i : ZMod p} {y : ℂ} (hy : y ∈ DD a p i) (hy' : f a y = γ 0) :
    ∃ g : ℝ → ℂ,
      ∃ hg : VA (𝒟 a p) g,
        (∀ t ∈ Ico (0 : ℝ) 1, f a (g t) = γ t) ∧
          g 0 = y ∧
            (sys hS hBJ a p φ H).VArc 0 (va g hg) ∧ (sys hS hBJ a p φ H).VArc 1 (va g hg) :=
  by
  have hC := cyc_model H fun i hi => (hBJ a p (NeZero.pos p) H i hi).1
  have cv : IsCoveringMapOn (f a) (Surf.CV (f a) 0 1)ᶜ := by
    simpa using (double_f a).cov_iter 1
  obtain ⟨g, g1, g2, g3⟩ :=
    plift cv h.cont
      (fun t ht h' => by obtain ⟨k, -, hk⟩ := h'; exact h.off H M (k + 1) ht hk.symm) hy'
  have hD : ∀ w ∈ 𝒟 a p, f a w ∈ 𝒟 a p := fun w hw => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hw
    exact mem_iUnion.2 ⟨j + 1, hC.maps hj⟩
  have hg : VA (𝒟 a p) g :=
    ⟨g1, g2 ▸ mem_iUnion.2 ⟨i, hy⟩, fun t ht h' =>
      h.avoid t ht (g3 t (Ioo_subset_Ico_self ht) ▸ hD _ h'), fun R =>
      by
      obtain ⟨B, hB⟩ :=
        ((isCompact_closedBall (0 : ℂ) R).image (Prim.f_cont a)).isBounded.exists_norm_le
      obtain ⟨δ, h1, h2⟩ := h.top B
      refine ⟨δ, h1, fun t ht hd => ?_⟩
      by_contra! h3
      exact
        absurd (h2 t ht hd)
          (not_lt.2
            (g3 t (Ioo_subset_Ico_self ht) ▸
              hB _ ⟨g t, mem_closedBall_zero_iff.2 h3, rfl⟩))⟩
  have e := fS_va h hg g3
  have hp : Proper ((sys hS hBJ a p φ H).Fl 1) (va g hg) :=
    by
    have : Proper ((sys hS hBJ a p φ H).Fl 0) ((fS a).comp (va g hg)) := by rw [e]; exact hv.1
    rw [Sys.Fl_succ]; exact this
  have h0 : va g hg 0 ∈ (sys hS hBJ a p φ H).Dl 0 := by
    rw [Dl_eq, va_zero]
    exact ⟨_, hg.zero, rfl⟩
  have h1 : va g hg 1 ∈ (sys hS hBJ a p φ H).Out := by rw [va_one]; rfl
  obtain ⟨c, hc, hc'⟩ := hv.2.2.2
  obtain ⟨c', k1, k2⟩ :=
    lift_hom_model hS hBJ a p φ H 0 (va g hg) c hp (by rw [e]; exact hc)
  have ci : Function.Injective c' := fun s t hst =>
    hc' (by rw [← k2]; exact congrArg (fS a) hst)
  refine ⟨g, hg, g3, g2, ?_, hp, h0, h1, c', k1, ci⟩
  have k3 := k1
  rw [zero_add, (sys hS hBJ a p φ H).F1_eq] at k3
  have k4 :=
    (AmpFinal.Hom.stay (sys hS hBJ a p φ H).J1_closed (sys hS hBJ a p φ H).F0_closed
            (sys hS hBJ a p φ H).J1_F0 k3).2.2
      (Or.inl h0) (Or.inr h1)
  exact ⟨k4.left, h0, h1, c', k4, ci⟩

include M in
/-- **The iterated lifts of a vertical arc**, with prescribed starting point. -/
theorem lifts {γ : ℝ → ℂ} (h : VA (𝒟 a p) γ) (hv : (sys hS hBJ a p φ H).VArc 0 (va γ h))
    {i : ZMod p} (n : ℕ) :
    ∀ y ∈ DD a p (i - n),
      (f a)^[n] y = γ 0 →
        ∃ g : ℝ → ℂ,
          ∃ hg : VA (𝒟 a p) g,
            (∀ t ∈ Ico (0 : ℝ) 1, (f a)^[n] (g t) = γ t) ∧
              g 0 = y ∧
                (sys hS hBJ a p φ H).VArc 0 (va g hg) ∧
                  (sys hS hBJ a p φ H).Iter (va γ h) (va g hg) :=
  by
  have hC := cyc_model H fun i hi => (hBJ a p (NeZero.pos p) H i hi).1
  induction n with
  | zero =>
    exact fun y _ hy' =>
      ⟨γ, h, fun _ _ => rfl, hy'.symm, hv, (.base _ (AmpFinal.Hom.refl hv.1))⟩
  | succ n ih =>
    intro y hy hy'
    have e : i - ((n + 1 : ℕ) : ZMod p) + 1 = i - n := by push_cast; ring
    obtain ⟨g, hg, g1, g2, g3, g4⟩ := ih (f a y) (e ▸ hC.maps hy) hy'
    obtain ⟨k, hk, k1, k2, k3, k4⟩ := lift_step hS hBJ H M hg g3 hy g2.symm
    refine ⟨k, hk, fun t ht => ?_, k2, k3, .step _ _ g4 k4 ?_⟩
    · rw [Function.iterate_succ_apply, k1 t ht, g1 t ht]
    · change Hom _ ((fS a).comp _) _
      rw [fS_va hg hk k1]; exact AmpFinal.Hom.refl g3.1

end Lift
end MLC.KahnTreeB

end Part4

section Part5

open Set Filter Topology Metric
open MLC.Thurston (z)

namespace MLC.KahnTreeB
open MLC.Prim MLC.AlignM

/-! ## 6. The complement of the tree is connected -/

section Full
variable {a : ℂ} {p : ℕ} [NeZero p] {φ : Set ℂ → ℂ → ℂ} (M : Prim.Model a p φ)
  (H : Height.Model a p) (hJ : JordanFact) (hAF : ArcFact)

lemma ray_null (e : ℂ) : MeasureTheory.volume (ray e) = 0 :=
  by
  have h1 : ray e ⊆ (Submodule.span ℝ { e } : Submodule ℝ ℂ) :=
    by
    rintro _ ⟨r, -, rfl⟩
    have :=
      Submodule.smul_mem (Submodule.span ℝ { e }) r (Submodule.mem_span_singleton_self e)
    simpa using this
  refine
    MeasureTheory.measure_mono_null h1
      (MeasureTheory.Measure.addHaar_submodule _ _ fun h => ?_)
  have h2 : Module.finrank ℝ (Submodule.span ℝ { e } : Submodule ℝ ℂ) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℝ) ({ e } : Set ℂ)
  rw [h, finrank_top, Complex.finrank_real_complex] at h2
  omega

include M H hJ hAF

omit hJ in
/-- the tree meets the closure of another Fatou component in finitely many internal rays -/
lemma tree_reg {W : Set ℂ} (hW : Comp (fill a) W) (hne : ∀ i, W ≠ U a i) :
    ∃ E : Set ℂ, E.Finite ∧ ∀ w ∈ tree a p φ ∩ closure W, φ W w ∈ ⋃ e ∈ E, ray e :=
  by
  have h1 :
    ∀ i : ZMod p,
      ∃ E : Set ℂ, E.Finite ∧ ∀ w ∈ DD a p i ∩ closure W, φ W w ∈ ⋃ e ∈ E, ray e :=
    fun i => by
    have h2 := M.cont.cl_inter (comp_V M i.val) hW (hne _).symm
    rw [← V_eq M H] at h2
    exact
      ⟨φ W '' (DD a p i ∩ closure W), h2.finite.image _, fun w hw =>
        mem_iUnion₂.2 ⟨_, ⟨w, hw, rfl⟩, ⟨1, zero_le_one, by simp⟩⟩⟩
  have h2 :
    ∀ i j : ℕ,
      ∃ E : Set ℂ,
        E.Finite ∧
          ∀ w ∈ seg (fill a) φ (z a i) (z a j) ∩ closure W, φ W w ∈ ⋃ e ∈ E, ray e :=
    fun i j => (M.cont.seg_spec hAF (M.z_fill i) (M.z_fill j)).2.2 W hW
  choose E e1 e2 using h1
  choose E' e1' e2' using h2
  refine
    ⟨(⋃ i, E i) ∪ ⋃ i ∈ Iio p, ⋃ j ∈ Iio p, E' i j,
      (finite_iUnion e1).union
        ((finite_Iio p).biUnion fun i _ => (finite_Iio p).biUnion fun j _ => e1' i j),
      ?_⟩
  rintro w ⟨h | h, hw⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact
      biUnion_subset_biUnion_left (fun e he => Or.inl (mem_iUnion.2 ⟨i, he⟩))
        (e2 i w ⟨hi, hw⟩)
  · simp only [mem_iUnion] at h
    obtain ⟨i, hi, j, hj, h⟩ := h
    exact
      biUnion_subset_biUnion_left
        (fun e he => Or.inr (mem_iUnion₂.2 ⟨i, hi, mem_iUnion₂.2 ⟨j, hj, he⟩⟩))
        (e2' i j w ⟨h, hw⟩)

lemma tree_out {w : ℂ} (hw : w ∉ tree a p φ) :
    (connectedComponentIn (tree a p φ)ᶜ w ∩ (fill a)ᶜ).Nonempty :=
  by
  set T := tree a p φ
  have hTo : IsOpen Tᶜ := (KahnTree.tree_compact M hJ hAF).isClosed.isOpen_compl
  set W := connectedComponentIn Tᶜ w
  have hWo : IsOpen W := hTo.connectedComponentIn
  have hwW : w ∈ W := mem_connectedComponentIn hw
  by_contra hcon
  have h1 : W ⊆ fill a := fun v hv => by by_contra h; exact hcon ⟨v, hv, h⟩
  have h2 : W ⊆ interior (fill a) := interior_maximal h1 hWo
  have hV : Comp (fill a) (connectedComponentIn (interior (fill a)) w) := ⟨w, h2 hwW, rfl⟩
  have hwV := mem_connectedComponentIn (h2 hwW)
  set V := connectedComponentIn (interior (fill a)) w
  have hWV : W ⊆ V := hV.absorb isPreconnected_connectedComponentIn h2 ⟨w, hwW, hwV⟩
  have hne : ∀ i, V ≠ U a i := fun i h =>
    hw
      (Or.inl
        (mem_iUnion.2 ⟨(i : ZMod p), by rw [← V_eq' M H]; exact subset_closure (h ▸ hwV)⟩))
  obtain ⟨E, hE, hE'⟩ := tree_reg M H hAF hV hne
  have hcV : IsCompact (closure V) :=
    M.cont.compact.of_isClosed_subset isClosed_closure (M.cont.cl_sub hV)
  obtain ⟨ψ, p1, p2⟩ := exists_inv hcV (M.cont.cont V hV) (M.cont.inj V hV)
  rw [M.cont.im V hV] at p1
  have p3 : ∀ q ∈ closedBall (0 : ℂ) 1, ψ q ∈ closure V ∧ φ V (ψ q) = q := fun q hq => by
    rw [← M.cont.im V hV] at hq; obtain ⟨v, hv, rfl⟩ := hq; rw [p2 v hv]; exact ⟨hv, rfl⟩
  have ho : IsOpen (ball (0 : ℂ) 1 ∩ ψ ⁻¹' W) :=
    (p1.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball hWo
  have hne' : (ball (0 : ℂ) 1 ∩ ψ ⁻¹' W).Nonempty :=
    ⟨φ V w, by rw [← M.cont.im' V hV]; exact ⟨w, hwV, rfl⟩, by
      rw [mem_preimage, p2 w (subset_closure hwV)]; exact hwW⟩
  obtain ⟨q, hq, hqE⟩ : ∃ q ∈ ball (0 : ℂ) 1 ∩ ψ ⁻¹' W, q ∉ (⋃ e ∈ E, ray e) ∪ {0} :=
    by
    by_contra! h
    refine
      (ho.measure_pos MeasureTheory.volume hne').ne'
        (MeasureTheory.measure_mono_null h (MeasureTheory.measure_union_null ?_ (by simp)))
    exact (MeasureTheory.measure_biUnion_null_iff hE.countable).2 fun e _ => ray_null e
  have hq0 : q ≠ 0 := fun h => hqE (Or.inr h)
  have hqn : 0 < ‖q‖ := norm_pos_iff.2 hq0
  have hq1 : ‖q‖ < 1 := by simpa using hq.1
  have ht : ∀ t ∈ Icc 1 ‖q‖⁻¹, (t : ℂ) * q ∈ closedBall (0 : ℂ) 1 := fun t ht =>
    by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [ht.1])]
    calc
      t * ‖q‖ ≤ ‖q‖⁻¹ * ‖q‖ := by gcongr; exact ht.2
      _ = 1 := inv_mul_cancel₀ hqn.ne'
  let S := (fun t : ℝ => ψ (t * q)) '' Icc 1 ‖q‖⁻¹
  have h11 : (1 : ℝ) ≤ ‖q‖⁻¹ := (one_le_inv₀ hqn).2 hq1.le
  have hS : IsPreconnected S := isPreconnected_Icc.image _ (p1.comp (by fun_prop) ht)
  have hST : S ⊆ Tᶜ := by
    rintro _ ⟨t, h3, rfl⟩ h4
    have h5 := p3 _ (ht t h3)
    have h6 := hE' _ ⟨h4, h5.1⟩
    rw [h5.2] at h6
    obtain ⟨e, he, r, hr, h7⟩ := mem_iUnion₂.1 h6
    have ht0 : (0 : ℝ) < t := by linarith [h3.1]
    refine hqE (Or.inl (mem_iUnion₂.2 ⟨e, he, r / t, div_nonneg hr ht0.le, ?_⟩))
    have ht0' : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    push_cast
    rw [div_mul_eq_mul_div, ← h7]; field_simp
  have hSW : S ⊆ W := by
    have h3 : ψ q ∈ S := ⟨1, ⟨le_rfl, h11⟩, by simp⟩
    rw [show W = connectedComponentIn Tᶜ (ψ q) from connectedComponentIn_eq hq.2]
    exact hS.subset_connectedComponentIn h3 hST
  have h3 := p3 _ (ht _ ⟨h11, le_rfl⟩)
  have h4 : ψ (((‖q‖⁻¹ : ℝ) : ℂ) * q) ∈ V := hWV (hSW ⟨_, ⟨h11, le_rfl⟩, rfl⟩)
  have h5 : φ V (ψ (((‖q‖⁻¹ : ℝ) : ℂ) * q)) ∈ ball (0 : ℂ) 1 := by rw [← M.cont.im' V hV]; exact
      ⟨_, h4, rfl⟩
  rw [h3.2, mem_ball_zero_iff, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hqn.ne'] at h5
  exact lt_irrefl _ h5

/-- **The complement of the tree is connected.** -/
theorem tree_full : IsPreconnected (tree a p φ)ᶜ :=
  by
  have hsub := KahnTree.tree_sub M hJ hAF
  obtain ⟨w₀, hw₀⟩ : (fill a)ᶜ.Nonempty :=
    by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    exact noncompact_univ ℂ (h ▸ M.cont.compact)
  refine isPreconnected_of_forall w₀ fun w hw => ?_
  obtain ⟨v, hv, hv'⟩ := tree_out M H hJ hAF hw
  exact
    ⟨connectedComponentIn (tree a p φ)ᶜ w ∪ (fill a)ᶜ,
      union_subset (connectedComponentIn_subset _ _) (compl_subset_compl.2 hsub),
      Or.inr hw₀, Or.inl (mem_connectedComponentIn hw),
      IsPreconnected.union v hv hv' isPreconnected_connectedComponentIn M.cont.full⟩

end Full

/-! ## 7. The uniformization of the complement of the tree -/

/--
**PROVED** (`Cara.caraExt`; textbook: Carathéodory's theorem, [Mil06, Theorem 17.14]; [Pom92,
Theorem 2.1]): the Riemann map `φ` of the complement of a full locally connected continuum `K`
extends continuously to the unit circle. -/
def CaraExt : Prop :=
  ∀ (K : Set ℂ) (φ Θ : ℂ → ℂ),
    IsCompact K →
      Annul.Ext K φ Θ →
        LocallyConnectedSpace K →
          ∃ Φ : ℂ → ℂ, ContinuousOn Φ {w | 1 ≤ ‖w‖} ∧ ∀ w, 1 < ‖w‖ → Φ w = φ w

/--
The uniformization in logarithmic coordinates: `Ψ` maps the right half-plane onto the complement
of `T`, with period `2πi`, and the imaginary axis onto the boundary of `T`.
-/
structure Un (T : Set ℂ) (Ψ : ℂ → ℂ) : Prop where
  cpt : IsCompact T
  cont : ContinuousOn Ψ {ζ | 0 ≤ ζ.re}
  out : ∀ ζ : ℂ, 0 < ζ.re → Ψ ζ ∉ T
  bd : ∀ ζ : ℂ, ζ.re = 0 → Ψ ζ ∈ T
  per : ∀ ζ : ℂ, ∀ n : ℤ, Ψ (ζ + n * (2 * Real.pi * Complex.I)) = Ψ ζ
  inj :
    ∀ ζ ζ' : ℂ,
      0 < ζ.re → 0 < ζ'.re → Ψ ζ = Ψ ζ' → ∃ n : ℤ, ζ = ζ' + n * (2 * Real.pi * Complex.I)
  onto : ∀ w ∉ T, ∃ ζ : ℂ, 0 < ζ.re ∧ Ψ ζ = w
  front : ∀ w ∈ frontier T, ∃ θ : ℝ, Ψ (θ * Complex.I) = w
  top : ∀ R : ℝ, ∃ X : ℝ, ∀ ζ : ℂ, X < ζ.re → R < ‖Ψ ζ‖
  bdd : ∀ R : ℝ, ∃ X : ℝ, ∀ ζ : ℂ, 0 < ζ.re → ‖Ψ ζ‖ ≤ R → ζ.re ≤ X
  lift :
    ∀ γ : ℝ → ℂ,
      ContinuousOn γ (Ioo 0 1) →
        (∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ T) →
          ∃ u : ℝ → ℂ,
            ContinuousOn u (Ioo 0 1) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (u t).re ∧ Ψ (u t) = γ t

theorem un_exists_hol {T : Set ℂ} (hE : Annul.ExtRiemann) (hC : CaraExt) (hT : IsCompact T)
    (hTc : IsConnected T) (hTf : IsPreconnected Tᶜ) (hTn : T.Nontrivial)
    (hTl : LocallyConnectedSpace T) :
    ∃ Ψ, DifferentiableOn ℂ Ψ {ζ : ℂ | 0 < ζ.re} ∧ Un T Ψ :=
  by
  obtain ⟨φ, Θ, X⟩ := hE T hT hTc hTf hTn
  obtain ⟨Φ, c1, c2⟩ := hC T φ Θ hT X hTl
  have ne : ∀ ζ : ℂ, ‖Complex.exp ζ‖ = Real.exp ζ.re := Complex.norm_exp
  have n1 : ∀ ζ : ℂ, 0 < ζ.re → 1 < ‖Complex.exp ζ‖ := fun ζ h => by
    rw [ne]
    exact Real.one_lt_exp_iff.2 h
  have lg : ∀ w ∉ T, 0 < (Complex.log (Θ w)).re ∧ Complex.exp (Complex.log (Θ w)) = Θ w :=
    fun w hw => by
    have h1 := X.Θ_norm w hw
    exact
      ⟨by rw [Complex.log_re]; exact Real.log_pos h1,
        Complex.exp_log (norm_pos_iff.1 (by linarith))⟩
  have hb : ∀ w : ℂ, ‖w‖ = 1 → Φ w ∈ T := fun w hw =>
    by
    by_contra h
    have h1 := X.Θ_cont h
    have h2 : Tendsto (fun s : ℝ => (s : ℂ) * w) (𝓝[>] 1) (𝓝[{w | 1 ≤ ‖w‖}] w) :=
      by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun s : ℝ => (s : ℂ) * w) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * w)) :=
          Continuous.tendsto (by fun_prop) 1
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        have hs : (1 : ℝ) < s := hs
        change 1 ≤ ‖(s : ℂ) * w‖
        rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)];
        exact hs.le
    have h3 := (h1.tendsto.comp ((c1 w hw.ge).tendsto.comp h2)).norm
    have h4 : Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 ‖Θ (Φ w)‖) :=
      h3.congr'
        (by
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hs : (1 : ℝ) < s := hs
          have h5 : ‖(s : ℂ) * w‖ = s := by
            rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          simp only [Function.comp_apply]
          rw [c2 _ (by rw [h5]; exact hs), X.Θ_φ _ (by rw [h5]; exact hs), h5])
    have h5 := tendsto_nhds_unique h4 (tendsto_id.mono_left nhdsWithin_le_nhds)
    exact (X.Θ_norm _ h).ne' h5
  refine
    ⟨fun ζ => Φ (Complex.exp ζ),
      (X.φ_diff.comp Complex.differentiable_exp.differentiableOn fun ζ hζ => n1 ζ hζ).congr
        fun ζ hζ => c2 _ (n1 ζ hζ),
      hT, c1.comp Complex.continuous_exp.continuousOn fun ζ hζ => ?_, fun ζ hζ => ?_,
      fun ζ hζ => ?_, fun ζ n => ?_, fun ζ ζ' h h' e => ?_, fun w hw => ?_, fun w hw => ?_,
      fun R => ?_, fun R => ?_, fun γ hγ ha => ?_⟩
  · change 1 ≤ ‖Complex.exp ζ‖; rw [ne]; exact Real.one_le_exp hζ
  · rw [c2 _ (n1 ζ hζ)]; exact X.φ_notMem _ (n1 ζ hζ)
  · exact hb _ (by rw [ne, hζ, Real.exp_zero])
  · congr 1; rw [Complex.exp_eq_exp_iff_exists_int]; exact ⟨n, rfl⟩
  · rw [c2 _ (n1 ζ h), c2 _ (n1 ζ' h')] at e
    exact Complex.exp_eq_exp_iff_exists_int.1 (X.inj (n1 ζ h) (n1 ζ' h') e)
  · obtain ⟨h1, h2⟩ := lg w hw
    refine ⟨_, h1, ?_⟩
    rw [h2, c2 _ (X.Θ_norm w hw), X.φ_Θ w hw]
  · have hwT : w ∈ T := hT.isClosed.frontier_subset hw
    rw [frontier_eq_closure_inter_closure] at hw
    obtain ⟨u, u1, u2⟩ := mem_closure_iff_seq_limit.1 hw.2
    have b1 : ∀ᶠ n in atTop, Θ (u n) ∈ closedBall (0 : ℂ) 2 :=
      by
      filter_upwards [u2.eventually (X.near hwT one_pos)] with n hn
      have := hn (u1 n)
      rw [mem_closedBall_zero_iff]; linarith
    obtain ⟨v, -, ν, hν, hv⟩ :=
      (isCompact_closedBall (0 : ℂ) 2).tendsto_subseq' b1.frequently
    have hvn : ‖v‖ = 1 :=
      by
      refine
        le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
          (ge_of_tendsto hv.norm (Eventually.of_forall fun n => (X.Θ_norm _ (u1 _)).le))
      refine le_of_tendsto hv.norm ?_
      filter_upwards [(u2.comp hν.tendsto_atTop).eventually (X.near hwT hε)] with n hn using
        (hn (u1 _)).le
    have h3 : Tendsto (fun n => Φ (Θ (u (ν n)))) atTop (𝓝 (Φ v)) :=
      (c1 v hvn.ge).tendsto.comp
        (tendsto_nhdsWithin_iff.2
          ⟨hv, Eventually.of_forall fun n => (X.Θ_norm _ (u1 _)).le⟩)
    have h4 : Φ v = w :=
      tendsto_nhds_unique
        (h3.congr fun n => by rw [c2 _ (X.Θ_norm _ (u1 _)), X.φ_Θ _ (u1 _)]; rfl)
        (u2.comp hν.tendsto_atTop)
    refine ⟨Complex.arg v, ?_⟩
    have h5 := Complex.norm_mul_exp_arg_mul_I v
    rw [hvn] at h5
    rw [show Complex.exp (Complex.arg v * Complex.I) = v by simpa using h5, h4]
  · have h1 : ∀ᶠ u in Bornology.cobounded ℂ, R < ‖φ u‖ :=
      (tendsto_norm_cobounded_atTop.comp X.φ_inf).eventually (eventually_gt_atTop _)
    obtain ⟨B, -, hB⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 h1
    refine ⟨max (Real.log (max B 1)) 0, fun ζ hζ => ?_⟩
    have h0 : 0 < ζ.re := (le_max_right _ _).trans_lt hζ
    rw [c2 _ (n1 ζ h0)]
    refine hB ?_
    have h2 := (le_max_left _ _).trans_lt hζ
    rw [Real.log_lt_iff_lt_exp (by positivity), ← ne] at h2
    exact ((le_max_left _ _).trans_lt h2).le
  · have h1 : ∀ᶠ u in Bornology.cobounded ℂ, R < ‖φ u‖ :=
      (tendsto_norm_cobounded_atTop.comp X.φ_inf).eventually (eventually_gt_atTop _)
    obtain ⟨B, -, hB⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 h1
    refine ⟨Real.log (max B 1), fun ζ h0 hζ => ?_⟩
    by_contra! h2
    rw [Real.log_lt_iff_lt_exp (by positivity), ← ne] at h2
    have := hB (x := Complex.exp ζ) ((le_max_left _ _).trans_lt h2).le
    rw [c2 _ (n1 ζ h0)] at hζ; linarith
  · obtain ⟨L, l1, -, l3⟩ :=
      log_lift (u := fun t => Θ (γ t)) (X.Θ_contOn.comp hγ ha)
        (fun t ht => norm_pos_iff.1 (by linarith [X.Θ_norm _ (ha t ht)])) (lg _ (ha _ ih)).2
    refine ⟨L, l1, fun t ht => ?_⟩
    have h1 := X.Θ_norm _ (ha t ht)
    rw [← l3 t ht, ne, Real.one_lt_exp_iff] at h1
    refine ⟨h1, ?_⟩
    rw [l3 t ht, c2 _ (X.Θ_norm _ (ha t ht)), X.φ_Θ _ (ha t ht)]

end MLC.KahnTreeB

end Part5

section Part6

open Set Filter Topology Metric
open scoped unitInterval

namespace MLC.KahnTreeB
open MLC.AlignM
open MLC.AmpFinal (Proper Hom)

/-! ## 8. Arcs off the tree -/

section Gap
variable {S Q : Set ℝ} {θ₀ : ℝ}

/-- to the left of the component of `θ₀` in `S` there are points off `S` arbitrarily near -/
lemma gapL (hS : IsClosed S) (hQ : IsOpen Q) (h0 : θ₀ ∈ S)
    (h : ∀ θ ≤ θ₀, Icc θ θ₀ ⊆ S → θ ∈ Q) (h1 : ∃ θ ∉ S, θ < θ₀) :
    ∃ α ∉ S, α < θ₀ ∧ Icc α θ₀ ⊆ Q :=
  by
  set A := {θ | θ ∉ S ∧ θ < θ₀}
  have hA : A.Nonempty := by obtain ⟨θ, h2, h3⟩ := h1; exact ⟨θ, h2, h3⟩
  have hB : BddAbove A := ⟨θ₀, fun θ hθ => hθ.2.le⟩
  set α := sSup A
  have h2 : α ≤ θ₀ := csSup_le hA fun θ hθ => hθ.2.le
  have h3 : ∀ θ, α < θ → θ ≤ θ₀ → θ ∈ S := fun θ h4 h5 =>
    by
    rcases h5.eq_or_lt with h6 | h6
    · rwa [h6]
    · by_contra h7; exact absurd (le_csSup hB (show θ ∈ A from ⟨h7, h6⟩)) (not_le.2 h4)
  have h4 : α ∈ S := by
    rcases h2.eq_or_lt with h5 | h5
    · rwa [h5]
    · have h6 : α ∈ closure (Ioo α θ₀) := by rw [closure_Ioo h5.ne]; exact ⟨le_rfl, h2⟩
      exact closure_minimal (s := Ioo α θ₀) (fun θ hθ => h3 θ hθ.1 hθ.2.le) hS h6
  have h5 : ∀ θ ∈ Icc α θ₀, θ ∈ S := fun θ hθ =>
    by
    rcases hθ.1.eq_or_lt with h6 | h6
    · rwa [← h6]
    · exact h3 θ h6 hθ.2
  obtain ⟨ε, h6, h7⟩ := Metric.isOpen_iff.1 hQ α (h α h2 h5)
  obtain ⟨β, h8, h9⟩ :=
    exists_lt_of_lt_csSup hA (show α - ε < sSup A by change α - ε < α; linarith)
  refine ⟨β, h8.1, h8.2, fun θ hθ => ?_⟩
  rcases le_total α θ with h10 | h10
  · exact h θ hθ.2 fun x hx => h5 x ⟨h10.trans hx.1, hx.2⟩
  · refine h7 ?_
    rw [mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith [hθ.1]

lemma gapR (hS : IsClosed S) (hQ : IsOpen Q) (h0 : θ₀ ∈ S)
    (h : ∀ θ, θ₀ ≤ θ → Icc θ₀ θ ⊆ S → θ ∈ Q) (h1 : ∃ θ ∉ S, θ₀ < θ) :
    ∃ α ∉ S, θ₀ < α ∧ Icc θ₀ α ⊆ Q :=
  by
  obtain ⟨α, a1, a2, a3⟩ :=
    gapL (S := Neg.neg ⁻¹' S) (Q := Neg.neg ⁻¹' Q) (θ₀ := -θ₀) (hS.preimage continuous_neg)
      (hQ.preimage continuous_neg) (by simpa using h0)
      (fun θ hθ hθ' =>
        h (-θ) (by linarith) fun x hx => by
          have := hθ' (show -x ∈ Icc θ (-θ₀) from ⟨by linarith [hx.2], by linarith [hx.1]⟩);
          simpa using this)
      (by obtain ⟨θ, h2, h3⟩ := h1; exact ⟨-θ, by simpa using h2, by linarith⟩)
  exact
    ⟨-α, a1, by linarith, fun x hx => by
      have := a3 (show -x ∈ Icc α (-θ₀) from ⟨by linarith [hx.2], by linarith [hx.1]⟩);
      simpa using this⟩

end Gap

section Off
variable {T C D : Set ℂ} {Ψ : ℂ → ℂ} (X : Un T Ψ)

/-- the point of the closed half-plane with coordinates `x, θ` -/
def pt (x θ : ℝ) : ℂ := ⟨x, θ⟩

@[simp] lemma pt_re (x θ : ℝ) : (pt x θ).re = x := rfl
@[simp] lemma pt_im (x θ : ℝ) : (pt x θ).im = θ := rfl
lemma pt_eta (ζ : ℂ) : pt ζ.re ζ.im = ζ := rfl
lemma pt_cont : Continuous fun q : ℝ × ℝ => pt q.1 q.2 := Complex.equivRealProdCLM.symm.continuous
lemma pt_zero (θ : ℝ) : pt 0 θ = θ * Complex.I := by apply Complex.ext <;> simp
lemma pt_shift (x θ : ℝ) (n : ℤ) :
    pt x (θ + n * (2 * Real.pi)) = pt x θ + n * (2 * Real.pi * Complex.I) := by
  apply Complex.ext <;> simp

/-- the angles of the boundary points in `C` -/
def ang (Ψ : ℂ → ℂ) (C : Set ℂ) : Set ℝ := {θ | Ψ (pt 0 θ) ∈ C}

include X
lemma Un.bcont : Continuous fun θ => Ψ (pt 0 θ) :=
  X.cont.comp_continuous (pt_cont.comp (by fun_prop : Continuous fun θ : ℝ => ((0 : ℝ), θ)))
    fun θ => (le_refl (0 : ℝ))
lemma Un.gcont : Continuous fun q : ℝ × ℝ => Ψ (pt |q.1| q.2) :=
  X.cont.comp_continuous
    (pt_cont.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (|q.1|, q.2))) fun q =>
    abs_nonneg q.1
lemma Un.ang_closed (hC : IsClosed C) : IsClosed (ang Ψ C) := hC.preimage X.bcont
lemma Un.per' (x θ : ℝ) (n : ℤ) : Ψ (pt x (θ + n * (2 * Real.pi))) = Ψ (pt x θ) := by
  rw [pt_shift, X.per]
lemma Un.ang_per {θ : ℝ} (n : ℤ) : θ + n * (2 * Real.pi) ∈ ang Ψ C ↔ θ ∈ ang Ψ C := by
  change Ψ _ ∈ C ↔ Ψ _ ∈ C; rw [X.per']

omit X in
lemma shift_ex (y θ : ℝ) :
    ∃ n : ℤ, θ + n * (2 * Real.pi) ≤ y ∧ y < θ + n * (2 * Real.pi) + 2 * Real.pi :=
  by
  have hp := Real.two_pi_pos
  refine ⟨⌊(y - θ) / (2 * Real.pi)⌋, ?_, ?_⟩
  · have := Int.floor_le ((y - θ) / (2 * Real.pi)); rw [le_div_iff₀ hp] at this; linarith
  · have := Int.lt_floor_add_one ((y - θ) / (2 * Real.pi)); rw [div_lt_iff₀ hp] at this;
    linarith

/-- `y(t)` tends to the component of `θ₀` in `S` as `t → 0` -/
def Sided (S : Set ℝ) (y : ℝ → ℝ) (θ₀ : ℝ) : Prop :=
  ∀ θ ∉ S, (θ₀ < θ → ∀ᶠ t in 𝓝[>] 0, y t < θ) ∧ (θ < θ₀ → ∀ᶠ t in 𝓝[>] 0, θ < y t)

/-- `u` are logarithmic coordinates of the arc `γ`, which lands on `C` in the component of `θ₀` -/
structure Lf (Ψ : ℂ → ℂ) (C : Set ℂ) (γ : ℝ → ℂ) (u : ℝ → ℂ) (θ₀ : ℝ) : Prop where
  cont : ContinuousOn u (Ioo 0 1)
  pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (u t).re
  eq : ∀ t ∈ Ioo (0 : ℝ) 1, Ψ (u t) = γ t
  lim : Tendsto (fun t => (u t).re) (𝓝[>] 0) (𝓝 0)
  mem : θ₀ ∈ ang Ψ C
  side : Sided (ang Ψ C) (fun t => (u t).im) θ₀

omit X in
lemma Lf.move {γ u : ℝ → ℂ} {θ₀ θ₁ : ℝ} (h : Lf Ψ C γ u θ₀) (h1 : uIcc θ₀ θ₁ ⊆ ang Ψ C) :
    Lf Ψ C γ u θ₁ :=
  { h with
    mem := h1 right_mem_uIcc
    side := fun θ hθ => ⟨fun h2 => (h.side θ hθ).1 (by
        by_contra! h3;
            exact hθ (h1 (by rw [uIcc_of_ge (h3.trans' h2.le)]; exact ⟨h2.le, h3⟩))),
        fun h2 =>
        (h.side θ hθ).2
          (by
            by_contra! h3
            exact hθ (h1 (by rw [uIcc_of_le (h3.trans h2.le)]; exact ⟨h3, h2.le⟩)))⟩ }

lemma Lf.shift {γ u : ℝ → ℂ} {θ₀ : ℝ} (h : Lf Ψ C γ u θ₀) (n : ℤ) :
    Lf Ψ C γ (fun t => u t + n * (2 * Real.pi * Complex.I)) (θ₀ + n * (2 * Real.pi)) :=
  by
  have hre : ∀ ζ : ℂ, (ζ + n * (2 * Real.pi * Complex.I)).re = ζ.re := fun ζ => by simp
  have him : ∀ ζ : ℂ, (ζ + n * (2 * Real.pi * Complex.I)).im = ζ.im + n * (2 * Real.pi) :=
    fun ζ => by simp
  refine
    ⟨h.cont.add continuousOn_const, fun t ht => by rw [hre]; exact h.pos t ht, fun t ht =>
      by rw [X.per]; exact h.eq t ht, by simpa only [hre] using h.lim,
      (X.ang_per n).2 h.mem, fun θ hθ => ?_⟩
  have h1 : θ - n * (2 * Real.pi) ∉ ang Ψ C := fun h2 =>
    hθ (by have := (X.ang_per n).2 h2; simpa using this)
  simp only [him]
  exact
    ⟨fun h2 => ((h.side _ h1).1 (by linarith)).mono fun t ht => by linarith, fun h2 =>
      ((h.side _ h1).2 (by linarith)).mono fun t ht => by linarith⟩

/-- a compact piece of the boundary mapped into an open set -/
lemma Un.tube {O : Set ℂ} (hO : IsOpen O) {α β : ℝ} (h : ∀ θ ∈ Icc α β, Ψ (pt 0 θ) ∈ O) :
    ∃ η > 0, ∀ x ∈ Ico 0 η, ∀ θ ∈ Icc α β, Ψ (pt x θ) ∈ O :=
  by
  obtain ⟨u, v, hu, -, h1, h2, h3⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
      (isCompact_Icc (a := α) (b := β)) (hO.preimage X.gcont)
      (by rintro ⟨x, θ⟩ ⟨hx, hθ⟩; obtain rfl : x = 0 := hx; simpa using h θ hθ)
  obtain ⟨η, h4, h5⟩ := Metric.isOpen_iff.1 hu 0 (h1 rfl)
  refine ⟨η, h4, fun x hx θ hθ => ?_⟩
  have :=
    h3
      (show (x, θ) ∈ u ×ˢ v from
        ⟨h5 (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; exact hx.2),
          h2 hθ⟩)
  rwa [mem_preimage, abs_of_nonneg hx.1] at this

/-- `Ψ` is bounded on strips -/
lemma Un.strip_bdd (R : ℝ) : ∃ B : ℝ, ∀ ζ : ℂ, 0 ≤ ζ.re → ζ.re ≤ R → ‖Ψ ζ‖ ≤ B :=
  by
  obtain ⟨B, hB⟩ :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := R)).prod
            (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).image
        X.gcont |>.isBounded.exists_norm_le
  refine ⟨B, fun ζ h0 h1 => ?_⟩
  obtain ⟨n, h2, h3⟩ := shift_ex ζ.im 0
  have h4 := X.per' ζ.re (ζ.im - n * (2 * Real.pi)) n
  rw [sub_add_cancel, pt_eta] at h4
  rw [h4]
  refine hB _ ⟨(ζ.re, ζ.im - n * (2 * Real.pi)), ⟨⟨h0, h1⟩, by linarith, by linarith⟩, ?_⟩
  simp [abs_of_nonneg h0]

/-- `Re u → ∞` at the end of a vertical arc -/
lemma Lf.top {γ u : ℝ → ℂ} {θ₀ : ℝ} (h : Lf Ψ C γ u θ₀) (hγ : VA D γ) (R : ℝ) :
    ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t < δ → R < (u t).re :=
  by
  obtain ⟨B, hB⟩ := X.strip_bdd R
  obtain ⟨δ, h1, h2⟩ := hγ.top B
  refine ⟨δ, h1, fun t ht hd => ?_⟩
  by_contra! h3
  have := h2 t ht hd
  rw [← h.eq t ht] at this
  exact absurd (hB _ (h.pos t ht).le h3) (not_le.2 this)

/-- neighborhoods of the component of `θ₀` -/
lemma Un.bracket (hC : IsClosed C) {θ₀ : ℝ} (h0 : θ₀ ∈ ang Ψ C) (hne : ∃ θ, θ ∉ ang Ψ C)
    {O : Set ℂ} (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ α ∉ ang Ψ C,
      ∃ β ∉ ang Ψ C,
        α < θ₀ ∧ θ₀ < β ∧ ∃ η > 0, ∀ x ∈ Ico 0 η, ∀ θ ∈ Icc α β, Ψ (pt x θ) ∈ O :=
  by
  obtain ⟨θ₁, hθ₁⟩ := hne
  have hp := Real.two_pi_pos
  obtain ⟨n, n1, n2⟩ := shift_ex θ₀ θ₁
  have m0 := (X.ang_per (C := C) n).not.2 hθ₁
  have m1 := (X.ang_per (C := C) (n + 1)).not.2 hθ₁
  have hQ : IsOpen (ang Ψ O) := hO.preimage X.bcont
  have hSQ : ang Ψ C ⊆ ang Ψ O := fun θ hθ => hCO hθ
  obtain ⟨α, a1, a2, a3⟩ :=
    gapL (X.ang_closed hC) hQ h0 (fun θ hθ h => hSQ (h ⟨le_rfl, hθ⟩))
      ⟨_, m0, lt_of_le_of_ne n1 fun h => m0 (h ▸ h0)⟩
  obtain ⟨β, b1, b2, b3⟩ :=
    gapR (X.ang_closed hC) hQ h0 (fun θ hθ h => hSQ (h ⟨hθ, le_rfl⟩))
      ⟨_, m1, by push_cast; linarith⟩
  refine ⟨α, a1, β, b1, a2, b2, X.tube hO fun θ hθ => ?_⟩
  rcases le_total θ θ₀ with h | h
  · exact a3 ⟨hθ.1, h⟩
  · exact b3 ⟨h, hθ.2⟩

/-- **Arcs off the tree that land in the same component are homotopic.** -/
theorem Lf.hom (hC : IsClosed C) (hCD : C ⊆ D) (hDT : D ⊆ T) (hne : ∃ θ, θ ∉ ang Ψ C)
    {Co : Type*} [TopologicalSpace Co] {N : Set ℂ} {e : Co × ℝ → ℂ} {ϑ : ℂ → Co} {r : ℂ → ℝ}
    (K : Collar D N e ϑ r) {γ γ' u u' : ℝ → ℂ} {θ₀ : ℝ} (hγ : VA D γ) (hγ' : VA D γ')
    (h : Lf Ψ C γ u θ₀) (h' : Lf Ψ C γ' u' θ₀) : Hom (Fs D) (va γ hγ) (va γ' hγ') :=
  by
  have pos :
    ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ x y : ℝ, ∀ A : Set ℝ, Convex ℝ A → x ∈ A → y ∈ A → (1 - s) * x + s * y ∈ A :=
    fun s hs x y A hA hx hy => by
      have := hA hx hy (sub_nonneg.2 hs.2) hs.1 (by ring)
      simpa only [smul_eq_mul] using this
  have hv :
    VO D fun q =>
      Ψ
        (pt ((1 - q.1) * (u q.2).re + q.1 * (u' q.2).re)
          ((1 - q.1) * (u q.2).im + q.1 * (u' q.2).im)) :=
    by
    have cr := Complex.continuous_re.comp_continuousOn h.cont
    have ci := Complex.continuous_im.comp_continuousOn h.cont
    have cr' := Complex.continuous_re.comp_continuousOn h'.cont
    have ci' := Complex.continuous_im.comp_continuousOn h'.cont
    have cs : ContinuousOn (fun q : ℝ × ℝ => q.1) (Icc 0 1 ×ˢ Ioo 0 1) := continuousOn_fst
    have m2 : MapsTo (fun q : ℝ × ℝ => q.2) (Icc 0 1 ×ˢ Ioo 0 1) (Ioo 0 1) := fun q hq =>
      hq.2
    have cl :
      ∀ {f g : ℝ → ℝ},
        ContinuousOn f (Ioo 0 1) →
          ContinuousOn g (Ioo 0 1) →
            ContinuousOn (fun q : ℝ × ℝ => (1 - q.1) * f q.2 + q.1 * g q.2)
              (Icc 0 1 ×ˢ Ioo 0 1) :=
      fun hf hg =>
      ((continuousOn_const.sub cs).mul (hf.comp continuousOn_snd m2)).add
        (cs.mul (hg.comp continuousOn_snd m2))
    have hp :
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (1 - s) * (u t).re + s * (u' t).re :=
      fun s hs t ht => pos s hs _ _ (Ioi 0) (convex_Ioi 0) (h.pos t ht) (h'.pos t ht)
    refine
      ⟨X.cont.comp (pt_cont.comp_continuousOn ((cl cr cr').prodMk (cl ci ci'))) fun q hq =>
          (hp q.1 hq.1 q.2 hq.2).le,
        fun s hs t ht hD => X.out _ (hp s hs t ht) (hDT hD), fun O hO hDO => ?_, fun R =>
        ?_⟩
    · obtain ⟨α, a1, β, b1, a2, b2, η, h1, h2⟩ := X.bracket hC h.mem hne hO (hCD.trans hDO)
      have ev :
        ∀ {γ u : ℝ → ℂ},
          Lf Ψ C γ u θ₀ → ∀ᶠ t in 𝓝[>] (0 : ℝ), (u t).re < η ∧ (u t).im ∈ Icc α β :=
        fun h => by
        filter_upwards [h.lim.eventually (gt_mem_nhds h1), (h.side α a1).2 a2,
          (h.side β b1).1 b2] with t h3 h4 h5 using ⟨h3, h4.le, h5.le⟩
      obtain ⟨δ, h3, h4⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((ev h).and (ev h'))
      refine ⟨δ, h3, fun s hs t ht hd => ?_⟩
      obtain ⟨⟨h5, h6⟩, h7, h8⟩ := h4 ⟨ht.1, hd⟩
      exact
        h2 _ ⟨(hp s hs t ht).le, pos s hs _ _ (Iio η) (convex_Iio η) h5 h7⟩ _
          (pos s hs _ _ _ (convex_Icc α β) h6 h8)
    · obtain ⟨B, hB⟩ := X.top R
      obtain ⟨δ, h1, h2⟩ := h.top X hγ B
      obtain ⟨δ', h1', h2'⟩ := h'.top X hγ' B
      refine ⟨min δ δ', lt_min h1 h1', fun s hs t ht hd => hB _ ?_⟩
      exact
        pos s hs _ _ (Ioi B) (convex_Ioi B) (h2 t ht (hd.trans_le (min_le_left _ _)))
          (h2' t ht (hd.trans_le (min_le_right _ _)))
  refine VO.hom K hv hγ hγ' (fun t ht => ?_) fun t ht => ?_
  · simp only [sub_zero, one_mul, zero_mul, add_zero, pt_eta]; exact h.eq t ht
  · simp only [sub_self, one_mul, zero_mul, zero_add, pt_eta]; exact h'.eq t ht

end Off
end MLC.KahnTreeB

end Part6

section Part7

open Set Filter Topology Metric
open scoped unitInterval

namespace MLC.KahnTreeB
open MLC.AlignM
open MLC.AmpFinal (Proper Hom)

section Off
variable {T C D : Set ℂ} {Ψ : ℂ → ℂ} (X : Un T Ψ)
include X

lemma Un.gshift (ζ : ℂ) (n : ℤ) : Ψ ζ = Ψ (pt ζ.re (ζ.im - n * (2 * Real.pi))) := by
  have h4 := X.per' ζ.re (ζ.im - n * (2 * Real.pi)) n
  rw [sub_add_cancel, pt_eta] at h4; exact h4

/-- `Re u → 0` when the path tends to a point of `T` -/
lemma Un.re_lim {α : Type*} {F : Filter α} {v : α → ℂ} {c : ℂ} (hc : c ∈ T)
    (hp : ∀ᶠ t in F, 0 < (v t).re) (hv : Tendsto (fun t => Ψ (v t)) F (𝓝 c)) :
    Tendsto (fun t => (v t).re) F (𝓝 0) :=
  by
  rw [tendsto_order]
  refine ⟨fun b hb => hp.mono fun t ht => hb.trans ht, fun ε hε => ?_⟩
  obtain ⟨R, hR⟩ := X.bdd (‖c‖ + 1)
  have hK :
    IsCompact ((fun q : ℝ × ℝ => Ψ (pt |q.1| q.2)) '' (Icc ε R ×ˢ Icc 0 (2 * Real.pi))) :=
    (isCompact_Icc.prod isCompact_Icc).image X.gcont
  have hcK : c ∉ (fun q : ℝ × ℝ => Ψ (pt |q.1| q.2)) '' (Icc ε R ×ˢ Icc 0 (2 * Real.pi)) :=
    by
    rintro ⟨q, hq, h⟩
    exact
      X.out (pt |q.1| q.2) (abs_pos.2 (by linarith [hq.1.1] : q.1 > 0).ne')
        (show Ψ (pt |q.1| q.2) ∈ T from (show Ψ (pt |q.1| q.2) = c from h) ▸ hc)
  filter_upwards [hp, hv.eventually (hK.isClosed.isOpen_compl.mem_nhds hcK),
    hv.eventually (ball_mem_nhds c one_pos)] with t h1 h2 h3
  by_contra! h4
  refine h2 ?_
  obtain ⟨n, n1, n2⟩ := shift_ex (v t).im 0
  refine
    ⟨((v t).re, (v t).im - n * (2 * Real.pi)), ⟨⟨h4, hR _ h1 ?_⟩, by linarith, by linarith⟩,
      ?_⟩
  · have := norm_sub_norm_le (Ψ (v t)) c
    have h5 : ‖Ψ (v t) - c‖ < 1 := by rw [← dist_eq_norm]; exact h3
    linarith
  · simp only [abs_of_pos h1]; exact (X.gshift (v t) n).symm

/-- **Arcs off the tree land in a component.** -/
theorem Un.land (hCT : C ⊆ T) (hne : ∃ θ, θ ∉ ang Ψ C) {γ : ℝ → ℂ} (hγ : VA D γ) (h0 : γ 0 ∈ C)
    (ha : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ T) :
    ∃ u θ₀, Lf Ψ C γ u θ₀ ∧ Ψ (pt 0 θ₀) = γ 0 := by
  obtain ⟨u, u1, u2⟩ := X.lift γ (hγ.cont.mono Ioo_subset_Ico_self) ha
  have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have hl : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0)) := ((hγ.cont 0 ⟨le_rfl, one_pos⟩).mono_left
      (nhdsWithin_mono 0 Ioo_subset_Ico_self)).mono_left (by rw [nhdsWithin_Ioo_eq_nhdsGT one_pos])
  have hl' : Tendsto (fun t => Ψ (u t)) (𝓝[>] 0) (𝓝 (γ 0)) := hl.congr' (hI.mono fun t ht => ((u2
      t ht).2).symm)
  have hre := X.re_lim (hCT h0) (hI.mono fun t ht => (u2 t ht).1) hl'
  -- the angle avoids the points off `S`
  have A : ∀ θ ∉ ang Ψ C, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ n : ℤ, (u t).im ≠ θ + n * (2 * Real.pi) :=
      fun θ hθ => by
    obtain ⟨O, O', o1, o2, o3, o4, o5⟩ := t2_separation (show Ψ (pt 0 θ) ≠ γ 0 from fun h => hθ
        (show Ψ _ ∈ C from h ▸ h0))
    obtain ⟨η, h1, h2⟩ := X.tube o1 (α := θ) (β := θ)
      (fun θ' h => by obtain rfl : θ' = θ := le_antisymm h.2 h.1; exact o3)
    filter_upwards [hI, hre.eventually (gt_mem_nhds h1), hl'.eventually (o2.mem_nhds o4)]
        with t h3 h4 h5 n hn
    refine Set.disjoint_left.1 o5 (h2 (u t).re ⟨(u2 t h3).1.le, h4⟩ θ ⟨le_rfl, le_rfl⟩) ?_
    have := X.gshift (u t) n
    rw [hn, add_sub_cancel_right] at this
    rw [← this]; exact h5
  have hcim : ContinuousOn (fun t => (u t).im) (Ioo 0 1) :=
      Complex.continuous_im.comp_continuousOn u1
  have B : ∀ θ ∉ ang Ψ C, ∃ δ > 0, ∀ n : ℤ, (∀ t ∈ Ioo 0 δ, (u t).im < θ + n * (2 * Real.pi))
      ∨ ∀ t ∈ Ioo 0 δ, θ + n * (2 * Real.pi) < (u t).im := fun θ hθ => by
    obtain ⟨δ, h1, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((A θ hθ).and hI)
    refine ⟨δ, h1, fun n => ?_⟩
    have h3 : IsPreconnected ((fun t => (u t).im) '' Ioo 0 δ) := isPreconnected_Ioo.image _
        (hcim.mono fun t ht => (h2 ht).2)
    rcases h3.subset_or_subset isOpen_Iio isOpen_Ioi (Set.disjoint_left.2 fun x (h : x < θ + n *
        (2 * Real.pi)) (h' : θ + n * (2 * Real.pi) < x) => lt_asymm h h')
      (by rintro _ ⟨t, ht, rfl⟩; exact lt_or_gt_of_ne ((h2 ht).1 n)) with h | h
    · exact Or.inl fun t ht => h ⟨t, ht, rfl⟩
    · exact Or.inr fun t ht => h ⟨t, ht, rfl⟩
  obtain ⟨θ₁, hθ₁⟩ := hne
  obtain ⟨δ, d1, d2⟩ := B θ₁ hθ₁
  have dm : δ / 2 ∈ Ioo 0 δ := ⟨by linarith, by linarith⟩
  obtain ⟨n, n1, n2⟩ := shift_ex (u (δ / 2)).im θ₁
  have e1 := (d2 n).resolve_left fun h => absurd (h _ dm) (not_lt.2 n1)
  have e2 := (d2 (n + 1)).resolve_right fun h => absurd (h _ dm) (not_lt.2 (by push_cast; linarith))
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (u t).im ∈ Icc (θ₁ + n * (2 * Real.pi)) (θ₁ + ((n + 1 : ℤ) : ℝ)
      * (2 * Real.pi)) := by
    filter_upwards [Ioo_mem_nhdsGT d1] with t ht using ⟨(e1 t ht).le, (e2 t ht).le⟩
  obtain ⟨θ₀, -, hθ₀⟩ := isCompact_Icc.exists_mapClusterPt_of_frequently hev.frequently
  have hm : Ψ (pt 0 θ₀) = γ 0 := by
    by_contra h
    obtain ⟨O, O', o1, o2, o3, o4, o5⟩ := t2_separation h
    have h1 : {q : ℝ × ℝ | Ψ (pt |q.1| q.2) ∈ O} ∈ 𝓝 ((0 : ℝ), θ₀) := (o1.preimage
        X.gcont).mem_nhds (by simpa using o3)
    obtain ⟨a, ha, b, hb, hab⟩ := mem_nhds_prod_iff.1 h1
    obtain ⟨t, h2, h3, h4, h5⟩ := ((hθ₀.frequently hb).and_eventually (hI.and ((hre.eventually
        ha).and (hl'.eventually (o2.mem_nhds o4))))).exists
    have h6 := hab (show ((u t).re, (u t).im) ∈ a ×ˢ b from ⟨h4, h2⟩)
    rw [mem_ofPred_eq, abs_of_pos (u2 t h3).1, pt_eta] at h6
    exact Set.disjoint_left.1 o5 h6 h5
  have hmem : θ₀ ∈ ang Ψ C := show Ψ _ ∈ C from hm ▸ h0
  refine ⟨u, θ₀, ⟨u1, fun t ht => (u2 t ht).1, fun t ht => (u2 t ht).2, hre, hmem,
      fun θ hθ => ?_⟩, hm⟩
  obtain ⟨ε, h1, h2⟩ := B θ hθ
  have h3 := h2 0
  simp only [Int.cast_zero, zero_mul, add_zero] at h3
  have h4 : ∀ {P : ℝ → Prop}, (∀ t ∈ Ioo 0 ε, P t) → ∀ᶠ t in 𝓝[>] (0 : ℝ), P t :=
      fun h => by filter_upwards [Ioo_mem_nhdsGT h1] with t ht using h t ht
  constructor
  · intro h5
    refine h4 (h3.resolve_right fun h6 => ?_)
    obtain ⟨t, h7, h8⟩ := ((hθ₀.frequently (Iio_mem_nhds h5)).and_eventually (h4 h6)).exists
    exact lt_asymm h7 h8
  · intro h5
    refine h4 (h3.resolve_left fun h6 => ?_)
    obtain ⟨t, h7, h8⟩ := ((hθ₀.frequently (Ioi_mem_nhds h5)).and_eventually (h4 h6)).exists
    exact lt_asymm h7 h8

/-! ### Radial arcs -/

omit X in
/-- the image of the horizontal ray at `θ` -/
noncomputable def rad (Ψ : ℂ → ℂ) (θ : ℝ) (t : ℝ) : ℂ := Ψ (pt (t / (1 - t)) θ)

omit X in
lemma q_cont : ContinuousOn (fun t : ℝ => t / (1 - t)) (Ico 0 1) := by
  have h : ContinuousOn (fun t : ℝ => 1 - t) (Ico 0 1) := continuousOn_const.sub continuousOn_id
  exact ContinuousOn.div continuousOn_id h fun t ht => (sub_pos.2 ht.2).ne'

omit X in
lemma q_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < t / (1 - t) := div_pos ht.1 (by linarith [ht.2])

omit X in
lemma q_top (R : ℝ) : ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t < δ → R < t / (1 - t) := by
  refine ⟨1 / (|R| + 2), by positivity, fun t ht hd => ?_⟩
  have h1 : 0 < 1 - t := by linarith [ht.2]
  rw [lt_div_iff₀ (by positivity)] at hd
  rw [lt_div_iff₀ h1]
  nlinarith [le_abs_self R, abs_nonneg R]

lemma rad_VA (hDT : D ⊆ T) {θ : ℝ} (h : Ψ (pt 0 θ) ∈ D) : VA D (rad Ψ θ) :=
  by
  refine
    ⟨X.cont.comp (pt_cont.comp_continuousOn (q_cont.prodMk continuousOn_const)) fun t ht =>
        (div_nonneg ht.1 (by linarith [ht.2]) : 0 ≤ t / (1 - t)),
      by simpa [rad] using h, fun t ht hD => X.out _ (q_pos ht) (hDT hD), fun R => ?_⟩
  obtain ⟨B, hB⟩ := X.top R
  obtain ⟨δ, h1, h2⟩ := q_top B
  exact ⟨δ, h1, fun t ht hd => hB _ (h2 t ht hd)⟩

omit X in
lemma rad_Lf {θ : ℝ} (h : θ ∈ ang Ψ C) : Lf Ψ C (rad Ψ θ) (fun t => pt (t / (1 - t)) θ) θ :=
  by
  refine
    ⟨pt_cont.comp_continuousOn
        ((q_cont.mono Ioo_subset_Ico_self).prodMk continuousOn_const),
      fun t ht => q_pos ht, fun t _ => rfl, ?_, h, fun θ' _ =>
      ⟨fun h => Eventually.of_forall fun _ => h, fun h => Eventually.of_forall fun _ => h⟩⟩
  have h0 : ContinuousAt (fun t : ℝ => 1 - t) 0 := continuousAt_const.sub continuousAt_id
  have h1 : ContinuousAt (fun t : ℝ => t / (1 - t)) 0 :=
    ContinuousAt.div continuousAt_id h0 (sub_pos.2 (zero_lt_one' ℝ)).ne'
  have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa using h2

lemma rad_inj (hDT : D ⊆ T) {θ : ℝ} (h : Ψ (pt 0 θ) ∈ D) :
    Function.Injective (va (rad Ψ θ) (rad_VA X hDT h)) :=
  by
  have hv := rad_VA X hDT h
  have key : ∀ s t : I, (s : ℝ) < 1 → va _ hv s = va _ hv t → (s : ℝ) = t := fun s t hs e =>
    by
    have ht : (t : ℝ) < 1 :=
      lt_of_le_of_ne t.property.2 fun h =>
        by
        obtain rfl : t = 1 := Subtype.ext h
        rw [va_of hv hs, va_one] at e; exact OnePoint.coe_ne_infty _ e
    rw [va_of hv hs, va_of hv ht] at e
    have e := OnePoint.coe_injective e
    have s1 : 0 < 1 - (s : ℝ) := by linarith
    have t1 : 0 < 1 - (t : ℝ) := by linarith
    rcases eq_or_lt_of_le s.property.1 with h2 | h2 <;>
        rcases eq_or_lt_of_le t.property.1 with h3 | h3
    · rw [← h2, ← h3]
    · exfalso
      have h5 : rad Ψ θ s ∈ T := by rw [← h2]; simpa [rad] using hDT h
      rw [e] at h5; exact X.out _ (q_pos ⟨h3, ht⟩) h5
    · exfalso
      have h5 : rad Ψ θ t ∈ T := by rw [← h3]; simpa [rad] using hDT h
      rw [← e] at h5; exact X.out _ (q_pos ⟨h2, hs⟩) h5
    · obtain ⟨n, hn⟩ := X.inj _ _ (q_pos ⟨h2, hs⟩) (q_pos ⟨h3, ht⟩) e
      have h6 : (s : ℝ) / (1 - s) = (t : ℝ) / (1 - t) := by
        simpa [pt] using congrArg Complex.re hn
      rw [div_eq_div_iff s1.ne' t1.ne'] at h6
      linarith
  intro s t e
  rcases lt_or_eq_of_le s.property.2 with h1 | h1
  · exact Subtype.ext (key s t h1 e)
  · rcases lt_or_eq_of_le t.property.2 with h2 | h2
    · exact Subtype.ext (key t s h2 e.symm).symm
    · exact Subtype.ext (h1.trans h2.symm)

/-- points off `T` near `C` are joined to `C` by short paths off `T` -/
lemma Un.near_path (hC : IsClosed C) (hCT : C ⊆ T) {O : Set ℂ} (hO : IsOpen O)
    (hCO : C ⊆ O) :
    ∃ ε > 0,
      ∀ w ∉ T,
        (∃ c ∈ C, dist w c < ε) →
          ∃ θ ∈ ang Ψ C,
            ∃ ζ : ℂ,
              0 < ζ.re ∧
                Ψ ζ = w ∧
                  ∀ s ∈ Icc (0 : ℝ) 1, Ψ (pt (s * ζ.re) ((1 - s) * θ + s * ζ.im)) ∈ O :=
  by
  by_contra! hcon
  choose w w1 w2 w3 using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  choose c c1 c2 using w2
  choose ζ' z1 z2 using fun n => X.onto (w n) (w1 n)
  choose k k1 k2 using fun n => shift_ex (ζ' n).im 0
  let ζ : ℕ → ℂ := fun n => pt (ζ' n).re ((ζ' n).im - k n * (2 * Real.pi))
  have z3 : ∀ n, Ψ (ζ n) = w n := fun n => by
    rw [← z2 n]
    exact (X.gshift (ζ' n) (k n)).symm
  obtain ⟨c₀, hc₀, ν, hν, hlim⟩ := (X.cpt.of_isClosed_subset hC hCT).tendsto_subseq c1
  have hw : Tendsto (w ∘ ν) atTop (𝓝 c₀) :=
    by
    refine tendsto_of_tendsto_of_dist hlim ?_
    refine
      squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hν.tendsto_atTop)
    rw [dist_comm]; exact (c2 (ν n)).le
  have hre :=
    X.re_lim (v := fun n => ζ (ν n)) (hCT hc₀) (Eventually.of_forall fun n => z1 (ν n))
      (hw.congr fun n => (z3 (ν n)).symm)
  obtain ⟨θ, -, μ, hμ, hθ⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).tendsto_subseq (x := fun n =>
      (ζ (ν n)).im) fun n => by
      have h₀ := k1 (ν n)
      have h₁ := k2 (ν n)
      simp only [ζ, pt_im]
      exact ⟨by linarith, by linarith⟩
  have hq :
    Tendsto (fun n => ((ζ (ν (μ n))).re, (ζ (ν (μ n))).im)) atTop (𝓝 ((0 : ℝ), θ)) :=
    (hre.comp hμ.tendsto_atTop).prodMk_nhds hθ
  have h1 : Ψ (pt 0 θ) = c₀ :=
    by
    have h2 := (X.gcont.tendsto ((0 : ℝ), θ)).comp hq
    simp only [abs_zero] at h2
    refine tendsto_nhds_unique (h2.congr fun n => ?_) (hw.comp hμ.tendsto_atTop)
    simp only [Function.comp_apply]
    rw [abs_of_pos (show 0 < (ζ (ν (μ n))).re from z1 _), pt_eta, z3]
  have h2 : {q : ℝ × ℝ | Ψ (pt |q.1| q.2) ∈ O} ∈ 𝓝 ((0 : ℝ), θ) :=
    (hO.preimage X.gcont).mem_nhds (by simpa [h1] using hCO hc₀)
  obtain ⟨η, h3, h4⟩ := Metric.mem_nhds_iff.1 h2
  obtain ⟨n, hn⟩ := (hq.eventually (ball_mem_nhds _ h3)).exists
  rw [Prod.dist_eq, max_lt_iff] at hn
  obtain ⟨s, hs, h5⟩ :=
    w3 (ν (μ n)) θ (show Ψ _ ∈ C from h1 ▸ hc₀) (ζ (ν (μ n))) (z1 _) (z3 _)
  refine h5 ?_
  have h6 := z1 (ν (μ n))
  have h7 : 0 ≤ s * (ζ (ν (μ n))).re := mul_nonneg hs.1 h6.le
  have h8 :=
    h4
      (show (s * (ζ (ν (μ n))).re, (1 - s) * θ + s * (ζ (ν (μ n))).im) ∈ ball ((0 : ℝ), θ) η
        by
        rw [mem_ball, Prod.dist_eq, max_lt_iff]
        simp only [Real.dist_eq] at hn ⊢
        refine ⟨lt_of_le_of_lt ?_ hn.1, lt_of_le_of_lt ?_ hn.2⟩
        · rw [sub_zero, sub_zero, abs_mul, abs_of_nonneg hs.1];
          exact mul_le_of_le_one_left (abs_nonneg _) hs.2
        · rw [show (1 - s) * θ + s * (ζ (ν (μ n))).im - θ = s * ((ζ (ν (μ n))).im - θ) by
              ring,
            abs_mul, abs_of_nonneg hs.1];
          exact mul_le_of_le_one_left (abs_nonneg _) hs.2)
  rwa [mem_ofPred_eq, abs_of_nonneg h7] at h8

end Off
end MLC.KahnTreeB

end Part7

section Part8

open Set Filter Topology Metric

namespace MLC.KahnTreeB

/-! ## 9. Separation -/

section Sep
variable {T C : Set ℂ} {Ψ : ℂ → ℂ} (X : Un T Ψ)
include X

lemma Un.inj' {x x' θ θ' : ℝ} (hx : 0 < x) (hx' : 0 < x') (h1 : θ - θ' < 2 * Real.pi)
    (h2 : -(2 * Real.pi) < θ - θ') (h : Ψ (pt x θ) = Ψ (pt x' θ')) : x = x' ∧ θ = θ' :=
  by
  obtain ⟨n, hn⟩ := X.inj _ _ hx hx' h
  rw [← pt_shift] at hn
  have h3 : x = x' := congrArg Complex.re hn
  have h4 : θ = θ' + n * (2 * Real.pi) := congrArg Complex.im hn
  have hp := Real.two_pi_pos
  have h5 : n = 0 := by
    have h6 : (n : ℝ) < 1 := by by_contra! h; nlinarith
    have h7 : (-1 : ℝ) < n := by by_contra! h; nlinarith
    have h6 : n < 1 := by exact_mod_cast h6
    have h7 : -1 < n := by exact_mod_cast h7
    omega
  exact ⟨h3, by rw [h4, h5]; simp⟩

open scoped Real in
open Complex (re im abs_re_le_norm) in
include X in
/-- the coordinates of the complement of `T` are rays -/
theorem Un.ex : StarRot.Ex (fun θ t => Ψ (pt t (2 * π * θ))) T :=
  by
  have hp := Real.two_pi_pos
  refine
    ⟨X.cont.comp
        (pt_cont.comp
            (by fun_prop : Continuous fun q : ℝ × ℝ => (q.2, 2 * π * q.1))).continuousOn
        fun q hq => show (0 : ℝ) ≤ q.2 from le_of_lt hq.2,
      fun O hO oO => isOpen_iff_mem_nhds.2 ?_, fun θ θ' t t' ht ht' => ⟨fun h => ?_, ?_⟩,
      fun B hB => ?_, fun θ t ht => X.out _ ht⟩
  · rintro _ ⟨⟨θ₀, x₀⟩, h0, rfl⟩
    have hx : 0 < x₀ := (hO h0).2
    obtain ⟨M, hM⟩ := X.bdd (‖Ψ (pt x₀ (2 * π * θ₀))‖ + 1)
    have gc : Continuous fun q : ℝ × ℝ => Ψ (pt |q.2| (2 * π * q.1)) :=
      X.gcont.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.2, 2 * π * q.1))
    have cF :=
      ((isCompact_Icc (a := θ₀ - 1 / 2) (b := θ₀ + 1 / 2)).prod
              (isCompact_Icc (a := (0 : ℝ)) (b := M))).diff
          oO |>.image
        gc
    have hq :
      Ψ (pt x₀ (2 * π * θ₀)) ∉
        (fun q : ℝ × ℝ => Ψ (pt |q.2| (2 * π * q.1))) ''
          ((Icc (θ₀ - 1 / 2) (θ₀ + 1 / 2) ×ˢ Icc 0 M) \ O) :=
      by
      rintro ⟨⟨θ, x⟩, ⟨⟨h1, h2⟩, h3⟩, h4⟩
      rcases h2.1.eq_or_lt with h5 | h5
      · exact X.out (pt x₀ (2 * π * θ₀)) hx (h4 ▸ X.bd _ (abs_eq_zero.2 h5.symm))
      · simp only [abs_of_pos h5] at h4
        obtain ⟨e1, e2⟩ := X.inj' h5 hx (by nlinarith [h1.2]) (by nlinarith [h1.1]) h4
        dsimp only at e1 e2; exact h3 (by rwa [e1, mul_left_cancel₀ hp.ne' e2])
    filter_upwards [cF.isClosed.isOpen_compl.mem_nhds hq,
      X.cpt.isClosed.isOpen_compl.mem_nhds (X.out _ hx), ball_mem_nhds _ one_pos] with w h1
      h2 h3
    obtain ⟨ζ, z1, rfl⟩ := X.onto w h2
    obtain ⟨n, n1, n2⟩ := shift_ex ζ.im (2 * π * (θ₀ - 1 / 2))
    have e : 2 * π * ((ζ.im - n * (2 * π)) / (2 * π)) = ζ.im - n * (2 * π) := by field_simp
    refine
      by_contra fun hn =>
        h1
          ⟨((ζ.im - n * (2 * π)) / (2 * π), ζ.re),
            ⟨⟨⟨?_, ?_⟩, z1.le, hM ζ z1 ?_⟩, fun h => hn ⟨_, h, ?_⟩⟩, ?_⟩
    · rw [le_div_iff₀ hp]; linarith
    · rw [div_le_iff₀ hp]; linarith
    · linarith [norm_le_norm_add_norm_sub' (Ψ ζ) (Ψ (pt x₀ (2 * π * θ₀))),
        mem_ball_iff_norm.1 h3]
    · simp only [e, ← X.gshift]
    · simp only [e, abs_of_pos z1, ← X.gshift]
  · obtain ⟨n, hn⟩ := X.inj _ _ ht' ht h.symm
    rw [← pt_shift] at hn
    exact
      ⟨(congrArg re hn).symm, n,
        mul_left_cancel₀ hp.ne'
          (by have := congrArg im hn; simp only [pt_im] at this; rw [this]; ring)⟩
  · rintro ⟨rfl, n, rfl⟩
    rw [← X.per' t (2 * π * θ) n]; ring_nf
  · obtain ⟨R, hR⟩ := hB.exists_norm_le
    obtain ⟨M, hM⟩ := X.top R
    exact ⟨M + 1, fun θ t ht _ h => absurd (hR _ h) (not_le.2 (hM _ (by simp; linarith)))⟩

open scoped Real in
open Complex (re im) in
open MLC.StarRot (Ld ry) in
open MLC.StarRot.Ex (sep2) in
open MLC.Sides (crosscut link noint two_points) in
/--
**Crosscuts separate.** If the angles `θ₀, θ₁` land on the continuum `C ⊆ T`, then no connected
subset of `T \ C` contains the landing points of angles on both sides.
-/
theorem Un.sep (hJan : Fib.Janiszewski) (hC : IsCompact C) (hCp : IsPreconnected C)
    (hCT : C ⊆ T) {θ₀ θ₁ η₁ η₂ : ℝ} (h0 : θ₀ ∈ ang Ψ C) (h1 : θ₁ ∈ ang Ψ C) (e1 : θ₀ < η₁)
    (e2 : η₁ < θ₁) (e3 : θ₁ - 2 * Real.pi < η₂) (e4 : η₂ < θ₀) (hη₁ : η₁ ∉ ang Ψ C)
    (hη₂ : η₂ ∉ ang Ψ C)
    (hY : ∀ w ∈ T \ C, ∃ Y ⊆ T \ C, IsPreconnected Y ∧ w ∈ Y ∧ ∃ η, Ψ (pt 0 η) ∈ Y)
    {S : Set ℂ} (hS : S ⊆ T \ C) (hSp : IsPreconnected S) (s1 : Ψ (pt 0 η₁) ∈ S)
    (s2 : Ψ (pt 0 η₂) ∈ S) : False :=
  by
  have hp := Real.two_pi_pos
  have E := ex X
  have turn : ∀ θ, ∃ x, θ = 2 * π * x := fun θ => ⟨θ / (2 * π), by field_simp⟩
  obtain ⟨A, rfl⟩ := turn θ₀; obtain ⟨B, rfl⟩ := turn θ₁; obtain ⟨α, rfl⟩ := turn η₁;
  obtain ⟨β, rfl⟩ := turn η₂
  have hAα : A < α := lt_of_mul_lt_mul_left e1 hp.le
  have hαB : α < B := lt_of_mul_lt_mul_left e2 hp.le
  have hβA : β < A := lt_of_mul_lt_mul_left e4 hp.le
  have hBβ : B < β + 1 := lt_of_mul_lt_mul_left (by linarith) hp.le
  set r : ℝ → ℝ → ℂ := fun θ t => Ψ (pt t (2 * π * θ)) with hr
  have ld : ∀ θ, Ld r θ (Ψ (pt 0 (2 * π * θ))) := fun θ =>
    by
    refine
      ((X.gcont.comp (by fun_prop : Continuous fun t : ℝ => (t, 2 * π * θ))).tendsto' 0 _
              (by simp)).mono_left
          nhdsWithin_le_nhds |>.congr'
        ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using by
      simp only [Function.comp, abs_of_pos (mem_Ioi.1 ht), hr]
        -- `C` does not separate the plane
  have out : (fun q : ℝ × ℝ => r q.1 q.2) '' (univ ×ˢ Ioi 0) ⊆ Cᶜ := by
    rintro _ ⟨q, hq, rfl⟩ h; exact E.esc _ _ hq.2 (hCT h)
  have pO := E.pre (isPreconnected_univ.prod isPreconnected_Ioi) Subset.rfl
  have fC : IsPreconnected Cᶜ :=
    isPreconnected_of_forall (r 0 1) fun w hw =>
      by
      by_cases hwT : w ∈ T
      · obtain ⟨Y, y1, y2, y3, η, y4⟩ := hY w ⟨hwT, hw⟩
        obtain ⟨x, rfl⟩ := turn η
        have h2 :
          Ψ (pt 0 (2 * π * x)) ∈
            closure ((fun q : ℝ × ℝ => r q.1 q.2) '' (univ ×ˢ Ioi 0)) :=
          mem_closure_of_tendsto (ld x)
            (by
              filter_upwards [self_mem_nhdsWithin] with t ht using
                ⟨(x, t), ⟨trivial, ht⟩, rfl⟩)
        exact
          ⟨insert _ _ ∪ Y, union_subset (insert_subset (y1 y4).2 out) fun y hy => (y1 hy).2,
            .inl (.inr ⟨(0, 1), ⟨trivial, mem_Ioi.2 one_pos⟩, rfl⟩), .inr y3,
            IsPreconnected.union _ (mem_insert _ _) y4
              (pO.subset_closure (subset_insert _ _) (insert_subset h2 subset_closure)) y2⟩
      · obtain ⟨ζ, z1, rfl⟩ := X.onto w hwT
        obtain ⟨x, hx⟩ := turn ζ.im
        exact
          ⟨_, out, ⟨(0, 1), ⟨trivial, mem_Ioi.2 one_pos⟩, rfl⟩,
            ⟨(x, ζ.re), ⟨trivial, z1⟩, by simp only [hr, ← hx, pt_eta]⟩, pO⟩
            -- the rays to the two points of `S` avoid the cut
  have off :
    ∀ {x x'},
      2 * π * x ∉ ang Ψ C →
        2 * π * x' ∈ ang Ψ C →
          (∀ n : ℤ, x' ≠ x + n) →
            ry r (Ψ (pt 0 (2 * π * x))) x ⊆ (ry r (Ψ (pt 0 (2 * π * x'))) x')ᶜ :=
    fun {x x'} hx hx' hn =>
    by
    rintro _ (rfl | ⟨t, ht, rfl⟩) (h | ⟨t', ht', h⟩)
    · exact hx (show Ψ _ ∈ C from h ▸ hx')
    · exact E.esc _ _ ht' (h ▸ X.bd _ rfl)
    · exact E.esc _ _ ht (h ▸ X.bd _ rfl)
    · obtain ⟨-, n, h⟩ := (E.inj _ _ _ _ ht ht').1 h.symm; exact hn n h
  have offC : ∀ {x}, 2 * π * x ∉ ang Ψ C → ry r (Ψ (pt 0 (2 * π * x))) x ⊆ Cᶜ := fun hx =>
    by
    rintro _ (rfl | ⟨t, ht, rfl⟩) h
    exacts [hx h, E.esc _ _ ht (hCT h)]
  have neg : ∀ {x x' : ℝ} {n : ℤ}, x' = x + n → x = x' + (-n : ℤ) := fun h => by
    push_cast
    linarith
  refine
    sep2 E hJan hC hCp fC (fun θ t ht h => E.esc _ _ ht (hCT h)) h0 h1 (ld A) (ld B)
      (hAα.trans hαB) (by linarith) (α := α) (β := β + 1) (s := 1) (s' := 1) ⟨hAα, hαB⟩
      ⟨hBβ, by linarith⟩ one_pos one_pos
      ((hSp.union _ s1 (Or.inl rfl) (E.ry_conn (ld α))).union _ (Or.inl s2) (Or.inl rfl)
        (E.ry_conn (ld β)))
      (.inl (.inr (.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩)))
      (.inr (.inr ⟨1, mem_Ioi.2 one_pos, by simpa using (E.add β 1 one_pos).symm⟩)) ?_
  refine union_subset (union_subset (fun w hw h => ?_) fun w hw h => ?_) fun w hw h => ?_
  · rcases h with h | (h | ⟨t, ht, rfl⟩) | (h | ⟨t, ht, rfl⟩)
    exacts [(hS hw).2 h, (hS hw).2 (h ▸ h0), E.esc _ _ ht (hS hw).1, (hS hw).2 (h ▸ h1),
      E.esc _ _ ht (hS hw).1]
  · rcases h with h | h | h
    exacts [offC hη₁ hw h, off hη₁ h0 (fun n h => noint hAα (by linarith) _ (neg h)) hw h,
      off hη₁ h1 (noint hαB (by linarith)) hw h]
  · rcases h with h | h | h
    exacts [offC hη₂ hw h, off hη₂ h0 (noint hβA (by linarith)) hw h,
      off hη₂ h1 (noint (by linarith) hBβ) hw h]

end Sep
end MLC.KahnTreeB

end Part8

section Part9

open Set Filter Topology Metric
open MLC.Thurston (z)

namespace MLC.KahnTreeB
open MLC.Prim MLC.AlignM

/-! ## 10. The corners of the tree -/

section Corner
variable {a : ℂ} {p : ℕ} [NeZero p] {φ : Set ℂ → ℂ → ℂ} (M : Prim.Model a p φ)
  (H : Height.Model a p) (hJ : JordanFact) (hAF : ArcFact)

local notation "⟦" x ", " y "⟧" => seg (fill a) φ x y

include M H
omit [NeZero p] M H in
lemma DD_sub (j : ZMod p) : DD a p j ⊆ (tree a p φ) := fun _ h => Or.inl (mem_iUnion.2 ⟨j, h⟩)

lemma DD_cpt (j : ZMod p) : IsCompact (DD a p j) := by rw [V_eq M H]; exact V_compact M _
lemma DD_conn (j : ZMod p) : IsPreconnected (DD a p j) := by rw [V_eq M H]; exact (comp_V M
    _).conn.closure

omit M in
lemma DD_disj {i j : ZMod p} (h : i ≠ j) : Disjoint (DD a p i) (DD a p j) :=
  H.disj _ i.val_lt _ j.val_lt fun h' => h (ZMod.val_injective p h')

/-- the boundary of a disk is infinite -/
lemma bdry_inf (j : ZMod p) : (DD a p j ∩ frontier (fill a)).Infinite :=
  by
  have hV := comp_V M j.val
  have h1 : sphere (0 : ℂ) 1 ⊆ φ (U a j.val) '' (DD a p j ∩ frontier (fill a)) :=
    fun u hu =>
    by
    have h2 : u ∈ φ (U a j.val) '' closure (U a j.val) :=
      by rw [M.cont.im _ hV]; exact sphere_subset_closedBall hu
    obtain ⟨x, hx, rfl⟩ := h2
    refine ⟨x, ⟨V_eq M H j ▸ hx, subset_closure (V_fill M hx), fun h => ?_⟩, rfl⟩
    have h3 : φ (U a j.val) x ∈ ball (0 : ℂ) 1 := by
      rw [← M.cont.im' _ hV]
      exact ⟨x, hV.mem_of_int hx h, rfl⟩
    rw [mem_ball_zero_iff] at h3; rw [mem_sphere_zero_iff_norm] at hu; linarith
  have h2 : (sphere (0 : ℂ) 1).Infinite :=
    by
    have h3 : (sphere (0 : ℂ) 1).Nontrivial := ⟨1, by simp, -1, by simp, by norm_num⟩
    exact
      (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0
            1).infinite_of_nontrivial
        h3
  exact fun h => h2 ((h.image _).subset h1)

include hJ hAF

omit H in
lemma front_T {x : ℂ} (hx : x ∈ (tree a p φ)) (h : x ∈ frontier (fill a)) :
    x ∈ frontier (tree a p φ) :=
  ⟨subset_closure hx, fun h' => h.2 (interior_mono (KahnTree.tree_sub M hJ hAF) h')⟩

/-- points of the tree off the disks are boundary points -/
lemma off_front {w : ℂ} (hw : w ∈ (tree a p φ)) (hD : w ∉ 𝒟 a p) :
    w ∈ frontier (tree a p φ) :=
  by
  refine ⟨subset_closure hw, fun h => ?_⟩
  have h2 := interior_mono (KahnTree.tree_sub M hJ hAF) h
  have hV : Comp (fill a) (connectedComponentIn (interior (fill a)) w) := ⟨w, h2, rfl⟩
  have hwV := mem_connectedComponentIn h2
  set V := connectedComponentIn (interior (fill a)) w
  have hne : ∀ i, V ≠ U a i := fun i h =>
    hD (mem_iUnion.2 ⟨(i : ZMod p), by rw [← V_eq' M H]; exact subset_closure (h ▸ hwV)⟩)
  obtain ⟨E, hE, hE'⟩ := tree_reg M H hAF hV hne
  have hcV : IsCompact (closure V) :=
    M.cont.compact.of_isClosed_subset isClosed_closure (M.cont.cl_sub hV)
  obtain ⟨ψ, p1, p2⟩ := exists_inv hcV (M.cont.cont V hV) (M.cont.inj V hV)
  rw [M.cont.im V hV] at p1
  have ho : IsOpen (ball (0 : ℂ) 1 ∩ ψ ⁻¹' interior (tree a p φ)) :=
    (p1.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball isOpen_interior
  have hne' : (ball (0 : ℂ) 1 ∩ ψ ⁻¹' interior (tree a p φ)).Nonempty :=
    ⟨φ V w, by rw [← M.cont.im' V hV]; exact ⟨w, hwV, rfl⟩, by
      rw [mem_preimage, p2 w (subset_closure hwV)]; exact h⟩
  refine
    (ho.measure_pos MeasureTheory.volume hne').ne'
      (MeasureTheory.measure_mono_null ?_
        ((MeasureTheory.measure_biUnion_null_iff hE.countable).2 fun e _ => ray_null e))
  rintro q ⟨hq, hq'⟩
  rw [← M.cont.im' V hV] at hq
  obtain ⟨v, hv, rfl⟩ := hq
  rw [mem_preimage, p2 v (subset_closure hv)] at hq'
  exact hE' v ⟨interior_subset hq', subset_closure hv⟩

theorem un_tree (hE : Annul.ExtRiemann) (hC : CaraExt) : ∃ Ψ, Un (tree a p φ) Ψ :=
  by
  refine
    (un_exists_hol hE hC (KahnTree.tree_compact M hJ hAF) (KahnTree.tree_conn M hJ hAF)
          (tree_full M H hJ hAF) ?_ (KahnTree.tree_lc M hJ hAF)).imp
      fun _ h => h.2
  exact ((bdry_inf M H 0).mono (inter_subset_left.trans (DD_sub 0))).nontrivial

variable {Ψ : ℂ → ℂ} (X : Un (tree a p φ) Ψ)
include X

omit [NeZero p] M H hJ hAF in
lemma front_ang {x : ℂ} (hx : x ∈ frontier (tree a p φ)) : ∃ θ, Ψ (pt 0 θ) = x := by
  obtain ⟨θ, h⟩ := X.front x hx; exact ⟨θ, by rw [pt_zero]; exact h⟩

omit hJ hAF in
lemma ang_front {j : ZMod p} {θ : ℝ} (h : θ ∈ ang Ψ (DD a p j)) :
    Ψ (pt 0 θ) ∈ frontier (fill a) :=
  by
  have h1 : Ψ (pt 0 θ) ∈ DD a p j := h
  rw [V_eq M H] at h1
  refine ⟨subset_closure (V_fill M h1), fun h2 => ?_⟩
  have h3 := V_int H M _ ((comp_V M j.val).mem_of_int h1 h2)
  have h4 : interior (𝒟 a p) ⊆ interior (tree a p φ) := interior_mono fun _ h => Or.inl h
  obtain ⟨η, h5, h6⟩ :=
    X.tube isOpen_interior (α := θ) (β := θ) fun θ' h => by
      obtain rfl : θ' = θ := le_antisymm h.2 h.1; exact h4 h3
  exact
    X.out (pt (η / 2) θ) (by rw [pt_re]; exact half_pos h5)
      (interior_subset (h6 _ ⟨(half_pos h5).le, half_lt_self h5⟩ θ ⟨le_rfl, le_rfl⟩))

lemma ang_ne (hp : 2 ≤ p) (j : ZMod p) : ∃ θ, θ ∉ ang Ψ (DD a p j) :=
  by
  obtain ⟨x, h1, h2⟩ := (bdry_inf M H (j + 1)).nonempty
  obtain ⟨θ, h3⟩ := front_ang X (front_T M hJ hAF (DD_sub _ h1) h2)
  refine
    ⟨θ, fun h =>
      Set.disjoint_left.1 (DD_disj H (i := j) (j := j + 1) fun h => ?_) h (h3 ▸ h1)⟩
  have : Fact (1 < p) := ⟨hp⟩
  exact one_ne_zero (left_eq_add.1 h)

/-- no segment of the tree off `D_j` joins two sides of a pair of corners at `D_j` -/
lemma sepT (hJan : Fib.Janiszewski) {j : ZMod p} {θ₀ θ₁ η₁ η₂ : ℝ}
    (h0 : θ₀ ∈ ang Ψ (DD a p j)) (h1 : θ₁ ∈ ang Ψ (DD a p j)) (e1 : θ₀ < η₁) (e2 : η₁ < θ₁)
    (e3 : θ₁ - 2 * Real.pi < η₂) (e4 : η₂ < θ₀) (hη₁ : η₁ ∉ ang Ψ (DD a p j))
    (hη₂ : η₂ ∉ ang Ψ (DD a p j)) (hs : ∀ q ∈ ⟦Ψ (pt 0 η₁), Ψ (pt 0 η₂)⟧, q ∉ DD a p j) :
    False := by
  have t1 : Ψ (pt 0 η₁) ∈ (tree a p φ) := X.bd _ rfl
  have t2 : Ψ (pt 0 η₂) ∈ (tree a p φ) := X.bd _ rfl
  have k1 := KahnTree.tree_sub M hJ hAF t1
  have k2 := KahnTree.tree_sub M hJ hAF t2
  refine
    X.sep hJan (DD_cpt M H j) (DD_conn M H j) (DD_sub j) h0 h1 e1 e2 e3 e4 hη₁ hη₂ ?_
      (S := ⟦Ψ (pt 0 η₁), Ψ (pt 0 η₂)⟧)
      (fun q hq => ⟨KahnTree.tree_seg M hJ hAF t1 t2 hq, hs q hq⟩)
      (M.cont.seg_spec hAF k1 k2).1.isPreconnected (M.left hAF k1 k2) (M.right hAF k1 k2)
  rintro w ⟨hw, hwj⟩
  by_cases hD : w ∈ 𝒟 a p
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hD
    have hkj : k ≠ j := fun h => hwj (h ▸ hk)
    obtain ⟨x, x1, x2⟩ := (bdry_inf M H k).nonempty
    obtain ⟨θ, h3⟩ := front_ang X (front_T M hJ hAF (DD_sub _ x1) x2)
    exact
      ⟨DD a p k, fun v hv => ⟨DD_sub k hv, Set.disjoint_left.1 (DD_disj H hkj) hv⟩,
        DD_conn M H k, hk, θ, h3 ▸ x1⟩
  · obtain ⟨θ, h3⟩ := front_ang X (off_front M H hJ hAF hw hD)
    exact ⟨{ w }, singleton_subset_iff.2 ⟨hw, hwj⟩, isPreconnected_singleton, rfl, θ, h3⟩

omit X in
/-- `D_j` has one branch of the tree at each boundary point -/
def Bra (a : ℂ) (p : ℕ) (φ : Set ℂ → ℂ → ℂ) (j : ZMod p) : Prop :=
  ∀ x ∈ DD a p j ∩ frontier (fill a),
    ∃ η > 0,
      ∀ y ∈ tree a p φ \ DD a p j,
        ∀ y' ∈ tree a p φ \ DD a p j,
          dist y x < η → dist y' x < η → ∀ q ∈ seg (fill a) φ y y', q ∉ DD a p j

omit X in
/-- short arcs to a boundary point -/
lemma small_seg {j : ZMod p} {x : ℂ} (hx : x ∈ DD a p j) {O : Set ℂ} (hO : O ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, y ∈ (tree a p φ) → y ∉ DD a p j → ⟦y, x⟧ ⊆ O :=
  by
  have hQ := KahnTree.finA M hJ hAF 0
  have h1 : ∀ᶠ y in 𝓝 x, y ∈ 𝒟 a p → y ∈ DD a p j :=
    by
    have h2 : IsClosed (⋃ k ∈ {k | k ≠ j}, DD a p k) :=
      (toFinite {k : ZMod p | k ≠ j}).isClosed_biUnion fun k _ => (DD_cpt M H k).isClosed
    have h3 : x ∉ ⋃ k ∈ {k | k ≠ j}, DD a p k := fun h => by
      obtain ⟨k, hk, h4⟩ := mem_iUnion₂.1 h;
      exact Set.disjoint_left.1 (DD_disj H hk) h4 hx
    filter_upwards [h2.isOpen_compl.mem_nhds h3] with y hy hyD
    obtain ⟨k, hk⟩ := mem_iUnion.1 hyD
    by_cases h : k = j
    · exact h ▸ hk
    · exact (hy (mem_iUnion₂.2 ⟨k, h, hk⟩)).elim
  have h2 : ∀ᶠ y in 𝓝 x, y ∈ KahnTree.QQ a φ 0 → ⟦y, x⟧ ⊆ O :=
    by
    by_cases h : x ∈ KahnTree.QQ a φ 0
    · exact eventually_nhdsWithin_iff.1 (hQ.near h hO)
    · filter_upwards [hQ.compact.isClosed.isOpen_compl.mem_nhds h] with y hy hy' using
        (hy hy').elim
  filter_upwards [h1, h2] with y h3 h4 hy hyj
  rw [KahnTree.tree_eq M hJ hAF] at hy
  rcases hy with h | h
  · exact (hyj (h3 h)).elim
  · exact h4 h

variable (hS : Annul.Schoenflies) (hBJ : BasinJordan)
include hS hBJ

omit X in
lemma bra_step {j : ZMod p} (h : Bra a p φ (j + 1)) : Bra a p φ j :=
  by
  have hC := cyc_model H fun i hi => (hBJ a p (NeZero.pos p) H i hi).1
  rintro x ⟨hx, hxJ⟩
  have hfx : f a x ∈ DD a p (j + 1) ∩ frontier (fill a) :=
    ⟨hC.maps hx, subset_closure (fill_iff.2 (KahnTree.tree_sub M hJ hAF (DD_sub j hx))),
      fun h => hxJ.2 (int_iff.1 h)⟩
  obtain ⟨η', h1, h2⟩ := h _ hfx
  have hx0 : x ≠ 0 := fun h => hxJ.2 (h ▸ (z_int M.pos M.per 0 : z a 0 ∈ _))
  have back : ∀ᶠ y in 𝓝 x, f a y ∈ DD a p (j + 1) → y ∈ DD a p j :=
    by
    have key : ∀ y, f a y ∈ DD a p (j + 1) → y ∈ DD a p j ∨ -y ∈ DD a p j := fun y hy =>
      by
      rw [← hC.onto] at hy
      obtain ⟨u, hu, h'⟩ := hy
      rcases f_eq h' with h | h
      · exact Or.inl (h ▸ hu)
      · exact Or.inr (h ▸ hu)
    by_cases hj : j = 0
    · subst hj
      refine Eventually.of_forall fun y hy => (key y hy).elim id fun h => ?_
      have h3 : -(-y) ∈ Height.basin a p 0 :=
        basin_neg M.pos H.per (by simpa [DD, Surf.KK, ZMod.val_zero] using h)
      simpa [DD, Surf.KK, ZMod.val_zero] using h3
    · have h3 := neg_disj hS hBJ H hj hx
      filter_upwards [((DD_cpt M H j).isClosed.isOpen_compl.preimage
              continuous_neg).mem_nhds
          h3] with
        y hy hy'
      exact (key y hy').resolve_right hy
  have hO :
    {y | y ≠ 0 ∧ dist (f a y) (f a x) < η' ∧ (f a y ∈ DD a p (j + 1) → y ∈ DD a p j)} ∈
      𝓝 x :=
    by
    filter_upwards [isOpen_ne.mem_nhds hx0,
      ((f_cont a).tendsto x).eventually (ball_mem_nhds _ h1), back] with y h3 h4 h5 using
      ⟨h3, h4, h5⟩
  obtain ⟨η, h3, h4⟩ := Metric.eventually_nhds_iff.1 ((small_seg M H hJ hAF hx hO).and hO)
  refine ⟨η, h3, fun y hy y' hy' hd hd' q hq hqj => ?_⟩
  have kx := KahnTree.tree_sub M hJ hAF (DD_sub j hx)
  have ky := KahnTree.tree_sub M hJ hAF hy.1
  have ky' := KahnTree.tree_sub M hJ hAF hy'.1
  obtain ⟨a1, -, a2, a3⟩ := h4 hd
  obtain ⟨b1, -, b2, b3⟩ := h4 hd'
  have h0 : (0 : ℂ) ∉ ⟦y, y'⟧ := fun h =>
    by
    rcases tri M hJ hAF ky ky' kx h with h | h
    · exact (a1 hy.1 hy.2 h).1 rfl
    · rw [sym M hJ hAF kx ky'] at h; exact (b1 hy'.1 hy'.2 h).1 rfl
  have h5 := (M.lemma_A_2b hJ hAF ky ky' fun h => (h0 h).elim).2
  exact
    h2 _ ⟨KahnTree.tree_sub_pre M hJ hAF hy.1, fun h => hy.2 (a3 h)⟩ _
      ⟨KahnTree.tree_sub_pre M hJ hAF hy'.1, fun h => hy'.2 (b3 h)⟩ a2 b2 (f a q)
      (h5 ▸ ⟨q, hq, rfl⟩) (hC.maps hqj)

omit X in
lemma bra (hp : 2 ≤ p) (j : ZMod p) : Bra a p φ j :=
  by
  have h1 : Bra a p φ 1 := fun x _ =>
    ⟨1, one_pos, fun y hy y' hy' _ _ q hq =>
      (leaf_tree M H hJ hAF hS hBJ hp y hy.1 y' hy'.1 hy.2 hy'.2 q hq).2⟩
  have h2 : ∀ m : ℕ, ∀ j : ZMod p, j + m = 1 → Bra a p φ j := fun m => by
    induction m with
    | zero => intro j hj; rw [Nat.cast_zero, add_zero] at hj; rwa [hj]
    | succ m ih =>
      intro j hj
      exact
        bra_step M H hJ hAF hS hBJ (ih (j + 1) (by push_cast at hj; linear_combination hj))
  exact h2 (1 - j).val j (by rw [ZMod.natCast_zmod_val]; ring)

/-- **`D_1` has only one corner.** -/
theorem uniq_one (hJan : Fib.Janiszewski) (hp : 2 ≤ p) {θ₀ θ₁ : ℝ}
    (h0 : θ₀ ∈ ang Ψ (DD a p 1)) (h1 : θ₁ ∈ ang Ψ (DD a p 1)) :
    ∃ n : ℤ, uIcc θ₀ (θ₁ + n * (2 * Real.pi)) ⊆ ang Ψ (DD a p 1) :=
  by
  obtain ⟨n, n1, n2⟩ := shift_ex (θ₀ + 2 * Real.pi) θ₁
  by_contra! hcon
  set θ := θ₁ + n * (2 * Real.pi) with hθ
  have h1' : θ ∈ ang Ψ (DD a p 1) := (X.ang_per n).2 h1
  have a1 : θ₀ < θ := by linarith
  have a3 : θ₁ + ((n - 1 : ℤ) : ℝ) * (2 * Real.pi) = θ - 2 * Real.pi := by rw [hθ]; push_cast; ring
  have h2' : θ - 2 * Real.pi ∈ ang Ψ (DD a p 1) := by
    rw [← a3]
    exact (X.ang_per (n - 1)).2 h1
  have c1 := hcon n
  have c2 := hcon (n - 1)
  rw [a3, uIcc_of_ge (by linarith)] at c2
  rw [uIcc_of_le a1.le] at c1
  obtain ⟨η₁, b1, b2⟩ := not_subset.1 c1
  obtain ⟨η₂, b3, b4⟩ := not_subset.1 c2
  exact
    sepT M H hJ hAF X hJan h0 h1' (lt_of_le_of_ne b1.1 fun h => b2 (h ▸ h0))
      (lt_of_le_of_ne b1.2 fun h => b2 (h ▸ h1'))
      (lt_of_le_of_ne b3.1 fun h => b4 (h ▸ h2')) (lt_of_le_of_ne b3.2 fun h => b4 (h ▸ h0))
      b2 b4 fun q hq =>
      (leaf_tree M H hJ hAF hS hBJ hp _ (X.bd _ rfl) _ (X.bd _ rfl) b2 b4 q hq).2

/-- **Corners are not points**: a corner has landing points off a given finite set. -/
theorem corner_big (hJan : Fib.Janiszewski) (hp : 2 ≤ p) {j : ZMod p} {θ₀ : ℝ}
    (h0 : θ₀ ∈ ang Ψ (DD a p j)) {E : Set ℂ} (hE : E.Finite) :
    ∃ θ, uIcc θ₀ θ ⊆ ang Ψ (DD a p j) ∧ Ψ (pt 0 θ) ∉ E :=
  by
  by_contra! hcon
  set x := Ψ (pt 0 θ₀) with hx
  have hconst : ∀ θ, uIcc θ₀ θ ⊆ ang Ψ (DD a p j) → Ψ (pt 0 θ) = x := fun θ hθ =>
    by
    have h1 : (fun θ => Ψ (pt 0 θ)) '' uIcc θ₀ θ ⊆ E :=
      by
      rintro _ ⟨t, ht, rfl⟩
      exact hcon t ((uIcc_subset_uIcc_left ht).trans hθ)
    exact
      (hE.subset h1).countable.isTotallyDisconnected _ Subset.rfl
        (isPreconnected_uIcc.image _ X.bcont.continuousOn) ⟨θ, right_mem_uIcc, rfl⟩
        ⟨θ₀, left_mem_uIcc, rfl⟩
  obtain ⟨x₁, ⟨x1, x2⟩, x3⟩ := ((bdry_inf M H j).sdiff (finite_singleton x)).nonempty
  have x3 : x₁ ≠ x := x3
  obtain ⟨θ', hθ'⟩ := front_ang X (front_T M hJ hAF (DD_sub _ x1) x2)
  obtain ⟨n, n1, n2⟩ := shift_ex (θ₀ + 2 * Real.pi) θ'
  set θ₁ := θ' + n * (2 * Real.pi) with hθ₁
  have e1 : Ψ (pt 0 θ₁) = x₁ := by rw [hθ₁, X.per', hθ']
  have e2 : Ψ (pt 0 (θ₁ - 2 * Real.pi)) = x₁ := by
    rw [← e1, show θ₁ = θ₁ - 2 * Real.pi + ((1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      X.per'];
    congr 2; push_cast; ring
  have m1 : θ₁ ∈ ang Ψ (DD a p j) := show Ψ _ ∈ _ from e1 ▸ x1
  obtain ⟨η, h1, h2⟩ := bra M H hJ hAF hS hBJ hp j x ⟨h0, ang_front M H X h0⟩
  set δ := min η (dist x₁ x)
  have hδ : 0 < δ := lt_min h1 (dist_pos.2 x3)
  let Q : Set ℝ := {θ | dist (Ψ (pt 0 θ)) x < δ}
  have hQ : IsOpen Q := isOpen_lt (X.bcont.dist continuous_const) continuous_const
  have q1 : θ₁ ∉ Q := fun h =>
    by
    have h : dist (Ψ (pt 0 θ₁)) x < δ := h
    rw [e1] at h; exact absurd (min_le_right η (dist x₁ x)) (not_le.2 h)
  have q2 : θ₁ - 2 * Real.pi ∉ Q := fun h =>
    by
    have h : dist (Ψ (pt 0 (θ₁ - 2 * Real.pi))) x < δ := h
    rw [e2] at h; exact absurd (min_le_right η (dist x₁ x)) (not_le.2 h)
  have hcl := X.ang_closed (DD_cpt M H j).isClosed
  obtain ⟨θs, hs⟩ := ang_ne M H hJ hAF X hp j
  obtain ⟨k, k1, k2⟩ := shift_ex θ₀ θs
  have m2 := (X.ang_per (C := DD a p j) k).not.2 hs
  have m3 := (X.ang_per (C := DD a p j) (k + 1)).not.2 hs
  have inQ : ∀ θ, uIcc θ₀ θ ⊆ ang Ψ (DD a p j) → θ ∈ Q := fun θ hθ => by
    change dist (Ψ (pt 0 θ)) x < δ; rw [hconst θ hθ, dist_self]; exact hδ
  obtain ⟨α, a1, a2, a3⟩ :=
    gapL hcl hQ h0 (fun θ hθ h => inQ θ (by rwa [uIcc_of_ge hθ]))
      ⟨_, m2, lt_of_le_of_ne k1 fun h => m2 (h ▸ h0)⟩
  obtain ⟨β, b1, b2, b3⟩ :=
    gapR hcl hQ h0 (fun θ hθ h => inQ θ (by rwa [uIcc_of_le hθ]))
      ⟨_, m3, by push_cast; linarith⟩
  have c1 : β < θ₁ := by by_contra! h; exact q1 (b3 ⟨by linarith, h⟩)
  have c2 : θ₁ - 2 * Real.pi < α := by
    by_contra! h
    have h3 : θ₁ - 2 * Real.pi ≤ θ₀ := by linarith
    exact q2 (a3 ⟨h, h3⟩)
  have d1 : dist (Ψ (pt 0 β)) x < δ := b3 ⟨b2.le, le_rfl⟩
  have d2 : dist (Ψ (pt 0 α)) x < δ := a3 ⟨le_rfl, a2.le⟩
  exact
    sepT M H hJ hAF X hJan h0 m1 b2 c1 c2 a2 b1 a1
      (h2 _ ⟨X.bd _ rfl, b1⟩ _ ⟨X.bd _ rfl, a1⟩ (d1.trans_le (min_le_left _ _))
        (d2.trans_le (min_le_left _ _)))

end Corner
end MLC.KahnTreeB

end Part9

section Part10

open Set Filter Topology Metric
open scoped unitInterval
open MLC.Thurston (z)

namespace MLC.KahnTreeB
open MLC.Prim MLC.AlignM
open MLC.AmpFinal (Proper Hom Dj Trivial Sys)

/-! ## 11. The theorem on vertical arcs -/

lemma iter_trans {p : ℕ} [NeZero p] {M : Sys p} {b c d : C(I, M.S)} (h : M.Iter b c)
    (h' : M.Iter c d) : M.Iter b d := by
  induction h' with
  | base γ h1 => exact .hom _ _ h h1
  | step γ γ' _ h1 h2 ih => exact .step _ _ ih h1 h2
  | hom γ γ' _ h1 ih => exact .hom _ _ ih h1

/-- arcs that agree near the start land in the same corner -/
lemma Lf.germ {T C : Set ℂ} {Ψ : ℂ → ℂ} (X : Un T Ψ) {γ γ' u' : ℝ → ℂ} {θ : ℝ}
    (h : Lf Ψ C γ' u' θ) (hγ : ContinuousOn γ (Ioo 0 1)) (ha : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ T)
    {t₀ : ℝ} (h0 : 0 < t₀) (h1 : t₀ < 1) (he : ∀ t ∈ Ioc 0 t₀, γ t = γ' t) :
    ∃ u, Lf Ψ C γ u θ := by
  obtain ⟨u, u1, u2⟩ := X.lift γ hγ ha
  have hp := Real.two_pi_pos
  have hsub : Ioc 0 t₀ ⊆ Ioo (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans_lt h1⟩
  have hn : ∀ t ∈ Ioc 0 t₀, ∃ n : ℤ, u' t = u t + n * (2 * Real.pi * Complex.I) :=
    fun t ht =>
    X.inj _ _ (h.pos t (hsub ht)) (u2 t (hsub ht)).1
      (by rw [h.eq t (hsub ht), (u2 t (hsub ht)).2, he t ht])
  let k : ℝ → ℝ := fun t => ((u' t).im - (u t).im) / (2 * Real.pi)
  have kc : ContinuousOn k (Ioc 0 t₀) :=
    ((Complex.continuous_im.comp_continuousOn (h.cont.mono hsub)).sub
          (Complex.continuous_im.comp_continuousOn (u1.mono hsub))).div_const
      _
  have kn : ∀ t ∈ Ioc 0 t₀, ∀ n : ℤ, u' t = u t + n * (2 * Real.pi * Complex.I) → k t = n :=
    fun t _ n hn =>
    by
    have h3 : (u' t).im = (u t).im + n * (2 * Real.pi) := by rw [hn]; simp
    simp only [k, h3]; field_simp; ring
  have hs : (k '' Ioc 0 t₀).Subsingleton :=
    by
    have h2 : k '' Ioc 0 t₀ ⊆ range (Int.cast : ℤ → ℝ) := by
      rintro _ ⟨t, ht, rfl⟩; obtain ⟨n, hn⟩ := hn t ht; exact ⟨n, (kn t ht n hn).symm⟩
    exact
      ((countable_range _).mono h2).isTotallyDisconnected _ Subset.rfl
        (isPreconnected_Ioc.image _ kc)
  obtain ⟨n, hn0⟩ := hn t₀ ⟨h0, le_rfl⟩
  have e : ∀ t ∈ Ioc 0 t₀, u' t = u t + n * (2 * Real.pi * Complex.I) := fun t ht =>
    by
    obtain ⟨m, hm⟩ := hn t ht
    have h3 := hs ⟨t, ht, rfl⟩ ⟨t₀, ⟨h0, le_rfl⟩, rfl⟩
    rw [kn t ht m hm, kn t₀ ⟨h0, le_rfl⟩ n hn0] at h3
    have h3 : m = n := by exact_mod_cast h3
    rw [hm, h3]
  have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), u' t = u t + n * (2 * Real.pi * Complex.I) := by
    filter_upwards [Ioc_mem_nhdsGT h0] with t ht using e t ht
  refine
    ⟨fun t => u t + n * (2 * Real.pi * Complex.I), u1.add continuousOn_const, fun t ht => by
      simpa using (u2 t ht).1, fun t ht => by rw [X.per]; exact (u2 t ht).2,
      h.lim.congr' (ev.mono fun t ht => by rw [ht]), h.mem, fun θ' hθ' =>
      ⟨fun h2 => ?_, fun h2 => ?_⟩⟩
  · filter_upwards [ev, (h.side θ' hθ').1 h2] with t h3 h4 using h3 ▸ h4
  · filter_upwards [ev, (h.side θ' hθ').2 h2] with t h3 h4 using h3 ▸ h4

section Vert
variable {a : ℂ} {p : ℕ} [NeZero p] {φ : Set ℂ → ℂ → ℂ} (M : Prim.Model a p φ)
  (H : Height.Model a p) (hJ : JordanFact) (hAF : ArcFact) (hS : Annul.Schoenflies)
  (hBJ : BasinJordan) {Ψ : ℂ → ℂ} (X : Un (tree a p φ) Ψ)

include H hS hBJ in
lemma col :
    ∃ (C : Type) (_ : TopologicalSpace C) (N : Set ℂ) (e : C × ℝ → ℂ) (θ : ℂ → C) (r :
      ℂ → ℝ), Collar (𝒟 a p) N e θ r :=
  by obtain ⟨g, Δ⟩ := exists_disks hS hBJ H; exact Δ.collar

include M hJ hAF in
lemma tree_iter (n : ℕ) {w : ℂ} (h : w ∈ tree a p φ) : (f a)^[n] w ∈ tree a p φ := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact KahnTree.tree_sub_pre M hJ hAF ih

include M H hJ hAF X

/-- arcs off the tree have a corner -/
lemma corner (hp : 2 ≤ p) {γ : ℝ → ℂ} (h : VA (𝒟 a p) γ)
    (ha : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ tree a p φ) {j : ZMod p} (hj : γ 0 ∈ DD a p j) :
    ∃ u θ, Lf Ψ (DD a p j) γ u θ :=
  by
  obtain ⟨u, θ, h1, -⟩ := X.land (DD_sub j) (ang_ne M H hJ hAF X hp j) h hj ha
  exact ⟨u, θ, h1⟩

include hS hBJ

lemma hom_corner (hp : 2 ≤ p) {γ γ' u u' : ℝ → ℂ} {j : ZMod p} {θ : ℝ} (h : VA (𝒟 a p) γ)
    (h' : VA (𝒟 a p) γ') (l : Lf Ψ (DD a p j) γ u θ) (l' : Lf Ψ (DD a p j) γ' u' θ) :
    Hom ((sys hS hBJ a p φ H).Fl 0) (va γ h) (va γ' h') :=
  by
  obtain ⟨C, _, N, e, ϑ, r, K⟩ := col (a := a) (p := p) H hS hBJ
  rw [Fs_eq]
  exact
    Lf.hom X (DD_cpt M H j).isClosed (subset_iUnion _ j) (fun w hw => Or.inl hw)
      (ang_ne M H hJ hAF X hp j) K h h' l l'

/-- arcs off the tree are vertical arcs -/
lemma varc_off (hp : 2 ≤ p) {γ : ℝ → ℂ} (h : VA (𝒟 a p) γ)
    (ha : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ tree a p φ) : (sys hS hBJ a p φ H).VArc 0 (va γ h) :=
  by
  obtain ⟨j, hj⟩ := mem_iUnion.1 h.zero
  obtain ⟨u, θ, l⟩ := corner M H hJ hAF X hp h ha hj
  have hT : 𝒟 a p ⊆ tree a p φ := fun w hw => Or.inl hw
  have hm : Ψ (pt 0 θ) ∈ 𝒟 a p := mem_iUnion.2 ⟨j, l.mem⟩
  have h1 := hom_corner M H hJ hAF hS hBJ X hp h (rad_VA X hT hm) l (rad_Lf l.mem)
  exact
    ⟨h1.left, by rw [Dl_eq, va_zero]; exact ⟨_, h.zero, rfl⟩, by rw [va_one]; rfl, _, h1,
      rad_inj X hT hm⟩

/-- the arcs off the tree at `D_1` are homotopic -/
lemma hom_one (hJan : Fib.Janiszewski) (hp : 2 ≤ p) {γ γ' : ℝ → ℂ} (h : VA (𝒟 a p) γ)
    (h' : VA (𝒟 a p) γ') (ha : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ tree a p φ)
    (ha' : ∀ t ∈ Ioo (0 : ℝ) 1, γ' t ∉ tree a p φ) (h0 : γ 0 ∈ DD a p 1)
    (h0' : γ' 0 ∈ DD a p 1) : Hom ((sys hS hBJ a p φ H).Fl 0) (va γ h) (va γ' h') :=
  by
  obtain ⟨u, θ, l⟩ := corner M H hJ hAF X hp h ha h0
  obtain ⟨u', θ', l'⟩ := corner M H hJ hAF X hp h' ha' h0'
  obtain ⟨n, hn⟩ := uniq_one M H hJ hAF X hS hBJ hJan hp l.mem l'.mem
  exact hom_corner M H hJ hAF hS hBJ X hp h h' (l.move hn) (l'.shift X n)

/-- **Iterated lifts of any vertical arc become disjoint from the tree.** -/
theorem forward {γ : ℝ → ℂ} (h : VA (𝒟 a p) γ) (hv : (sys hS hBJ a p φ H).VArc 0 (va γ h)) :
    ∃ δ : ℝ → ℂ, ∃ hδ : VA (𝒟 a p) δ, (∀ t ∈ Ioo (0 : ℝ) 1, δ t ∉ tree a p φ) ∧ δ 0 ∈ DD a p 1 ∧
        (sys hS hBJ a p φ H).Iter (va γ h) (va δ hδ) := by
  have hC := cyc_model H fun i hi => (hBJ a p (NeZero.pos p) H i hi).1
  have hDT : 𝒟 a p ⊆ tree a p φ := fun w hw => Or.inl hw
  obtain ⟨C, _, N, e, ϑ, r, K⟩ := col (a := a) (p := p) H hS hBJ
  obtain ⟨i, hi⟩ := mem_iUnion.1 h.zero
  -- the last part of the arc is off the tree
  obtain ⟨R, hR⟩ := (KahnTree.tree_compact M hJ hAF).isBounded.exists_norm_le
  obtain ⟨d, d1, d2⟩ := h.top R
  set τ := max (1 - d / 2) (1 / 2) with hτ
  have τ0 : 0 < τ := lt_max_of_lt_right (by norm_num)
  have τ1 : τ < 1 := max_lt (by linarith) (by norm_num)
  have toff : ∀ t ∈ Ico τ 1, γ t ∉ tree a p φ := fun t ht hT => by
    have h1 : 1 - d / 2 ≤ t := (le_max_left _ _).trans ht.1
    exact absurd (hR _ hT) (not_le.2 (d2 t ⟨τ0.trans_le ht.1, ht.2⟩ (by linarith)))
  -- the neighborhoods
  obtain ⟨O, o1, o2, o3⟩ := K.nhd 1 one_pos
  obtain ⟨ε₁, a1, a2⟩ := X.near_path (DD_cpt M H 1).isClosed (DD_sub 1) o1 ((subset_iUnion _
      1).trans o2)
  obtain ⟨ε₂, b1, b2⟩ := (isCompact_iUnion fun i => DD_cpt M H i).exists_thickening_subset_open o1
      o2
  have hsh := shrink M.cont.compact (by exact KahnTree.PO_fin M) (ρ := γ) τ0.le (h.cont.mono fun t
      ht => ⟨ht.1, ht.2.trans_lt τ1⟩) (fun t ht j => h.off H M j ⟨ht.1, ht.2.trans_lt τ1⟩)
      (lt_min a1 b1)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hsh
  set n := (i - 1).val + p * n₀
  have hn : n₀ ≤ n := by have := Nat.le_mul_of_pos_left n₀ M.pos; omega
  have hin : i - (n : ZMod p) = 1 := by simp only [n]; push_cast; rw
      [ZMod.natCast_zmod_val, ZMod.natCast_self]; ring
  obtain ⟨y, hy, hy'⟩ : ∃ y ∈ DD a p (i - n), (f a)^[n] y = γ 0 := by
    have : ∀ n : ℕ, ∀ w ∈ DD a p i, ∃ y ∈ DD a p (i - n), (f a)^[n] y = w := fun n => by
      induction n with
      | zero => exact fun w hw => ⟨w, by simpa using hw, rfl⟩
      | succ n ih =>
        intro w hw
        obtain ⟨y, h1, h2⟩ := ih w hw
        have e : i - (n : ZMod p) = i - ((n + 1 : ℕ) : ZMod p) + 1 := by push_cast; ring
        rw [e, ← hC.onto] at h1
        obtain ⟨x, h3, rfl⟩ := h1
        exact ⟨x, h3, h2⟩
    exact this n _ hi
  obtain ⟨g, hg, g1, g2, g3, g4⟩ := lifts hS hBJ H M h hv (i := i) n y hy hy'
  rw [hin, ← g2] at hy
  have goff : ∀ t ∈ Ico τ 1, g t ∉ tree a p φ := fun t ht hT => toff t ht (by
      rw [← g1 t ⟨τ0.le.trans ht.1, ht.2⟩]; exact tree_iter M hJ hAF n hT)
  have gsm := hn₀ n hn g (hg.cont.mono fun t ht => ⟨ht.1, ht.2.trans_lt τ1⟩) (fun t ht => g1 t
      ⟨ht.1, ht.2.trans_lt τ1⟩) (start_J H M hg)
  obtain ⟨θ, hθ, ζ, z1, z2, z3⟩ := a2 (g τ) (goff τ ⟨le_rfl, τ1⟩) ⟨g 0, hy, (gsm τ ⟨τ0.le,
      le_rfl⟩).trans_le (min_le_left _ _)⟩
  let q : ℝ → ℂ := fun t => Ψ (pt (t / τ * ζ.re) ((1 - t / τ) * θ + t / τ * ζ.im))
  let δ : ℝ → ℂ := fun t => if t ≤ τ then q t else g t
  have qI : ∀ t ∈ Icc 0 τ, t / τ ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨div_nonneg ht.1 τ0.le,
      (div_le_one τ0).2 ht.2⟩
  have qτ : q τ = g τ := by simp only [q]; rw [div_self τ0.ne', one_mul, one_mul, sub_self,
      zero_mul, zero_add, pt_eta, z2]
  have q0 : q 0 ∈ DD a p 1 := by simp only [q]; rw [zero_div, zero_mul, zero_mul,
      add_zero, sub_zero, one_mul]; exact hθ
  have qoff : ∀ t ∈ Ioc 0 τ, q t ∉ tree a p φ := fun t ht => X.out _ (mul_pos (div_pos ht.1 τ0) z1)
  have qc : ContinuousOn q (Icc 0 τ) := X.cont.comp (pt_cont.comp (by fun_prop : Continuous fun t
      : ℝ => (t / τ * ζ.re, (1 - t / τ) * θ + t / τ * ζ.im))).continuousOn
    fun t ht => (mul_nonneg (qI t ht).1 z1.le : 0 ≤ t / τ * ζ.re)
  have δoff : ∀ t ∈ Ioo (0 : ℝ) 1, δ t ∉ tree a p φ := fun t ht => by
    simp only [δ]; split_ifs with h1
    · exact qoff t ⟨ht.1, h1⟩
    · exact goff t ⟨(not_le.1 h1).le, ht.2⟩
  have δ0 : δ 0 ∈ DD a p 1 := by simp only [δ]; rw [ite_eq_left τ0.le]; exact q0
  have hδ : VA (𝒟 a p) δ := by
    refine ⟨glue_on (k := id) continuous_id (qc.mono fun t ht => ⟨ht.1.1, ht.2⟩) (hg.cont.mono
        inter_subset_left) fun t _ ht => ?_, mem_iUnion.2 ⟨1, δ0⟩, fun t ht h1 => δoff t ht (hDT
        h1), fun R => ?_⟩
    · have ht : t = τ := ht
      rw [ht, qτ]
    · obtain ⟨d, h1, h2⟩ := hg.top R
      refine ⟨min d (1 - τ), lt_min h1 (by linarith), fun t ht hd => ?_⟩
      have h3 : ¬ t ≤ τ := by have := hd.trans_le (min_le_right _ _); linarith
      simp only [δ]; rw [ite_eq_right h3]; exact h2 t ht (hd.trans_le (min_le_left _ _))
  refine ⟨δ, hδ, δoff, δ0, .hom _ _ g4 ?_⟩
  rw [Fs_eq]
  refine hom_slide K hδ hg τ0 τ1 (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_
  · have h1 : δ t ∉ 𝒟 a p := hδ.avoid t ⟨ht.1, ht.2.trans_lt τ1⟩
    refine ⟨(o3 _ ⟨?_, h1⟩).1, h1⟩
    simp only [δ]; rw [ite_eq_left ht.2]; exact z3 _ (qI t ⟨ht.1.le, ht.2⟩)
  · have h1 : g t ∉ 𝒟 a p := hg.avoid t ⟨ht.1, ht.2.trans_lt τ1⟩
    exact ⟨(o3 _ ⟨b2 (mem_thickening_iff.2 ⟨g 0, hg.zero, (gsm t ⟨ht.1.le, ht.2⟩).trans_le
        (min_le_right _ _)⟩), h1⟩).1, h1⟩
  · simp only [δ]; split_ifs with h1
    · rw [le_antisymm h1 ht.1, qτ]
    · rfl

end Vert
end MLC.KahnTreeB

end Part10

section Part11

open Set Filter Topology Metric
open scoped unitInterval
open MLC.Thurston (z)

namespace MLC.KahnTreeB
open MLC.Prim MLC.AlignM
open MLC.AmpFinal (Proper Hom Dj Trivial Sys)

section Vert
variable {a : ℂ} {p : ℕ} [NeZero p] {φ : Set ℂ → ℂ → ℂ} (M : Prim.Model a p φ)
  (H : Height.Model a p) (hJ : JordanFact) (hAF : ArcFact) (hS : Annul.Schoenflies)
  (hBJ : BasinJordan) {Ψ : ℂ → ℂ} (X : Un (tree a p φ) Ψ)
include M H hJ hAF hS hBJ X

/-- **Every arc off the tree is an iterated lift of an arc off the tree at `D_1`.** -/
theorem backward (hJan : Fib.Janiszewski) (hp : 2 ≤ p) {γ : ℝ → ℂ} (h : VA (𝒟 a p) γ)
    (ha : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ tree a p φ) :
    ∃ δ : ℝ → ℂ,
      ∃ hδ : VA (𝒟 a p) δ,
        (∀ t ∈ Ioo (0 : ℝ) 1, δ t ∉ tree a p φ) ∧
          δ 0 ∈ DD a p 1 ∧ (sys hS hBJ a p φ H).Iter (va δ hδ) (va γ h) :=
  by
  have hC := cyc_model H fun i hi => (hBJ a p (NeZero.pos p) H i hi).1
  have hDT : 𝒟 a p ⊆ tree a p φ := fun w hw => Or.inl hw
  obtain ⟨j, hj⟩ := mem_iUnion.1 h.zero
  obtain ⟨u, θ₀, l⟩ := corner M H hJ hAF X hp h ha hj
  set m := (1 - j).val with hm
  have hjm : j + (m : ZMod p) = 1 := by rw [hm, ZMod.natCast_zmod_val]; ring
  obtain ⟨θ, t1, t2⟩ :=
    corner_big M H hJ hAF X hS hBJ hJan hp l.mem (KahnTree.touch_fin M H hJ hAF m j)
  have hθ : θ ∈ ang Ψ (DD a p j) := t1 right_mem_uIcc
  set x := Ψ (pt 0 θ) with hx
  have hxj : x ∈ DD a p j := hθ
  have hxc : x ∉ closure ((f a)^[m] ⁻¹' tree a p φ \ DD a p j) := fun h =>
    t2
      ⟨h, hxj⟩
        -- the start of the radial arc
  have hr := rad_VA X hDT (mem_iUnion.2 ⟨j, hθ⟩ : Ψ (pt 0 θ) ∈ 𝒟 a p)
  have r0 : rad Ψ θ 0 = x := by simp [rad, hx]
  obtain ⟨t₀, p0, p1, hoff⟩ :
    ∃ t₀ > 0, t₀ < 1 ∧ ∀ t ∈ Ioc (0 : ℝ) t₀, (f a)^[m] (rad Ψ θ t) ∉ tree a p φ :=
    by
    have h1 : Tendsto (rad Ψ θ) (𝓝[>] 0) (𝓝 x) :=
      by
      rw [← r0]
      exact
        ((hr.cont 0 ⟨le_rfl, one_pos⟩).mono_left
              (nhdsWithin_mono 0 Ioo_subset_Ico_self)).mono_left
          (by rw [nhdsWithin_Ioo_eq_nhdsGT one_pos])
    obtain ⟨d, d1, d2⟩ :=
      mem_nhdsGT_iff_exists_Ioo_subset.1
        (h1.eventually (isClosed_closure.isOpen_compl.mem_nhds hxc))
    have d1 : 0 < d := d1
    refine
      ⟨min (d / 2) (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num),
        fun t ht hT => ?_⟩
    have h2 : t < d := by linarith [ht.2, min_le_left (d / 2) (1 / 2)]
    have h3 : t < 1 := by linarith [ht.2, min_le_right (d / 2) (1 / 2)]
    exact
      d2 ⟨ht.1, h2⟩
        (subset_closure
          ⟨hT, fun h4 => X.out _ (q_pos ⟨ht.1, h3⟩) (hDT (mem_iUnion.2 ⟨j, h4⟩))⟩)
  obtain ⟨ζ, z1, z2⟩ := X.onto _ (hoff t₀ ⟨p0, le_rfl⟩)
  let q : ℝ → ℂ := fun t => Ψ (pt (ζ.re + (t - t₀) / (1 - t)) ζ.im)
  let δ : ℝ → ℂ := fun t => if t ≤ t₀ then (f a)^[m] (rad Ψ θ t) else q t
  have qp : ∀ t ∈ Ico t₀ 1, 0 ≤ (t - t₀) / (1 - t) := fun t ht =>
    div_nonneg (by linarith [ht.1]) (by linarith [ht.2])
  have qc : ContinuousOn q (Ico t₀ 1) :=
    by
    have h1 : ContinuousOn (fun t : ℝ => (t - t₀) / (1 - t)) (Ico t₀ 1) :=
      ContinuousOn.div (continuousOn_id.sub continuousOn_const)
        (continuousOn_const.sub continuousOn_id) fun t ht => (sub_pos.2 ht.2).ne'
    exact
      X.cont.comp
        (pt_cont.comp_continuousOn ((continuousOn_const.add h1).prodMk continuousOn_const))
        fun t ht => (add_nonneg z1.le (qp t ht) : 0 ≤ ζ.re + (t - t₀) / (1 - t))
  have qt : q t₀ = (f a)^[m] (rad Ψ θ t₀) := by simp only [q]; rw [sub_self, zero_div, add_zero,
      pt_eta, z2]
  have δoff : ∀ t ∈ Ioo (0 : ℝ) 1, δ t ∉ tree a p φ := fun t ht =>
    by
    simp only [δ]; split_ifs with h1
    · exact hoff t ⟨ht.1, h1⟩
    · exact X.out _ (add_pos_of_pos_of_nonneg z1 (qp t ⟨(not_le.1 h1).le, ht.2⟩))
  have δe : ∀ t ≤ t₀, δ t = (f a)^[m] (rad Ψ θ t) := fun t ht => ite_eq_left ht
  have δ0 : δ 0 = (f a)^[m] x := by rw [δe 0 p0.le, r0]
  have δ1 : δ 0 ∈ DD a p 1 := by rw [δ0, ← hjm]; exact hC.maps_iter hxj m
  have hδ : VA (𝒟 a p) δ :=
    by
    refine
      ⟨glue_on (k := id) continuous_id
          (((f_cont a).iterate m).comp_continuousOn (hr.cont.mono inter_subset_left))
          (qc.mono fun t ht => ⟨ht.2, ht.1.2⟩) fun t _ ht => ?_,
        mem_iUnion.2 ⟨1, δ1⟩, fun t ht h1 => δoff t ht (hDT h1), fun R => ?_⟩
    · have ht : t = t₀ := ht
      rw [ht, qt]
    · obtain ⟨B, hB⟩ := X.top R
      obtain ⟨d, h1, h2⟩ := q_top ((|B| + 1) / (1 - t₀) + 1)
      have h1t : 0 < 1 - t₀ := by linarith
      refine ⟨min d ((1 - t₀) / 2), lt_min h1 (by linarith), fun t ht hd => ?_⟩
      have h3 : ¬t ≤ t₀ := by have := hd.trans_le (min_le_right _ _); linarith
      simp only [δ]; rw [ite_eq_right h3]
      refine hB _ ?_
      rw [pt_re]
      have h4 := h2 t ht (hd.trans_le (min_le_left _ _))
      have h5 : 0 < 1 - t := by
        linarith [ht.2]
          -- `(t - t₀) / (1 - t) = (1 - t₀) t / (1 - t) - t₀`
      have h6 : (t - t₀) / (1 - t) = (1 - t₀) * (t / (1 - t)) - t₀ := by field_simp; ring
      have h7 : (1 - t₀) * ((|B| + 1) / (1 - t₀) + 1) < (1 - t₀) * (t / (1 - t)) :=
        mul_lt_mul_of_pos_left h4 h1t
      rw [mul_add, mul_div_cancel₀ _ h1t.ne'] at h7
      rw [h6]; linarith [le_abs_self B]
  have hv := varc_off M H hJ hAF hS hBJ X hp hδ δoff
  obtain ⟨g, hg, g1, g2, -, g4⟩ :=
    lifts hS hBJ H M hδ hv (i := 1) m x (by rwa [← hjm, add_sub_cancel_right]) δ0.symm
  have goff : ∀ t ∈ Ioo (0 : ℝ) 1, g t ∉ tree a p φ := fun t ht hT =>
    δoff t ht (by rw [← g1 t (Ioo_subset_Ico_self ht)]; exact tree_iter M hJ hAF m hT)
  have ge : EqOn g (rad Ψ θ) (Icc 0 t₀) :=
    by
    have hs : Icc 0 t₀ ⊆ Ico (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans_lt p1⟩
    refine
      Surf.lift_unique ((double_f a).cov_iter m) isPreconnected_Icc (hg.cont.mono hs)
        (hr.cont.mono hs) (fun t ht => ?_) (fun t ht h' => ?_) ⟨le_rfl, p0.le⟩
        (g2.trans r0.symm)
    · rw [g1 t (hs ht), δe t ht.2]
    · obtain ⟨k, -, hk⟩ := h'
      rw [g1 t (hs ht)] at hk
      exact hδ.off H M (k + 1) (hs ht) hk.symm
  obtain ⟨u', l'⟩ :=
    (rad_Lf hθ).germ X (hg.cont.mono Ioo_subset_Ico_self) goff p0 p1 fun t ht =>
      ge (Ioc_subset_Icc_self ht)
  exact
    ⟨δ, hδ, δoff, δ1, .hom _ _ g4 (hom_corner M H hJ hAF hS hBJ X hp h hg (l.move t1) l')⟩

omit X
variable (hE : Annul.ExtRiemann) (hCar : CaraExt) (hJan : Fib.Janiszewski)
include hE hCar hJan

/-- **[Kah06, Lemma 4.11]**: the field `vert` of `AlignM.KahnTree`. -/
theorem vert (hp : 2 ≤ p) (γ₀ γ : C(I, Sph)) (h₀ : (sys hS hBJ a p φ H).VArc 0 γ₀)
    (h : (sys hS hBJ a p φ H).VArc 0 γ)
    (hT : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ (sys hS hBJ a p φ H).T) :
    (sys hS hBJ a p φ H).Iter γ₀ γ :=
  by
  obtain ⟨Ψ, X⟩ := un_tree M H hJ hAF hE hCar
  obtain ⟨v₀, e₀⟩ := va_dn (Fs_eq hS hBJ H ▸ h₀.1) (Dl_eq hS hBJ H ▸ h₀.2.1) h₀.2.2.1
  obtain ⟨v, e⟩ := va_dn (Fs_eq hS hBJ H ▸ h.1) (Dl_eq hS hBJ H ▸ h.2.1) h.2.2.1
  have ha : ∀ t ∈ Ioo (0 : ℝ) 1, dn (op γ t) ∉ tree a p φ := fun t ht hm =>
    by
    refine
      hT ⟨t, ht.1.le, ht.2.le⟩ (fun h => ht.1.ne' (congrArg Subtype.val h))
        (fun h => ht.2.ne (congrArg Subtype.val h)) ⟨_, hm, ?_⟩
    have h1 := va_of v (t := ⟨t, ht.1.le, ht.2.le⟩) ht.2
    rw [e] at h1; exact h1.symm
  obtain ⟨δ, hδ, d1, d2, d3⟩ := forward M H hJ hAF hS hBJ X v₀ (by rw [e₀]; exact h₀)
  obtain ⟨δ', hδ', d1', d2', d3'⟩ := backward M H hJ hAF hS hBJ X hJan hp v ha
  rw [e₀] at d3
  rw [e] at d3'
  exact
    iter_trans (.hom _ _ d3 (hom_one M H hJ hAF hS hBJ X hJan hp hδ' hδ d1' d1 d2' d2)) d3'

end Vert
end MLC.KahnTreeB

end Part11

section Part12

open Set Filter Topology Metric
open scoped unitInterval
open MLC.Thurston (z)

namespace MLC.KahnTreeB
open MLC.Prim MLC.AlignM
open MLC.AmpFinal (Proper Hom Dj Trivial Sys)

/-! ## 12. The retraction of the plane onto the tree -/

lemma comp_quot {Y Z W : Type*} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z]
    [T2Space Z] [TopologicalSpace W] {K : Set Y} (hK : IsCompact K) {G : Y → Z}
    (hG : Continuous G) {R : Z → W} (h : ContinuousOn (fun y => R (G y)) K) :
    ContinuousOn R (G '' K) :=
  by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine
    ⟨G '' (K ∩ (fun y => R (G y)) ⁻¹' t),
      ((hK.of_isClosed_subset (h.preimage_isClosed_of_isClosed hK.isClosed ht)
              inter_subset_left).image
          hG).isClosed,
      ?_⟩
  ext w; constructor
  · rintro ⟨h1, y, hy, rfl⟩; exact ⟨⟨y, ⟨hy, h1⟩, rfl⟩, y, hy, rfl⟩
  · rintro ⟨⟨y, ⟨hy, h1⟩, rfl⟩, h2⟩; exact ⟨h1, h2⟩

section Push
variable {T D : Set ℂ} {Ψ : ℂ → ℂ} (X : Un T Ψ)
include X

/-- bounded points off `T` in a compact set of coordinates -/
lemma Un.box (B : ℝ) :
    ∃ C : ℝ,
      ∀ w ∉ T,
        ‖w‖ ≤ B → ∃ x θ : ℝ, 0 < x ∧ x ≤ C ∧ θ ∈ Icc 0 (2 * Real.pi) ∧ Ψ (pt x θ) = w :=
  by
  obtain ⟨C, hC⟩ := X.bdd B
  refine ⟨C, fun w hw hB => ?_⟩
  obtain ⟨ζ, h1, h2⟩ := X.onto w hw
  obtain ⟨n, n1, n2⟩ := shift_ex ζ.im 0
  refine
    ⟨ζ.re, ζ.im - n * (2 * Real.pi), h1, hC ζ h1 (h2 ▸ hB), ⟨by linarith, by linarith⟩, ?_⟩
  rw [← X.gshift]; exact h2

/-- **The retraction**: `Ψ(x + iθ) ↦ Ψ((1 - s)x + iθ)` -/
lemma Un.push (B : ℝ) :
    ∃ R : ℝ × ℂ → ℂ,
      ContinuousOn R (Icc 0 1 ×ˢ closedBall 0 B) ∧
        (∀ s, ∀ w ∈ T, R (s, w) = w) ∧
          ∀ s x θ, 0 ≤ x → R (s, Ψ (pt x θ)) = Ψ (pt ((1 - s) * x) θ) :=
  by
  classical
  obtain ⟨C, hC⟩ := X.box B
  let R : ℝ × ℂ → ℂ := fun q =>
    if h : q.2 ∈ T then q.2
    else Ψ (pt ((1 - q.1) * (X.onto q.2 h).choose.re) (X.onto q.2 h).choose.im)
  have r1 : ∀ s, ∀ w ∈ T, R (s, w) = w := fun s w hw => dite_eq_left hw
  have r2 : ∀ s x θ, 0 ≤ x → R (s, Ψ (pt x θ)) = Ψ (pt ((1 - s) * x) θ) := fun s x θ hx =>
    by
    rcases hx.lt_or_eq with h | h
    · have h1 : Ψ (pt x θ) ∉ T := X.out _ h
      have e :
        R (s, Ψ (pt x θ)) =
          Ψ (pt ((1 - s) * (X.onto _ h1).choose.re) (X.onto _ h1).choose.im) :=
        dite_eq_right h1
      obtain ⟨h2, h3⟩ := (X.onto _ h1).choose_spec
      obtain ⟨n, hn⟩ := X.inj _ _ h2 h h3
      rw [← pt_shift] at hn
      rw [e, hn, pt_re, pt_im, X.per']
    · subst h; rw [r1 _ _ (X.bd _ rfl), mul_zero]
  refine ⟨R, ?_, r1, r2⟩
  let K : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 C ×ˢ Icc 0 (2 * Real.pi)
  let G : ℝ × ℝ × ℝ → ℝ × ℂ := fun q => (q.1, Ψ (pt |q.2.1| q.2.2))
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hG : Continuous G := continuous_fst.prodMk (X.gcont.comp continuous_snd)
  have h1 : ContinuousOn R (G '' K) :=
    by
    refine comp_quot hK hG ?_
    have h2 : Continuous fun q : ℝ × ℝ × ℝ => Ψ (pt |(1 - q.1) * q.2.1| q.2.2) :=
      X.gcont.comp
        (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => ((1 - q.1) * q.2.1, q.2.2))
    refine h2.continuousOn.congr fun q hq => ?_
    change R (q.1, Ψ (pt |q.2.1| q.2.2)) = Ψ (pt |(1 - q.1) * q.2.1| q.2.2)
    rw [r2 _ _ _ (abs_nonneg _), abs_of_nonneg hq.2.1.1,
      abs_of_nonneg (mul_nonneg (sub_nonneg.2 hq.1.2) hq.2.1.1)]
  have h3 : ContinuousOn R (Icc 0 1 ×ˢ T) :=
    continuousOn_snd.congr fun q hq => r1 q.1 q.2 hq.2
  refine
    (h3.union_of_isClosed h1 (isClosed_Icc.prod X.cpt.isClosed) (hK.image hG).isClosed).mono
      ?_
  rintro ⟨s, w⟩ ⟨hs, hw⟩
  by_cases h : w ∈ T
  · exact Or.inl ⟨hs, h⟩
  · obtain ⟨x, θ, x0, x1, x2, x3⟩ := hC w h (mem_closedBall_zero_iff.1 hw)
    exact
      Or.inr
        ⟨(s, x, θ), ⟨hs, ⟨x0.le, x1⟩, x2⟩, by simp only [G]; rw [abs_of_nonneg x0.le, x3]⟩

lemma Un.int_per {θ : ℝ} (n : ℤ) :
    θ + n * (2 * Real.pi) ∈ interior (ang Ψ D) ↔ θ ∈ interior (ang Ψ D) :=
  by
  have h := (Homeomorph.addRight ((n : ℝ) * (2 * Real.pi))).preimage_interior (ang Ψ D)
  have h2 : (Homeomorph.addRight ((n : ℝ) * (2 * Real.pi))) ⁻¹' ang Ψ D = ang Ψ D :=
    ext fun θ => X.ang_per n
  rw [h2] at h
  exact Set.ext_iff.1 h θ

/-- **An arc that avoids the rays at the boundary angles is trivial or homotopic into `T`.**
-/
theorem Un.retract (hD : IsClosed D) (hDT : D ⊆ T) {b : C(I, ℂ)} (h0 : b 0 ∈ D)
    (h1 : b 1 ∈ D) (hi : ∀ t, t ≠ 0 → t ≠ 1 → b t ∉ D)
    (hr : ∀ θ ∈ frontier (ang Ψ D), ∀ x > 0, ∀ t, t ≠ 0 → t ≠ 1 → b t ≠ Ψ (pt x θ)) :
    (∃ H : C(I × I, ℂ),
        (∀ t, H (0, t) = b t) ∧ (∀ s, s ≠ 1 → Proper D (H.curry s)) ∧ ∀ t, H (1, t) ∈ D) ∨
      ∃ b', Hom D b b' ∧ ∀ t, b' t ∈ T :=
  by
  obtain ⟨B, hB⟩ := (isCompact_range b.continuous).isBounded.exists_norm_le
  have hB : ∀ t, ‖b t‖ ≤ B := fun t => hB _ ⟨t, rfl⟩
  obtain ⟨R, r0, r1, r2⟩ := X.push B
  obtain ⟨C, hC⟩ := X.box B
  let H : C(I × I, ℂ) :=
    ⟨fun q => R (q.1, b q.2),
      r0.comp_continuous (by fun_prop) fun q => ⟨q.1.property, mem_closedBall_zero_iff.2 (hB _)⟩⟩
  have hH : ∀ s t : I, H (s, t) = R ((s : ℝ), b t) := fun _ _ => rfl
  have e0 : ∀ t, H (0, t) = b t := fun t =>
    by
    rw [hH]
    by_cases h : b t ∈ T
    · exact r1 _ _ h
    · obtain ⟨x, θ, x0, -, -, e⟩ := hC _ h (hB t)
      rw [← e, r2 _ _ _ x0.le, Icc.coe_zero, sub_zero, one_mul]
  have eD : ∀ s t, b t ∈ D → H (s, t) = b t := fun s t h => r1 _ _ (hDT h)
  have hs : ∀ s, s ≠ 1 → Proper D (H.curry s) := fun s hs =>
    by
    refine ⟨?_, ?_, fun t t0 t1 h => ?_⟩
    · change H (s, 0) ∈ D; rw [eD s 0 h0]; exact h0
    · change H (s, 1) ∈ D; rw [eD s 1 h1]; exact h1
    · have h : H (s, t) ∈ D := h
      by_cases h2 : b t ∈ T
      · rw [hH, r1 _ _ h2] at h; exact hi t t0 t1 h
      · obtain ⟨x, θ, x0, -, -, e⟩ := hC _ h2 (hB t)
        rw [hH, ← e, r2 _ _ _ x0.le] at h
        have hs1 : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 fun h => hs (Subtype.ext h)
        exact
          X.out _ (mul_pos (sub_pos.2 hs1) x0 : 0 < (pt ((1 - (s : ℝ)) * x) θ).re) (hDT h)
  have e1 : ∀ t x θ, 0 ≤ x → Ψ (pt x θ) = b t → H (1, t) = Ψ (pt 0 θ) := fun t x θ hx e =>
    by rw [hH, ← e, r2 _ _ _ hx, Icc.coe_one, sub_self, zero_mul]
  by_cases hex : ∃ t, t ≠ 0 ∧ t ≠ 1 ∧ H (1, t) ∈ D
  · left
    refine ⟨H, e0, hs, ?_⟩
    let V : Set I := {t | H (1, t) ∉ D}
    let G : Set I := {t | t ≠ 0 ∧ t ≠ 1 ∧ H (1, t) ∈ D}
    have hV : IsOpen V :=
      hD.isOpen_compl.preimage
        (H.continuous.comp (by fun_prop : Continuous fun t : I => ((1 : I), t)))
    let K : Set (ℝ × ℝ) :=
      (Icc 0 C ×ˢ Icc 0 (2 * Real.pi)) ∩ Prod.snd ⁻¹' (interior (ang Ψ D))ᶜ
    have hK : IsCompact K :=
      (isCompact_Icc.prod isCompact_Icc).inter_right
        (isOpen_interior.isClosed_compl.preimage continuous_snd)
    let P : Set ℂ := T ∪ (fun q : ℝ × ℝ => Ψ (pt |q.1| q.2)) '' K
    have hP : IsClosed P := X.cpt.isClosed.union (hK.image X.gcont).isClosed
    have hG : IsOpen G :=
      by
      have : G = ({0}ᶜ ∩ { 1 }ᶜ) ∩ b ⁻¹' Pᶜ :=
        by
        ext t; constructor
        · rintro ⟨t0, t1, h⟩
          have h2 : b t ∉ T := fun h2 => hi t t0 t1 (by rwa [hH, r1 _ _ h2] at h)
          refine ⟨⟨t0, t1⟩, ?_⟩
          rintro (h3 | ⟨⟨x, θ⟩, ⟨⟨k1, -⟩, k3⟩, k4⟩)
          · exact h2 h3
          · have k4 : Ψ (pt |x| θ) = b t := k4
            have k5 : θ ∈ ang Ψ D := by rw [e1 t _ _ (abs_nonneg x) k4] at h; exact h
            have k6 : 0 < |x| :=
              by
              rcases (abs_nonneg x).lt_or_eq with h4 | h4
              · exact h4
              · exact (h2 (by rw [← k4, ← h4]; exact X.bd _ rfl)).elim
            exact hr θ ⟨subset_closure k5, k3⟩ _ k6 t t0 t1 k4.symm
        · rintro ⟨⟨t0, t1⟩, h⟩
          refine ⟨t0, t1, ?_⟩
          have h2 : b t ∉ T := fun h2 => h (Or.inl h2)
          obtain ⟨x, θ, x0, x1, x2, e⟩ := hC _ h2 (hB t)
          rw [e1 t x θ x0.le e]
          by_contra h3
          exact
            h
              (Or.inr
                ⟨(x, θ),
                  ⟨⟨⟨x0.le, x1⟩, x2⟩, fun h4 =>
                    h3 (show θ ∈ ang Ψ D from interior_subset h4)⟩,
                  by simp only [abs_of_nonneg x0.le]; exact e⟩)
      rw [this];
      exact
        (isOpen_compl_singleton.inter isOpen_compl_singleton).inter
          (hP.isOpen_compl.preimage b.continuous)
    have hU : (Ioo 0 1 : Set I) ⊆ G :=
      by
      obtain ⟨t, t0, t1, ht⟩ := hex
      refine
        isPreconnected_Ioo.subset_right_of_subset_union hV hG
          (Set.disjoint_left.2 fun t h h' => h h'.2.2) (fun t ht => ?_)
          ⟨t, ⟨bot_lt_iff_ne_bot.2 t0, lt_top_iff_ne_top.2 t1⟩, t0, t1, ht⟩
      by_cases h : H (1, t) ∈ D
      · exact Or.inr ⟨ht.1.ne', ht.2.ne, h⟩
      · exact Or.inl h
    intro t
    by_cases t0 : t = 0
    · rw [t0, eD _ _ h0]; exact h0
    by_cases t1 : t = 1
    · rw [t1, eD _ _ h1]; exact h1
    exact (hU ⟨bot_lt_iff_ne_bot.2 t0, lt_top_iff_ne_top.2 t1⟩).2.2
  · right
    push Not at hex
    refine ⟨H.curry 1, AmpFinal.hom_iff.2 ⟨H, e0, fun _ => rfl, fun s => ?_⟩, fun t => ?_⟩
    · by_cases h : s = 1
      · subst h
        refine ⟨?_, ?_, fun t t0 t1 => hex t t0 t1⟩
        · change H (1, 0) ∈ D; rw [eD _ 0 h0]; exact h0
        · change H (1, 1) ∈ D; rw [eD _ 1 h1]; exact h1
      · exact hs s h
    · change H (1, t) ∈ T
      by_cases h : b t ∈ T
      · rw [hH, r1 _ _ h]; exact h
      · obtain ⟨x, θ, x0, -, -, e⟩ := hC _ h (hB t)
        rw [e1 t x θ x0.le e]; exact X.bd _ rfl

end Push

/-! ## 13. The boundary angles of the disks -/

section Gaps
variable {a : ℂ} {p : ℕ} [NeZero p] {φ : Set ℂ → ℂ → ℂ} (M : Prim.Model a p φ)
  (H : Height.Model a p) (hJ : JordanFact) (hAF : ArcFact) {Ψ : ℂ → ℂ}
  (X : Un (tree a p φ) Ψ)
include M H hJ hAF X

/-- the two ends of a gap are on different disks -/
lemma no_gap (hJan : Fib.Janiszewski) {j : ZMod p} {θ₀ θ₁ : ℝ} (h0 : θ₀ ∈ ang Ψ (DD a p j))
    (h1 : θ₁ ∈ ang Ψ (DD a p j)) (h : θ₀ < θ₁) (hg : ∀ θ ∈ Ioo θ₀ θ₁, θ ∉ ang Ψ (𝒟 a p)) :
    False := by
  set η := (θ₀ + θ₁) / 2
  have hη : η ∈ Ioo θ₀ θ₁ := ⟨by simp only [η]; linarith, by simp only [η]; linarith⟩
  set q := Ψ (pt 0 η) with hq
  have qD : ∀ i, q ∉ DD a p i := fun i hi => hg η hη (mem_iUnion.2 ⟨i, hi⟩)
  have qT : q ∈ tree a p φ := X.bd _ rfl
  have hK := KahnTree.tree_sub M hJ hAF
  have kD : ∀ {i y}, y ∈ DD a p i → y ∈ fill a := fun h => hK (DD_sub _ h)
  have cv :
    ∀ {i x y w}, x ∈ DD a p i → y ∈ DD a p i → w ∈ seg (fill a) φ x y → w ∈ DD a p i :=
    fun {i x y w} hx hy hw => by
      rw [V_eq M H] at hx hy ⊢
      exact KahnTree.seg_cl M hAF (comp_V M _) hx hy hw
  have hz : ∀ i : ℕ, z a i ∈ DD a p (i : ZMod p) := fun i => by
    rw [← V_eq' M H]
    exact z_V M i
  have A : ∀ i : ℕ, ∃ y ∈ DD a p (i : ZMod p), ∃ x ∈ DD a p j, x ∈ seg (fill a) φ q y :=
    fun i => by
    by_cases hij : (i : ZMod p) = j
    · exact ⟨z a i, hz i, z a i, hij ▸ hz i, M.right hAF (hK qT) (M.z_fill i)⟩
    · obtain ⟨y, y1, y2⟩ := (bdry_inf M H (i : ZMod p)).nonempty
      refine ⟨y, y1, ?_⟩
      by_contra! hcon
      obtain ⟨θ, hθ⟩ := front_ang X (front_T M hJ hAF (DD_sub _ y1) y2)
      obtain ⟨n, n1, n2⟩ := shift_ex θ₁ θ
      set η₂ := θ + n * (2 * Real.pi)
      have e : Ψ (pt 0 η₂) = y := by rw [← hθ]; exact X.per' 0 θ n
      have m2 : η₂ ∈ ang Ψ (DD a p (i : ZMod p)) := by
        change Ψ (pt 0 η₂) ∈ DD a p (i : ZMod p); rw [e]; exact y1
      have nj : ∀ {θ}, θ ∈ ang Ψ (DD a p (i : ZMod p)) → θ ∉ ang Ψ (DD a p j) := fun h h' =>
        Set.disjoint_left.1 (DD_disj H hij) h h'
      have k1 : η₂ < θ₀ := by
        by_contra! h3
        have h4 : η₂ ≠ θ₀ := fun h => nj m2 (h ▸ h0)
        have h5 : η₂ ≠ θ₁ := fun h => nj m2 (h ▸ h1)
        exact hg η₂ ⟨lt_of_le_of_ne h3 h4.symm, lt_of_le_of_ne n1 h5⟩ (mem_iUnion.2 ⟨_, m2⟩)
      exact
        sepT M H hJ hAF X hJan h0 h1 hη.1 hη.2 (by linarith) k1 (qD j) (nj m2)
          fun w hw hwj => hcon w hwj (by rwa [e] at hw)
  have ht := qT
  rcases ht with ht | ht
  · obtain ⟨i, hi⟩ := mem_iUnion.1 ht; exact qD i hi
  obtain ⟨i, -, ht⟩ := mem_iUnion₂.1 ht
  obtain ⟨k, -, ht⟩ := mem_iUnion₂.1 ht
  obtain ⟨y, hy, x, hx, hxy⟩ := A i
  obtain ⟨y', hy', x', hx', hxy'⟩ := A k
  have kq := hK qT
  have an :
    ∀ {x y}, x ∈ DD a p j → y ∈ fill a → x ∈ seg (fill a) φ q y → q ∉ seg (fill a) φ x y :=
    fun {x y} hx hy h h' => qD j (M.cont.seg_antisymm hJ hAF (kD hx) hy h' h ▸ hx)
  have s1 :=
    (tri M hJ hAF (M.z_fill i) (M.z_fill k) (kD hy) ht).resolve_left fun h =>
      qD _ (cv (hz i) hy h)
  have s2 :=
    (tri M hJ hAF (kD hy) (M.z_fill k) (kD hy') s1).resolve_right fun h =>
      qD _ (cv hy' (hz k) h)
  have s3 :=
    (tri M hJ hAF (kD hy) (kD hy') (kD hx) s2).resolve_left fun h =>
      an hx (kD hy) hxy (by rwa [sym M hJ hAF (kD hx) (kD hy)])
  exact
    (tri M hJ hAF (kD hx) (kD hy') (kD hx') s3).elim (fun h => qD _ (cv hx hx' h)) fun h =>
      an hx' (kD hy') hxy' h

/-- **Finitely many boundary angles.** -/
theorem bd_fin (hJan : Fib.Janiszewski) :
    (frontier (ang Ψ (𝒟 a p)) ∩ Icc 0 (2 * Real.pi)).Finite :=
  by
  have hDc : IsClosed (𝒟 a p) := (isCompact_iUnion fun i => DD_cpt M H i).isClosed
  set A := ang Ψ (𝒟 a p) with hA
  have hAc : IsClosed A := X.ang_closed hDc
  set E : Set ℂ := ⋃ j : ZMod p, closure ((f a)^[0] ⁻¹' tree a p φ \ DD a p j) ∩ DD a p j
  have hE : E.Finite := finite_iUnion fun j => KahnTree.touch_fin M H hJ hAF 0 j
  have bdE : ∀ θ ∈ A, θ ∈ closure Aᶜ → Ψ (pt 0 θ) ∈ E := fun θ h h' =>
    by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (show Ψ (pt 0 θ) ∈ 𝒟 a p from h)
    refine mem_iUnion.2 ⟨j, ?_, hj⟩
    exact
      map_mem_closure (f := fun θ => Ψ (pt 0 θ)) X.bcont h' fun θ' h2 =>
        ⟨X.bd _ rfl, fun h3 => h2 (show Ψ (pt 0 θ') ∈ 𝒟 a p from mem_iUnion.2 ⟨j, h3⟩)⟩
  obtain ⟨ε, ε0, hε⟩ : ∃ ε > 0, ∀ x ∈ E, ∀ y ∈ E, dist x y < ε → x = y :=
    by
    by_cases h : E.Nontrivial
    · exact
        ⟨_, hE.infsep_pos_iff_nontrivial.2 h, fun x hx y hy hd => by
          by_contra hne
          exact absurd (Set.infsep_le_dist_of_mem hx hy hne) (not_le.2 hd)⟩
    · exact ⟨1, one_pos, fun x hx y hy _ => not_nontrivial_iff.1 h hx hy⟩
  obtain ⟨δ, δ0, hδ⟩ :=
    Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).uniformContinuousOn_of_continuous
        X.bcont.continuousOn)
      ε ε0
  have key :
    ∀ α₁ ∈ A ∩ Icc 0 (2 * Real.pi),
      ∀ α₂ ∈ frontier A,
        ∀ α₃ ∈ A ∩ Icc 0 (2 * Real.pi), α₁ < α₂ → α₂ < α₃ → α₃ - α₁ < δ → False :=
    by
    rintro α₁ ⟨a1, a2⟩ α₂ hα α₃ ⟨a3, a4⟩ h1 h2 h3
    rw [frontier_eq_closure_inter_closure] at hα
    obtain ⟨θ, ⟨t1, t2⟩, t3⟩ := mem_closure_iff.1 hα.2 _ isOpen_Ioo ⟨h1, h2⟩
    obtain ⟨β, ⟨b1, b2⟩, b3⟩ :=
      (isCompact_Icc.inter_left hAc : IsCompact (A ∩ Icc α₁ θ)).exists_isGreatest
        ⟨α₁, a1, le_rfl, t1.le⟩
    obtain ⟨β', ⟨c1, c2⟩, c3⟩ :=
      (isCompact_Icc.inter_left hAc : IsCompact (A ∩ Icc θ α₃)).exists_isLeast
        ⟨α₃, a3, t2.le, le_rfl⟩
    have b4 : β < θ := lt_of_le_of_ne b2.2 fun h => t3 (h ▸ b1)
    have c4 : θ < β' := lt_of_le_of_ne c2.1 fun h => t3 (h ▸ c1)
    have b5 : Ioo β θ ⊆ Aᶜ := fun x hx h =>
      absurd (b3 ⟨h, b2.1.trans hx.1.le, hx.2.le⟩) (not_le.2 hx.1)
    have c5 : Ioo θ β' ⊆ Aᶜ := fun x hx h =>
      absurd (c3 ⟨h, hx.1.le, hx.2.le.trans c2.2⟩) (not_le.2 hx.2)
    have b6 := bdE β b1 (closure_mono b5 (by rw [closure_Ioo b4.ne]; exact ⟨le_rfl, b4.le⟩))
    have c6 :=
      bdE β' c1 (closure_mono c5 (by rw [closure_Ioo c4.ne]; exact ⟨c4.le, le_rfl⟩))
    have e :=
      hε _ b6 _ c6
        (hδ β ⟨a2.1.trans b2.1, by linarith [a4.2, c2.2]⟩ β'
          ⟨by linarith [a2.1, b2.1], c2.2.trans a4.2⟩
          (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [b2.1, c2.2]))
    obtain ⟨j, hj⟩ := mem_iUnion.1 (show Ψ (pt 0 β) ∈ 𝒟 a p from b1)
    refine
      no_gap M H hJ hAF X hJan (j := j) hj (show Ψ (pt 0 β') ∈ DD a p j from e ▸ hj)
        (b4.trans c4) fun x hx h => ?_
    rcases lt_trichotomy x θ with h4 | h4 | h4
    · exact b5 ⟨hx.1, h4⟩ h
    · exact t3 (h4 ▸ h)
    · exact c5 ⟨h4, hx.2⟩ h
  obtain ⟨t, -, t2, t3⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).finite_cover_balls (half_pos δ0)
  refine
    (t2.biUnion (t := fun x => (frontier A ∩ Icc 0 (2 * Real.pi)) ∩ ball x (δ / 2))
          fun x _ => ?_).subset
      fun θ hθ => ?_
  · by_contra hinf
    obtain ⟨s, s1, s2⟩ := Set.Infinite.exists_subset_card_eq hinf 3
    let e := s.orderEmbOfFin s2
    have he : ∀ i, e i ∈ (frontier A ∩ Icc 0 (2 * Real.pi)) ∩ ball x (δ / 2) := fun i =>
      s1 (s.orderEmbOfFin_mem s2 i)
    have hc : ∀ i, e i ∈ A ∩ Icc 0 (2 * Real.pi) := fun i =>
      ⟨hAc.frontier_subset (he i).1.1, (he i).1.2⟩
    refine
      key (e 0) (hc 0) (e 1) (he 1).1.1 (e 2) (hc 2) (e.lt_iff_lt.2 (by decide))
        (e.lt_iff_lt.2 (by decide)) ?_
    have k0 := (he 0).2; have k2 := (he 2).2
    rw [mem_ball, Real.dist_eq, abs_lt] at k0 k2
    linarith [k0.1, k2.2]
  · obtain ⟨x, hx, hx'⟩ := mem_iUnion₂.1 (t3 hθ.2)
    exact mem_iUnion₂.2 ⟨x, hx, hθ, hx'⟩

end Gaps
end MLC.KahnTreeB

end Part12

section Part13

open Set Filter Topology Metric
open scoped unitInterval
open MLC.Thurston (z)

namespace MLC.KahnTreeB
open MLC.Prim MLC.AlignM
open MLC.AmpFinal (Proper Hom Dj Trivial Sys)

/-! ## 14. The theorem on horizontal arcs -/

/--
**ACCEPTED** (textbook: [FM12, Primer on mapping class groups, 1.2.7, Proposition 1.3, Corollary
1.9 for arcs, and Section 1.2.4], with the disks collapsed to marked points; used in [Kah06, Lemma
5.4]).
Simultaneous minimal position with respect to a fixed system of arcs: `C` is a finite set of
embedded arcs from the disks to `∞` whose interiors are pairwise disjoint (ends may be common, as
in the
arc systems of the Primer). If a simple non-trivial arc `b` between disks can be made disjoint
from each of them separately, it has a representative whose interior is disjoint from all of them.
Proof in the literature: an isotopy takes the arcs of `C` to their geodesic representatives or
parallel copies of them; the geodesic representative of `b` is disjoint from these.
-/
def ArcSystem : Prop :=
  ∀ F,
    Holes F →
      ∀ b : C(I, Sph),
        (Proper F b ∧
            b 0 ≠ OnePoint.infty ∧
              b 1 ≠ OnePoint.infty ∧
                ¬Trivial F b ∧ ∃ b', Hom F b b' ∧ Function.Injective b') →
          ∀ C : Set C(I, Sph),
            C.Finite →
              (∀ c ∈ C,
                  Proper F c ∧
                    c 0 ≠ OnePoint.infty ∧ c 1 = OnePoint.infty ∧ Function.Injective c) →
                (∀ c ∈ C,
                    ∀ c' ∈ C,
                      c ≠ c' → ∀ s t : I, s ≠ 0 → s ≠ 1 → t ≠ 0 → t ≠ 1 → c s ≠ c' t) →
                  (∀ c ∈ C, Dj F b c) →
                    ∃ b', Hom F b b' ∧ ∀ c ∈ C, ∀ t : I, t ≠ 0 → t ≠ 1 → b' t ∉ range c

section Last
variable {a : ℂ} {p : ℕ} [NeZero p] {φ : Set ℂ → ℂ → ℂ} (M : Prim.Model a p φ)
  (H : Height.Model a p) (hJ : JordanFact) (hAF : ArcFact) (hS : Annul.Schoenflies)
  (hBJ : BasinJordan) (hE : Annul.ExtRiemann) (hCar : CaraExt) (hJan : Fib.Janiszewski)
  (hAS : ArcSystem)
include M H hJ hAF hS hBJ hE hCar hJan hAS

/-- **[Kah06, Lemma 5.4, last step]**: the field `last` of `AlignM.KahnTree`. -/
theorem last (hp : 2 ≤ p) (b : C(I, Sph)) (hb : (sys hS hBJ a p φ H).HArc 0 b)
    (hd :
      ∀ γ,
        (sys hS hBJ a p φ H).VArc 0 γ →
          (∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ (sys hS hBJ a p φ H).T) →
            Dj ((sys hS hBJ a p φ H).Fl 0) b γ) :
    (sys hS hBJ a p φ H).Aligned 0 b :=
  by
  obtain ⟨Ψ, X⟩ := un_tree M H hJ hAF hE hCar
  have hDT : 𝒟 a p ⊆ tree a p φ := fun w hw => Or.inl hw
  have hDc : IsClosed (𝒟 a p) := (isCompact_iUnion fun i => DD_cpt M H i).isClosed
  have hF := Fs_eq (φ := φ) hS hBJ H
  have hDl := Dl_eq (φ := φ) hS hBJ H
  have hm : ∀ θ : ↥(frontier (ang Ψ (𝒟 a p)) ∩ Icc 0 (2 * Real.pi)), Ψ (pt 0 θ) ∈ 𝒟 a p :=
    fun θ => (X.ang_closed hDc).frontier_subset θ.property.1
  let c : ↥(frontier (ang Ψ (𝒟 a p)) ∩ Icc 0 (2 * Real.pi)) → C(I, Sph) := fun θ =>
    va (rad Ψ θ) (rad_VA X hDT (hm θ))
  have hfin := bd_fin M H hJ hAF X hJan
  have : Finite ↥(frontier (ang Ψ (𝒟 a p)) ∩ Icc 0 (2 * Real.pi)) := hfin
  have cv : ∀ θ (t : I), t ≠ 1 → c θ t = ((rad Ψ θ t : ℂ) : Sph) := fun θ t h =>
    va_of _ (lt_of_le_of_ne t.property.2 fun h' => h (Subtype.ext h'))
  have It : ∀ t : I, t ≠ 0 → t ≠ 1 → (t : ℝ) ∈ Ioo (0 : ℝ) 1 := fun t h0 h1 =>
    ⟨lt_of_le_of_ne t.property.1 fun h => h0 (Subtype.ext h.symm),
      lt_of_le_of_ne t.property.2 fun h => h1 (Subtype.ext h)⟩
  have ni : ∀ {x : Sph}, x ∈ (sys hS hBJ a p φ H).Dl 0 → x ≠ OnePoint.infty := fun h h' =>
    by rw [hDl] at h; obtain ⟨w, -, rfl⟩ := h; exact OnePoint.coe_ne_infty w h'
  obtain ⟨b', b1, b2⟩ :=
    hAS _ (holes0 hS hBJ H φ hp) b ⟨hb.1, ni hb.2.1, ni hb.2.2.1, hb.2.2.2⟩ (range c)
      (finite_range c)
      (by
        rintro _ ⟨θ, rfl⟩
        exact
          ⟨hF ▸ va_proper _, by rw [cv θ 0 zero_ne_one]; exact OnePoint.coe_ne_infty _,
            va_one _, rad_inj X hDT (hm θ)⟩)
      (by
        rintro _ ⟨θ, rfl⟩ _ ⟨θ', rfl⟩ hne s t s0 s1 t0 t1 h
        rw [cv θ s s1, cv θ' t t1] at h
        have h := OnePoint.coe_injective h
        have k1 := θ.property.2;
        have k2 :=
          θ'.property.2
            -- different angles give disjoint rays, and the angles `0`, `2π` give the same ray
        obtain ⟨n, hn⟩ := X.inj _ _ (q_pos (It s s0 s1)) (q_pos (It t t0 t1)) h
        rw [← pt_shift] at hn
        have h4 : (θ : ℝ) = θ' + n * (2 * Real.pi) := congrArg Complex.im hn
        refine hne (va_congr _ _ fun u _ => ?_)
        simp only [rad]; rw [h4, X.per'])
      (by
        rintro _ ⟨θ, rfl⟩
        have h1 : ∀ t ∈ Ioo (0 : ℝ) 1, rad Ψ θ t ∉ tree a p φ := fun t ht =>
          X.out _ (q_pos ht)
        refine hd _ (varc_off M H hJ hAF hS hBJ X hp _ h1) fun t t0 t1 => ?_
        rw [cv θ t t1]
        rintro ⟨w, hw, hw'⟩
        exact h1 t (It t t0 t1) (OnePoint.coe_injective hw' ▸ hw))
        -- the representative is an arc of the plane
  have hpr : Proper _ b' := b1.right
  have e0 : b' 0 ∈ (sys hS hBJ a p φ H).Dl 0 ∧ b' 1 ∈ (sys hS hBJ a p φ H).Dl 0 :=
    by
    have h1 := b1.symm.stay (sys hS hBJ a p φ H).D0_closed OnePoint.isClosed_infty ?_
    · exact
        ⟨hpr.1.resolve_right fun h => ni hb.2.1 (h1.1 h),
          hpr.2.1.resolve_right fun h => ni hb.2.2.1 (h1.2.1 h)⟩
    · rw [Set.disjoint_singleton_right]; exact fun h => ni h rfl
  have hni : ∀ t, b' t ≠ OnePoint.infty := fun t =>
    by
    by_cases t0 : t = 0
    · rw [t0]; exact ni e0.1
    by_cases t1 : t = 1
    · rw [t1]; exact ni e0.2
    exact fun h => hpr.2.2 t t0 t1 (h ▸ infty_Fl hS hBJ a p φ H 0)
  let β : C(I, ℂ) := ⟨fun t => dn (b' t), dn_cont.comp_continuous b'.continuous hni⟩
  have hβ : ∀ t, ((β t : ℂ) : Sph) = b' t := fun t => coe_dn (hni t)
  have hβ' : inc.comp β = b' := ContinuousMap.ext hβ
  have hpre : inc ⁻¹' (sys hS hBJ a p φ H).Fl 0 = 𝒟 a p := by rw [hF]; ext w; exact coe_Fs
  have hDm : ∀ t, b' t ∈ (sys hS hBJ a p φ H).Dl 0 → β t ∈ 𝒟 a p := fun t h => by
    rw [← hβ, hDl] at h; obtain ⟨w, hw, h⟩ := h; exact OnePoint.coe_injective h ▸ hw
  rcases
    X.retract hDc hDT (b := β) (hDm 0 e0.1) (hDm 1 e0.2)
      (fun t t0 t1 h => hpr.2.2 t t0 t1 (by rw [hF, ← hβ]; exact coe_Fs.2 h))
      (fun θ hθ x hx t t0 t1 h =>
        by
        obtain ⟨n, n1, n2⟩ := shift_ex θ 0
        have h5 : θ - n * (2 * Real.pi) ∈ frontier (ang Ψ (𝒟 a p)) :=
          by
          have h1 := X.ang_closed (C := 𝒟 a p) hDc
          rw [h1.frontier_eq] at hθ ⊢
          have e : θ - n * (2 * Real.pi) + n * (2 * Real.pi) = θ := sub_add_cancel _ _
          exact ⟨(X.ang_per n).1 (e.symm ▸ hθ.1), fun h => hθ.2 (e ▸ (X.int_per n).2 h)⟩
        let θ' : ↥(frontier (ang Ψ (𝒟 a p)) ∩ Icc 0 (2 * Real.pi)) :=
          ⟨_, h5, by linarith, by linarith⟩
        have hx1 : 0 < 1 + x := by linarith
        let s : I :=
          ⟨x / (1 + x), div_nonneg hx.le hx1.le, (div_le_one hx1).2 (by linarith)⟩
        have s1 : s ≠ 1 := fun h =>
          by
          have h : x / (1 + x) = 1 := congrArg Subtype.val h
          rw [div_eq_one_iff_eq hx1.ne'] at h; linarith
        refine b2 (c θ') ⟨θ', rfl⟩ t t0 t1 ⟨s, ?_⟩
        rw [cv θ' s s1, ← hβ, h]
        have h6 : (s : ℝ) / (1 - s) = x := by
          change x / (1 + x) / (1 - x / (1 + x)) = x
          field_simp
          ring
        have h7 := X.per' x (θ - n * (2 * Real.pi)) n
        rw [sub_add_cancel] at h7
        simp only [rad]; rw [h6, h7]) with
    ⟨K, k0, k1, k2⟩ | ⟨a', a1, a2⟩
  · refine
      (hb.2.2.2.1
          (AmpFinal.triv_congr b1
            ⟨inc.comp K, fun t => ?_, fun s hs => ?_, fun t => ?_⟩)).elim
    · rw [ContinuousMap.comp_apply, k0]; exact hβ t
    · have h := k1 s hs; rw [← hpre] at h; exact h
    · have h := k2 t; rw [← hpre] at h; exact h
  · refine ⟨inc.comp a', b1.trans ?_, fun t _ _ => ⟨_, a2 t, rfl⟩⟩
    rw [← hpre] at a1
    have := AmpFinal.Hom.map inc a1
    rwa [hβ'] at this

end Last
end MLC.KahnTreeB

end Part13
