/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.CapReg

/-! # The new complex is a complex

The second part of Lemma 10.1: `S₀` satisfies the conditions of Definition 2.1,
in the form in which `Reg.Piece` states them.

**The boundary curves of `S₀`.** They are given by numbers of the vertices. All curves of `S` with
a vertex in
`X`, except the curve of `p`, get the number of the curve of `x'`; all other numbers are kept. So
a curve that
lies in `X` disappears, and the common number belongs to the curve that contains the wall `o` of
`E`, the
curve `B'` of the paper.

**Their turning.** By `Side.on_line`, no other vertex of `X` lies on the curve of `p`. So this
curve keeps its
turning, and so do the curves without vertices in `X` (`CapOf.exc_other`). The turning of `B'`
then follows
from the sum over all curves. The paper compares `B'` with the outer curve of `X` instead, in
equation (10.2). -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

variable {D V : Type} [DecidableEq D] {r : Rule V} {S T : Reg D V} {d x y o z a b : D} {k : ℕ}
  {X : Finset D} {κ : Gate D} {c₁ c₂ v : V} {α β γ : ℝ} {ln : V → ℕ} {i₀ : ℕ}

omit [DecidableEq D] in
theorem Twin.conn {P Q : Reg D V} (H : Twin P Q) (hc : P.Conn) : Q.Conn := by
  classical
  refine ⟨by rw [H.A]; exact hc.1, fun B hB hne => ?_⟩
  rw [H.A]
  have hs : B ⊆ P.A := by rw [← H.A]; exact hB.1.1
  refine hc.2 B ⟨⟨hs, fun z hz => ?_⟩, fun z hz hl => ?_⟩ hne
  · rw [← H.same.nx z (hs hz)]
    exact hB.1.2 z hz
  · rw [← H.same.lk z (hs hz)]
    exact hB.2 z hz (H.link_imp hl)

/-- a vertex of `X` other than `p`, `x'`, `y'` lies in no triangle outside `X` -/
theorem Side.all_in (H : S.Side d X x y κ) (M : Min r S d k) (hj : κ.jins = 0) (ha : a ∈ X)
    (hb : b ∈ S.A) (e : S.org b = S.org a) (h1 : S.org a ≠ S.org x) (h2 : S.org a ≠ S.dst x)
    (h3 : S.org a ≠ S.org y) : b ∈ X := by
  have h := M.glued
  by_contra hc
  have hu : S.Regular X x y κ (S.org a) := ⟨⟨a, ha, rfl⟩, h1, fun e => by omega⟩
  rcases H.outs_rest M hu hb e hc with h4 | ⟨-, h4⟩ | ⟨c, rfl, h4⟩
  · exact h2 (by rw [← e, h4, h.org_lk H.x_mem.2.1])
  · exact h3 (by rw [← e, h4]; exact h.dst_lk H.y_mem.2.1)
  · obtain ⟨e1, e2⟩ := H.org_c M
    rcases h4 with rfl | rfl
    · exact h3 (e.symm.trans e1)
    · exact h3 (e.symm.trans e2)

/-- **`p` is the only vertex of `X` on the curve of `p`** -/
theorem Side.on_line (H : S.Side d X x y κ) (M : Min r S d k) (hj : κ.jins = 0)
    (hi : S.Inn X (S.org x)) (hP : S.Piece ln i₀) (hz : z ∈ X)
    (e : ln (S.org z) = ln (S.org x)) : S.org z = S.org x := by
  have h := M.glued
  by_contra hne
  have l1 : ln (S.org x) ≠ ln (S.dst x) := M.two_lines hP H.x_mem.2.1
  have l2 : ln (S.org x) ≠ ln (S.org y) := by
    have := M.two_lines hP H.y_mem.2.1
    rw [H.at_p] at this
    exact this.symm
  have all : ∀ a ∈ X, ∀ b ∈ S.A, S.org b = S.org a → S.org a ≠ S.org x →
      ln (S.org a) = ln (S.org x) → b ∈ X := fun a ha b hb e1 e2 e3 =>
    H.all_in M hj ha hb e1 e2 (fun e4 => l1 (by rw [← e4, e3])) fun e4 => l2 (by rw [← e4, e3])
  -- `K v`: `v` lies on the curve of `p`, and a wall outside `X` starts at `v`
  have key := hP.finest_names
    (fun v => ln v = ln (S.org x) ∧ ∃ w, S.Wall w ∧ w ∉ X ∧ S.org w = v) ?_
    (H.ts.1 H.x_mem.1) (H.ts.1 hz) e.symm ?_
  · obtain ⟨-, w, hw, hwX, e1⟩ := key
    exact hwX (all z hz w hw.1 e1 hne e)
  · intro q hq
    have e0 := hP.wall q hq
    have hnA := h.nxA q hq.1
    by_cases e1 : ln (S.org q) = ln (S.org x)
    · have e2 : ln (S.dst q) = ln (S.org x) := e0.trans e1
      by_cases hqX : q ∈ X
      · obtain ⟨n1, n2⟩ := hi q hqX hq
        constructor
        · rintro ⟨-, w, hw, hwX, e3⟩
          exact (hwX (all (S.nx q) (H.ts.2 q hqX) w hw.1 e3 n2 e2)).elim
        · rintro ⟨-, w, hw, hwX, e3⟩
          exact (hwX (all q hqX w hw.1 e3 n1 e1)).elim
      · refine ⟨fun _ => ⟨e1, q, hq, hqX, rfl⟩, fun _ => ⟨e2, ?_⟩⟩
        obtain ⟨w, hw, e3⟩ := hP.name_has_wall hnA
        refine ⟨w, hw, fun hwX => ?_, e3⟩
        by_cases e4 : S.org w = S.org x
        · exact (hi w hwX hw).1 e4
        · have h5 := all w hwX (S.nx q) hnA e3.symm e4 (by rw [e3]; exact e2)
          have h6 := H.ts.pv_mem h5
          rw [h.pv_nx hq.1] at h6
          exact hqX h6
    · constructor
      · rintro ⟨h1, -⟩
        exact (e1 (e0.symm.trans h1)).elim
      · rintro ⟨h1, -⟩
        exact (e1 h1).elim
  · obtain ⟨w, hw, e3⟩ := hP.name_has_wall (H.ts.1 H.x_mem.1)
    exact ⟨rfl, w, hw, fun hwX => (hi w hwX hw).1 e3, e3⟩

namespace CapG
variable (P : S.CapG X x o y)
include P

theorem sum_A {N : Type*} [AddCommMonoid N] (f : D → N) :
    ∑ z ∈ (S.capReg X x o y α β γ).A, f z = ∑ z ∈ S.A \ X, f z + (f x + (f o + f y)) := by
  rw [← P.sum_E f]
  refine Finset.sum_union (Finset.disjoint_left.2 fun z hz h1 => ?_)
  obtain ⟨h2, h3, h4⟩ := P.ne_R (Finset.mem_sdiff.1 hz).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1
  tauto

open Classical in
theorem tot_cap (v : V) : (S.capReg X x o y α β γ).tot v = (S.res (S.A \ X)).tot v +
    ((if S.org x = v then α else 0) + ((if S.dst x = v then β else 0) +
      (if S.org y = v then γ else 0))) := by
  rw [tot_eq, tot_eq, Finset.sum_filter, Finset.sum_filter, P.sum_A, P.org_x, org_o, P.org_y,
    ang_x, P.ang_o, P.ang_y]
  congr 1
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [P.same.org z hz, P.same.ang z hz]
  rfl

theorem exc_cap (l : V → ℕ) (i : ℕ) : (S.capReg X x o y α β γ).exc l i =
    ∑ z ∈ S.A \ X, (if l (S.org z) = i then S.ang z - (if S.Link z then (0 : ℝ) else 1) else 0) +
    ((if l (S.org x) = i then α else 0) + ((if l (S.dst x) = i then β - 1 else 0) +
      (if l (S.org y) = i then γ else 0))) := by
  unfold exc
  rw [Finset.sum_filter, P.sum_A, P.org_x, org_o, P.org_y, ang_x, P.ang_o, P.ang_y,
    ite_eq_left P.link_x, ite_eq_left P.link_y, ite_eq_right P.not_link_o, sub_zero, sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [P.same.org z hz, P.same.ang z hz]
  by_cases hl : S.Link z
  · rw [ite_eq_left hl, ite_eq_left ((P.link_R hz).2 hl)]
  · rw [ite_eq_right hl, ite_eq_right fun h1 => hl ((P.link_R hz).1 h1)]

omit P in
theorem exc_split (hX : X ⊆ S.A) (l : V → ℕ) (i : ℕ) : S.exc l i =
    ∑ z ∈ S.A \ X, (if l (S.org z) = i then S.ang z - (if S.Link z then (0 : ℝ) else 1) else 0) +
    ∑ z ∈ X, (if l (S.org z) = i then S.ang z - (if S.Link z then (0 : ℝ) else 1) else 0) := by
  unfold exc
  rw [Finset.sum_filter, Finset.sum_sdiff hX]

theorem card_W : (S.capReg X x o y α β γ).W.card = (S.W ∩ (S.A \ X)).card + 1 := by
  have h1 : (S.capReg X x o y α β γ).W = (S.W ∩ (S.A \ X)) ∪ {o} := by
    ext z
    rw [mem_W, Finset.mem_union, Finset.mem_inter, mem_W, Finset.mem_singleton]
    constructor
    · intro h2
      rcases mem_A.1 h2.1 with h3 | rfl | h3 | rfl
      · exact Or.inl ⟨(P.wall_R h3).1 h2, h3⟩
      · exact absurd P.link_x h2.2
      · exact Or.inr h3
      · exact absurd P.link_y h2.2
    · rintro (⟨h2, h3⟩ | rfl)
      · exact (P.wall_R h3).2 h2
      · exact P.wall_o
  rw [h1, Finset.card_union_of_disjoint, Finset.card_singleton]
  rw [Finset.disjoint_singleton_right]
  exact fun h2 => (Finset.mem_sdiff.1 (Finset.mem_inter.1 h2).2).2 P.oX

theorem conn (hR : (S.res (S.A \ X)).Conn) : (S.capReg X x o y α β γ).Conn := by
  have h := P.glued (α := α) (β := β) (γ := γ)
  have h1 := Conn.union h P.tset_R P.tset_E ((P.twin_R (α := α) (β := β) (γ := γ)).conn hR) ?_
    P.x_mem.2.2 ((P.link_R P.x_mem.2.2).2 (P.x_mem.2.1.symm P.h)) ?_
  · exact h1
  · rw [← P.tri_x (α := α) (β := β) (γ := γ)]
    exact h.tri_conn P.link_x.1
  · change S.lk (S.lk x) ∈ _
    rw [P.h.lk2 _ P.x_mem.2.1.1]
    exact Finset.mem_insert_self _ _

end CapG

section Cap
variable (Q : CapOf r S d k X x y κ c₁ c₂ o α β γ)
include Q

/-- **The angles of `S₀`** at every vertex are together less than 360 degrees. At `x'` and `y'`
this follows
from `Side.rest_lt` -/
theorem CapOf.lt2 (hP : S.Piece ln i₀) (v : V) : (S.capReg X x o y α β γ).tot v < 2 := by
  classical
  have M := Q.M
  have H := Q.H
  obtain ⟨n1, n2, n3⟩ := H.three_names M
  obtain ⟨r1, r2⟩ := H.rest_lt M Q.hj
  have hA := Q.ang
  have hsum := hA.sum
  have hb := hA.b0
  have hg := hA.g0
  have ha : 0 < α := by
    rw [hA.a0]
    obtain ⟨l1, i1, h1⟩ := M.ok.part H.ts (H.connX M)
    exact h1.tot_pos (x := x) H.x_mem.1
  rw [Q.capG.tot_cap]
  by_cases e1 : S.org x = v
  · subst e1
    rw [ite_eq_left rfl, ite_eq_right n1.symm, ite_eq_right n2.symm, hA.a0, add_zero, add_zero]
    have h1 : S.tot (S.org x) = (S.res (S.A \ X)).tot (S.org x) + (S.res X).tot (S.org x) := by
      rw [tot_eq, tot_eq, tot_eq, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
      exact (Finset.sum_sdiff H.ts.1).symm
    rw [← h1]
    exact hP.lt2 _
  · rw [ite_eq_right e1]
    by_cases e2 : S.dst x = v
    · subst e2
      rw [ite_eq_left rfl, ite_eq_right n3.symm]
      linarith
    · rw [ite_eq_right e2]
      by_cases e3 : S.org y = v
      · subst e3
        rw [ite_eq_left rfl]
        linarith
      · rw [ite_eq_right e3]
        have h1 := hP.res_tot_le (B := S.A \ X) Finset.sdiff_subset v
        have h2 := hP.lt2 v
        linarith

/-- a curve `j` that keeps its number keeps its turning: it is the curve of `p`, or it has no
vertex in `X` -/
theorem CapOf.exc_other (hP : S.Piece ln i₀) {l : V → ℕ} {j : ℕ}
    (hl : ∀ v, l v = j ↔ ln v = j) (hx : ln (S.dst x) ≠ j) (hy : ln (S.org y) ≠ j)
    (hj : ln (S.org x) = j ∨ ∀ z ∈ X, ln (S.org z) ≠ j) :
    (S.capReg X x o y α β γ).exc l j = S.exc ln j := by
  classical
  have M := Q.M
  have H := Q.H
  rw [Q.capG.exc_cap, CapG.exc_split H.ts.1, ite_eq_right (fun e => hx ((hl _).1 e)),
    ite_eq_right (fun e => hy ((hl _).1 e)), add_zero, add_zero]
  congr 1
  · refine Finset.sum_congr rfl fun z _ => ?_
    by_cases e : ln (S.org z) = j
    · rw [ite_eq_left e, ite_eq_left ((hl _).2 e)]
    · rw [ite_eq_right e, ite_eq_right fun e1 => e ((hl _).1 e1)]
  · by_cases e : ln (S.org x) = j
    · rw [ite_eq_left ((hl _).2 e), Q.ang.a0, tot_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun z hz => ?_
      have h1 : S.org z = S.org x ↔ ln (S.org z) = j := by
        rw [← e]
        exact ⟨fun e1 => by rw [e1], fun e1 => H.on_line M Q.hj Q.hi hP hz e1⟩
      by_cases e2 : S.org z = S.org x
      · have hl2 : S.Link z := by
          by_contra hc
          exact (Q.hi z hz ⟨H.ts.1 hz, hc⟩).1 e2
        rw [ite_eq_left (h1.1 e2), ite_eq_left hl2, sub_zero]
        exact ite_eq_left e2
      · rw [ite_eq_right fun e3 => e2 (h1.2 e3)]
        exact ite_eq_right e2
    · rw [ite_eq_right fun e1 => e ((hl _).1 e1)]
      symm
      exact Finset.sum_eq_zero fun z hz => ite_eq_right (hj.resolve_left e z hz)

/-- **Lemma 10.1**: `S₀` is a complex -/
theorem CapOf.ok : (S.capReg X x o y α β γ).OK := by
  classical
  have M := Q.M
  have H := Q.H
  have h := M.glued
  have P := Q.capG
  have hg := P.glued (α := α) (β := β) (γ := γ)
  have hs := P.same (α := α) (β := β) (γ := γ)
  obtain ⟨ln, i₀, hP⟩ := M.ok
  have l1 : ln (S.dst x) ≠ ln (S.org x) := (M.two_lines hP H.x_mem.2.1).symm
  have l2 : ln (S.org y) ≠ ln (S.org x) := by
    have := M.two_lines hP H.y_mem.2.1
    rwa [H.at_p] at this
  set L := (S.res X).labels ln with hL
  have cL : ln (S.org x) ∈ L := mem_touch.2 ⟨x, H.x_mem.1, rfl⟩
  have mL : ln (S.dst x) ∈ L := mem_touch.2 ⟨S.nx x, H.ts.2 _ H.x_mem.1, rfl⟩
  have yL : ln (S.org y) ∈ L := mem_touch.2 ⟨y, H.y_mem.1, rfl⟩
  set N := L.erase (ln (S.org x)) with hN
  have mN : ln (S.dst x) ∈ N := Finset.mem_erase.2 ⟨l1, mL⟩
  have yN : ln (S.org y) ∈ N := Finset.mem_erase.2 ⟨l2, yL⟩
  have cN : ln (S.org x) ∉ N := fun h1 => (Finset.mem_erase.1 h1).1 rfl
  have LS : L ⊆ S.labels ln := touch_sub H.ts.1
  set m := ln (S.dst x) with hm
  set l : V → ℕ := melt N m ∘ ln with hl
  have e1 : l (S.org x) = ln (S.org x) := melt_of_notMem cN
  have e2 : l (S.dst x) = m := melt_of_mem mN
  have e3 : l (S.org y) = m := melt_of_mem yN
  have hlab : (S.capReg X x o y α β γ).labels l =
      insert (ln (S.org x)) (insert m (S.labels ln \ L)) := by
    ext j
    rw [mem_labels, Finset.mem_insert, Finset.mem_insert, Finset.mem_sdiff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases CapG.mem_A.1 hz with h1 | rfl | rfl | rfl
      · rw [hs.org z h1]
        by_cases h2 : ln (S.org z) ∈ N
        · exact Or.inr (Or.inl (melt_of_mem h2))
        · have h3 : l (S.org z) = ln (S.org z) := melt_of_notMem h2
          rw [h3]
          by_cases h4 : ln (S.org z) = ln (S.org x)
          · exact Or.inl h4
          · refine Or.inr (Or.inr ⟨mem_labels.2 ⟨z, (Finset.mem_sdiff.1 h1).1, rfl⟩, fun h5 => ?_⟩)
            exact h2 (Finset.mem_erase.2 ⟨h4, h5⟩)
      · rw [P.org_x]
        exact Or.inl e1
      · rw [CapG.org_o]
        exact Or.inr (Or.inl e2)
      · rw [P.org_y]
        exact Or.inr (Or.inl e3)
    · rintro (rfl | rfl | ⟨h1, h2⟩)
      · exact ⟨x, P.link_x.1, by rw [P.org_x, e1]⟩
      · exact ⟨o, P.wall_o.1, by rw [CapG.org_o, e2]⟩
      · obtain ⟨z, hz, rfl⟩ := mem_labels.1 h1
        have h3 : z ∈ S.A \ X := Finset.mem_sdiff.2 ⟨hz, fun h3 => h2 (mem_touch.2 ⟨z, h3, rfl⟩)⟩
        refine ⟨z, CapG.R_sub h3, ?_⟩
        rw [hs.org z h3]
        exact melt_of_notMem fun h4 => h2 (Finset.mem_erase.1 h4).2
  have n1 : m ∉ S.labels ln \ L := fun h1 => (Finset.mem_sdiff.1 h1).2 mL
  have n2 : ln (S.org x) ∉ insert m (S.labels ln \ L) := by
    intro h1
    rcases Finset.mem_insert.1 h1 with h1 | h1
    · exact l1 h1.symm
    · exact (Finset.mem_sdiff.1 h1).2 cL
  have hcard : ((S.capReg X x o y α β γ).labels l).card + L.card = (S.labels ln).card + 2 := by
    rw [hlab, Finset.card_insert_of_notMem n2, Finset.card_insert_of_notMem n1]
    have := Finset.card_sdiff_add_card_eq_card LS
    omega
  have hNc : N.card + 1 = L.card := Finset.card_erase_add_one cL
  -- the numbers of triangles, walls, and curves
  have k1 := hP.euler
  have k2 := (hP.melt_count H.ts (H.connX M) (H.connR M) mL).2.1
  rw [H.card_exits, ← hL] at k2
  have k3 : (S.res X).W.card = (S.W ∩ X).card + (S.exits X).card := card_W_res H.ts.1
  rw [H.card_exits] at k3
  have k4 := card_W_cut S X
  have k5 := Finset.card_sdiff_add_card_eq_card H.ts.1
  have k6 := P.card_W (α := α) (β := β) (γ := γ)
  have k7 := P.card (α := α) (β := β) (γ := γ)
  -- the turning of the curves
  have other : ∀ j, j ∉ N → (ln (S.org x) = j ∨ j ∉ L) →
      (S.capReg X x o y α β γ).exc l j = S.exc ln j := by
    intro j h1 h2
    refine Q.exc_other hP (fun v => melt_eq_other mN h1) (fun e => h1 (e ▸ mN))
      (fun e => h1 (e ▸ yN)) (h2.imp id fun h3 z hz e => h3 (mem_touch.2 ⟨z, hz, e⟩))
  have hmelt : (S.capReg X x o y α β γ).exc l m =
      ∑ j ∈ N, S.exc ln j - 2 * (N.card : ℝ) + 2 := by
    have s1 := sum_exc_all (S.capReg X x o y α β γ) l
    rw [hlab, Finset.sum_insert n2, Finset.sum_insert n1, other _ cN (Or.inl rfl),
      Finset.sum_congr rfl (fun j hj => other j
        (fun h1 => (Finset.mem_sdiff.1 hj).2 (Finset.mem_erase.1 h1).2)
        (Or.inr (Finset.mem_sdiff.1 hj).2)), P.sum_A, CapG.ang_x, P.ang_o, P.ang_y,
      Finset.sum_congr rfl hs.ang, k6] at s1
    have s2 := hP.gauss
    rw [← Finset.sum_sdiff LS, ← Finset.add_sum_erase L _ cL, ← hN] at s2
    have s3 := hP.sum_ang_on (H.ts.compl h)
    have s4 := Q.ang.sum
    have q1 : (6 * (S.labels ln).card + 3 * S.W.card : ℝ) = S.A.card + 12 := by exact_mod_cast k1
    have q2 : (6 * L.card + 3 * (S.res X).W.card : ℝ) = X.card + 6 * 2 + 6 := by exact_mod_cast k2
    have q3 : ((S.res X).W.card : ℝ) = (S.W ∩ X).card + 2 := by exact_mod_cast k3
    have q4 : ((S.W ∩ (S.A \ X)).card + (S.W ∩ X).card : ℝ) = S.W.card := by exact_mod_cast k4
    have q5 : ((S.A \ X).card + X.card : ℝ) = S.A.card := by exact_mod_cast k5
    have q6 : (N.card + 1 : ℝ) = L.card := by exact_mod_cast hNc
    push_cast at s1
    linarith
  refine ⟨l, melt N m i₀, ⟨hg, P.conn (H.connR M), ?_, ?_, ?_, ?_, Q.lt2 hP, ?_⟩⟩
  · -- walls
    intro z hz
    rcases CapG.mem_A.1 hz.1 with h1 | rfl | rfl | rfl
    · have h2 : (S.capReg X x o y α β γ).dst z = S.dst z := hs.dst P.tR.2 h1
      rw [h2, hs.org z h1]
      exact congrArg (melt N m) (hP.wall z ((P.wall_R h1).1 hz))
    · exact absurd P.link_x hz.2
    · rw [P.dst_o, CapG.org_o, e2, e3]
    · exact absurd P.link_y hz.2
  · rw [k6]
    omega
  · intro z hz
    rcases CapG.mem_A.1 hz with h1 | rfl | rfl | rfl
    · rw [hs.ang z h1]
      exact hP.pos z (P.tR.1 h1)
    · rw [CapG.ang_x, Q.ang.a0]
      obtain ⟨l1, i1, h1⟩ := M.ok.part H.ts (H.connX M)
      exact h1.tot_pos (x := z) H.x_mem.1
    · rw [P.ang_o]
      exact Q.ang.b0
    · rw [P.ang_y]
      exact Q.ang.g0
  · have hsum := Q.ang.sum
    intro z hz
    rcases CapG.mem_A.1 hz with h1 | rfl | rfl | rfl
    · rw [hs.pv P.tR.2 h1, hs.nx z h1, hs.ang z h1, hs.ang _ (P.tR.2 z h1),
        hs.ang _ (P.tR.pv_mem h1)]
      exact hP.sum1 z (P.tR.1 h1)
    · rw [P.pv_x, CapG.nx_x, CapG.ang_x, P.ang_o, P.ang_y]
      exact hsum
    · rw [P.pv_o, P.nx_o, CapG.ang_x, P.ang_o, P.ang_y]
      linarith
    · rw [P.pv_y, P.nx_y, CapG.ang_x, P.ang_o, P.ang_y]
      linarith
  · -- hole curves
    intro j hj hjo
    rw [hlab, Finset.mem_insert, Finset.mem_insert] at hj
    rcases hj with rfl | rfl | hj
    · rw [other _ cN (Or.inl rfl)]
      refine hP.hole _ (LS cL) fun e => hjo ?_
      rw [← e]
      exact (melt_of_notMem cN).symm
    · rw [hmelt]
      have h1 : i₀ ∉ N := fun h1 => hjo (melt_of_mem h1).symm
      have h2 : N.card • (2 : ℝ) ≤ ∑ j ∈ N, S.exc ln j :=
        Finset.card_nsmul_le_sum _ _ _ fun j h3 =>
          hP.hole j (LS (Finset.mem_erase.1 h3).2) fun e => h1 (e ▸ h3)
      rw [nsmul_eq_mul] at h2
      linarith
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hj
      have h3 : j ∉ N := fun h3 => h2 (Finset.mem_erase.1 h3).2
      rw [other j h3 (Or.inr h2)]
      refine hP.hole j h1 fun e => hjo ?_
      rw [← e]
      exact (melt_of_notMem h3).symm

end Cap

end Reg
end VertexGuards
