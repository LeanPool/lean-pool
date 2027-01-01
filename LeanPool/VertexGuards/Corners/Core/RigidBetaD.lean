/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.RigidBeta
public import LeanPool.VertexGuards.Corners.Core.RigidTurn

/-! # Rigid fragments: the exception is a wall, second part

The rest of the proof of Lemma 9.6, and the whole lemma (`MinS.rigid_beta`). In the cases that
are left, `a₁` is convex, and the critical pair is flippable or counted.

**The letters.** `c : a₁ → b₁` is the wall of `t₁`, `z₁ = apex c`, `q = target c`, and `J₁` is the
triangle of
`nb c`. `E₁` is the triangle of `e`, with `e : a₁ → q`, `nx e : q → u₁`, and the loaded wall
`pv e = frt c : u₁ → a₁`. Behind `nx e` lies the plain triangle `g₁` with the wall `g` and the
apex `q`. The
vertices other than `p` have together the charge 3, and `a₁` has charge 1.

* Let `w` be a vertex with a charge of at least 1 that no other convex vertex uses. A convex
vertex other than
  `p`, `a₁`, `u₁`, `w` would have a share in a charge of 2, and 4 is more than 3
  (`MinS.beta_conv`). So only
  `a₁` and `u₁` can be convex besides `p`, and then all three are convex (`MinS.all_conv`).
* If `q ≠ p`, take `w = q`. A link `l` is reflex at `q`, and neither of its triangles is plain:
this is `q a₁`
  for a flippable pair (`MinS.beta_mark`) and `q z₁` for a reflex pair (`MinS.mk_or_idle`). Then
  all other
  vertices have charge 0, and `q u₁` is reflex at `q`, too (`MinS.beta_core`). For a flippable pair,
  Lemma 9.3(b) gives the inequality (9.2) at `q`. For a reflex pair, `q z₁` and `q u₁`
  are not sides of one triangle, a contradiction.
* If `q = p`, take `w = u₁`. In `X`, `E₁` is the only triangle at `u₁` (`MinS.beside_net`). Since
`p` is
  convex, no link inside `X` is reflex at `p`. So the pair is not flippable, because `q a₁` would
  be reflex
  there. And for a reflex pair, `z₁ p` leads out of `X`, `z₁` is the vertex `y` of the paper, and
  `z₁ a₁` and
  `z₁ b₁` are reflex there. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d c e g l s s' u x y : D} {k : ℕ}
  {X : Finset D} {p v w c₁ c₂ : V} {A : Finset V}

/-! ## The exception is a wall beside the junction of a critical pair

The hypothesis is `hb : S.FrontBeside c`; and `z₁ = apex c`, `a₁ = org c`, `b₁ = dst c`, `q =
target c`,
`u₁ = org (frt c)`. -/

/-! ### The loaded triangle beside the junction -/

/-- what is known about the loaded triangle `E₁` of `e` beside `J₁`, and about the wall `g` of the
plain
triangle `g₁` behind `nx e` -/
structure Beside (S : Reg D V) (X : Finset D) (p : V) (c e g : D) : Prop where
  wt : S.WT c
  jn : S.Jn (S.nb c)
  nbX : S.nb c ∈ X
  obX : S.ob c ∈ X
  eX : e ∈ X
  fX : S.frt c ∈ X
  fw : S.FreeWish (S.frt c)
  ef : S.frt c = S.pv e
  le : S.lk (S.pv (S.nb c)) = e
  el : S.lk e = S.pv (S.nb c)
  /-- the third side of `E₁` is a wall -/
  fl : ¬ S.Link (S.pv e)
  l1 : S.Link (S.nx e)
  oe : S.org e = S.org c
  oq : S.org (S.nx e) = S.target c
  fd : S.dst (S.frt c) = S.org c
  /-- `E₁` is not plain -/
  nw : ∀ y ∈ S.tri e, ¬ S.HasWT y
  /-- the triangle behind `nx e` is plain -/
  wh : S.HasWT (S.lk (S.nx e))
  gw : S.WT g
  gl : S.nx g = S.lk (S.nx e)
  ga : S.apex g = S.target c
  na : S.org (S.frt c) ≠ S.org c
  nq : S.org (S.frt c) ≠ S.target c
  aq : S.org c ≠ S.target c
  up : S.org (S.frt c) ≠ p

/-! ### Sums -/

/-- for a function that is not negative, the sum over a set and two more values are together at
most the whole
sum -/
theorem sum_two_add {N A : Finset V} {f : V → ℤ} {a u : V} (h0 : ∀ v ∈ N, 0 ≤ f v)
    (hA : A ⊆ N) (ha : a ∈ N) (hu : u ∈ N) (hau : a ≠ u) (haA : a ∉ A) (huA : u ∉ A) :
    ∑ v ∈ A, f v + f a + f u ≤ ∑ v ∈ N, f v := by
  classical
  have h1 : insert a (insert u A) ⊆ N := insert_subset ha (insert_subset hu hA)
  have h2 : ∑ v ∈ insert a (insert u A), f v ≤ ∑ v ∈ N, f v :=
    sum_le_sum_of_subset_of_nonneg h1 fun v hv _ => h0 v hv
  have h3 : a ∉ insert u A := by
    rw [mem_insert, not_or]
    exact ⟨hau, haA⟩
  rw [sum_insert h3, sum_insert huA] at h2
  linarith

/-- if only two vertices besides `p` can be convex, then `p` and these two are convex -/
theorem MinS.all_conv (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p)
    (hc : ∀ v ∈ S.nms X, v ≠ p → (S.res X).tot v < 1 → v = c₁ ∨ v = c₂) :
    (S.res X).tot p < 1 ∧ (S.res X).tot c₁ < 1 ∧ (S.res X).tot c₂ < 1 := by
  obtain ⟨a, ha, b, hb, c, hc', n1, n2, n3, ta, tb, tc, -⟩ := h.three M hi
  have hall : ∀ v ∈ S.nms X, (S.res X).tot v < 1 → v = p ∨ v = c₁ ∨ v = c₂ := by
    intro v hv tv
    by_cases e : v = p
    · exact Or.inl e
    · exact Or.inr (hc v hv e tv)
  have key : ∀ w, w = p ∨ w = c₁ ∨ w = c₂ → w = a ∨ w = b ∨ w = c := by
    have k1 := hall a ha ta
    have k2 := hall b hb tb
    have k3 := hall c hc' tc
    intro w hw
    grind
  have hin : ∀ w, w = p ∨ w = c₁ ∨ w = c₂ → (S.res X).tot w < 1 := by
    intro w hw
    rcases key w hw with e | e | e
    · rw [e]
      exact ta
    · rw [e]
      exact tb
    · rw [e]
      exact tc
  exact ⟨hin p (Or.inl rfl), hin c₁ (Or.inr (Or.inl rfl)), hin c₂ (Or.inr (Or.inr rfl))⟩

/-! ### The vertex `u₁` for `q = p` -/

/-- if `q = p`, the link `p u₁` leads out of `X`, because no plain triangle of `X` has the apex
`p` -/
theorem MinS.beta_exit (M : Min r S d k) (h : MinS r S d X p 0) (B : S.Beside X p c e g)
    (hq : S.target c = p) : S.nx e ∈ S.exits X := by
  refine Reg.mem_exits.2 ⟨(h.ts M).2 _ B.eX, B.l1, fun h1 => ?_⟩
  have gX : g ∈ X := by
    have h2 : S.nx g ∈ X := by
      rw [B.gl]
      exact h1
    have h3 := (h.ts M).pv_mem h2
    rwa [M.glued.pv_nx B.gw.1.1.1] at h3
  exact h.quiet M gX B.gw.1 (B.ga.trans hq)

/-- then `E₁` is the only triangle of `X` at `u₁`, no link inside `X` ends there, and `u₁` has a
charge of at
least 1 -/
theorem MinS.beside_net (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p)
    (B : S.Beside X p c e g) (hq : S.target c = p) : 1 ≤ S.net X (S.org (S.frt c)) := by
  classical
  have t := M.glued
  have hX := h.ts M
  have hE := h.beta_exit M B hq
  have hw : S.Wall (S.frt c) := by
    refine ⟨hX.1 B.fX, ?_⟩
    rw [B.ef]
    exact B.fl
  obtain ⟨ln, o, hP⟩ := M.ok.part hX (h.connX M)
  obtain ⟨m, ρ, R⟩ := hP.exists_row (h.exact M hi) (x := S.frt c) B.fX
  have R : (S.res X).Row (S.org (S.frt c)) m ρ := R
  obtain ⟨i, hi1, ei⟩ := R.index (show S.frt c ∈ (S.res X).A from B.fX) rfl
  have w1 : (S.res X).Wall (S.frt c) := (wall_res hX.1).2 (Or.inl ⟨hw, B.fX⟩)
  have w2 : (S.res X).Wall ((S.res X).pv (S.frt c)) := by
    refine (wall_res hX.1).2 (Or.inr ?_)
    change S.pv (S.frt c) ∈ S.exits X
    rw [B.ef, t.pv_pv (hX.1 B.eX)]
    exact hE
  have i0 : i = 0 := (R.wall_iff (t.res hX) hi1).1 (by rw [ei]; exact w1)
  have i1 : i = m - 1 := (R.wall_pv_iff hi1).1 (by rw [ei]; exact w2)
  have only : ∀ s ∈ X, S.org s = S.org (S.frt c) → s = S.frt c := by
    intro s hs es
    obtain ⟨n, hn, en⟩ := R.index (show s ∈ (S.res X).A from hs) es
    have h1 : n = i := by omega
    rw [← en, ← ei, h1]
  have hU : S.U X (S.org (S.frt c)) = 0 := by
    rw [M.U_eq hX]
    refine sum_eq_zero fun s hs => ?_
    obtain ⟨h1, _, h2, h3⟩ := mem_filter.1 hs
    have h4 := h2.1
    rw [only s h1 h3] at h4
    exact (hw.2 h4).elim
  have h1 := (M.E_eq hX B.fX B.fw.1).1
  have h2 := h.cop_one M ⟨_, B.fX, rfl⟩ B.up
  unfold net
  rw [hU, h1, h2]
  omega

section Beta
variable (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p) (hc : c ∈ X)
  (hb : S.FrontBeside c)
include M h hi hc hb

theorem MinS.beside (f : S.FFlag d c ∨ S.DFlag d c) : ∃ e g, S.Beside X p c e g := by
  have t := M.glued
  have hX := h.ts M
  obtain ⟨hw, hj, _, _⟩ := M.flag_jn f
  obtain ⟨n1, n2⟩ := h.inner_nb M hi hc hw
  obtain ⟨e1, e2⟩ := h.beta_front M hi hc hb f
  have l0 : S.Link (S.pv (S.nb c)) := hj _ Reg.pv_mem_tri
  have hgw := hb.2
  have ef : S.frt c = S.pv (S.lk (S.pv (S.nb c))) := rfl
  have oe : S.org (S.lk (S.pv (S.nb c))) = S.org c := (t.org_lk l0).trans (hw.dst_pv_nb M)
  have oq : S.org (S.nx (S.lk (S.pv (S.nb c)))) = S.target c := t.dst_lk l0
  have el : S.lk (S.lk (S.pv (S.nb c))) = S.pv (S.nb c) := t.lk2 _ l0.1
  have heA : S.lk (S.pv (S.nb c)) ∈ S.A := l0.2.1
  generalize he : S.lk (S.pv (S.nb c)) = e at *
  have fA := hX.1 e1
  have hwall : S.Wall (S.frt c) := ⟨fA, t.dmW _ fA e2.1⟩
  have k2 := (M.links_of_wall hwall).2
  rw [ef, t.pv_pv heA] at k2
  have k3 : S.lk (S.nx e) ∈ S.A := k2.2.1
  obtain ⟨m1, m2, m3⟩ := M.corners heA
  refine ⟨e, S.pv (S.lk (S.nx e)), ?_⟩
  exact {
    wt := hw
    jn := hj
    nbX := n1
    obX := n2
    eX := by
      have h1 := hX.2 _ e1
      rwa [ef, t.nx_pv heA] at h1
    fX := e1
    fw := e2
    ef := ef
    le := he
    el := el
    fl := by
      rw [← ef]
      exact hwall.2
    l1 := k2
    oe := oe
    oq := oq
    fd := by
      rw [ef, t.dst_pv heA]
      exact oe
    nw := by
      intro y hy
      refine wish_not_hasWT t fA e2.1 ?_
      rw [ef, t.tri_pv heA]
      exact hy
    wh := ⟨_, Reg.pv_mem_tri, hgw⟩
    gw := hgw
    gl := t.nx_pv k3
    ga := by
      change S.org (S.pv (S.pv (S.lk (S.nx e)))) = _
      rw [t.pv_pv k3]
      exact (t.dst_lk k2).trans oq
    na := fun h1 => m3 (by rw [← ef, h1, oe])
    nq := fun h1 => m2 (by rw [← ef, h1]; exact oq)
    aq := (M.flag_names f).2.1.symm
    up := fun h1 => by
      have h2 := h.bare M _ fA (Or.inl h1)
      have h3 := e2.1
      omega }

/-! ### The count -/

/-- **The count.** The vertices other than `p` have together the charge 3, and `a₁` has charge 1.
Let `w` be a
vertex with a charge of at least 1 that is not used by other convex vertices; and let `w` be `u₁`,
or not
convex. Then no vertex other than `p`, `a₁`, `u₁` is convex, because it would have a share in a
charge of 2 -/
theorem MinS.beta_conv (f : S.FFlag d c ∨ S.DFlag d c ∧ S.HasWT (S.ob c)) (B : S.Beside X p c e g)
    (hy : w ∈ S.nms X) (hyp : w ≠ p) (hya : w ≠ S.org c) (h1 : 1 ≤ S.net X w)
    (hyc : w = S.org (S.frt c) ∨ ¬ (S.res X).tot w < 1)
    (hyA : ∀ v A, S.Pay X v A → w ≠ v → w ∉ A) :
    ∀ v ∈ S.nms X, v ≠ p → (S.res X).tot v < 1 → v = S.org c ∨ v = S.org (S.frt c) := by
  classical
  intro v hv hvp hl
  by_contra hn
  rw [not_or] at hn
  have hX := h.ts M
  have f' : S.FFlag d c ∨ S.DFlag d c := f.imp id fun k => k.1
  obtain ⟨a1, a2, a3⟩ := h.beta_a M hi hc hb f'
  obtain ⟨b1, b2⟩ := h.beta_sum M hi hc hb f
  have hyv : w ≠ v := by
    intro e
    rcases hyc with e1 | e1
    · exact hn.2 (e.symm.trans e1)
    · exact e1 (by rw [e]; exact hl)
  rcases h.pay M hv hvp hl with ⟨A, k⟩ | ⟨q', q1, q2, q3⟩ | u | u
  · have s1 := h.sum_rest M hi
    have b1' : (S.phi X : ℤ) + S.DD X = 1 := by exact_mod_cast b1
    have n1 : S.org c ∉ A := by
      rw [← B.fd]
      exact (k.not_free M hX B.fX B.fw).2
    have n2 : A ⊆ (S.nms X).erase p := fun u hu =>
      mem_erase.2 ⟨fun e => k.not_p M h hvp (by rw [← e]; exact hu), k.sub hu⟩
    have s2 := sum_two_add (N := (S.nms X).erase p) (A := A) (a := S.org c) (u := w)
      (f := S.net X) (fun v _ => M.net_nonneg hX v) n2
      (mem_erase.2 ⟨a2, mem_nms.2 ⟨c, hc, rfl⟩⟩) (mem_erase.2 ⟨hyp, hy⟩) hya.symm n1
      (hyA v A k hyv)
    have s3 := k.two
    linarith
  · have e1 : q' = S.frt c := (h.free_unique M rfl hi).1 q' q1 _ B.fX q2 B.fw
    rw [e1] at q3
    rcases q3 with q3 | q3
    · exact hn.2 q3.symm
    · exact hn.1 (q3.symm.trans B.fd)
  · exact (b2 v).1 u
  · exact (b2 v).2 u

/-- **The case `q ≠ p`.** Let a link `l` inside `X` be reflex at `q`, and let neither of its two
triangles be
plain. Then only `p`, `a₁`, `u₁` can be convex, all vertices other than these and `q` have charge
0, and the
link `q u₁`, which is inside `X`, is reflex at `q`, too -/
theorem MinS.beta_core (f : S.FFlag d c ∨ S.DFlag d c ∧ S.HasWT (S.ob c)) (hq : S.target c ≠ p)
    (B : S.Beside X p c e g) (m : S.Mk l) (l1 : l ∈ X) (l2 : S.lk l ∈ X)
    (ol : S.org l = S.target c) (w1 : ¬ S.HasWT l) (w2 : ¬ S.HasWT (S.lk l)) :
    (∀ v ∈ S.nms X, v ≠ p → (S.res X).tot v < 1 → v = S.org c ∨ v = S.org (S.frt c)) ∧
      (∀ v ∈ S.nms X, v ≠ p → v ≠ S.org c → v ≠ S.org (S.frt c) → v ≠ S.target c →
        S.net X v = 0) ∧ S.Mk (S.nx e) ∧ S.lk (S.nx e) ∈ X := by
  classical
  have t := M.glued
  have hX := h.ts M
  obtain ⟨ln, o, hP⟩ := M.ok
  have f' : S.FFlag d c ∨ S.DFlag d c := f.imp id fun k => k.1
  have hbq : S.Bare (S.target c) := M.target_bare f'
  have qn : S.target c ∈ S.nms X := mem_nms.2 ⟨l, l1, ol⟩
  have net1 : 1 ≤ S.net X (S.target c) :=
    M.net_one hX (h.cop_one M ⟨l, l1, ol⟩ hq).ge hbq m ol w1 w2
  have nq : ¬ (S.res X).tot (S.target c) < 1 := by
    have h1 := M.mark_tot hX l1 l2 m
    rw [ol] at h1
    exact not_lt.2 h1
  -- `q` is not used by a convex vertex: no loaded wall ends at `q`, and `l` is not a side of a
  -- trivial fragment
  have hyA : ∀ v A, S.Pay X v A → S.target c ≠ v → S.target c ∉ A := by
    intro v A k hv hA
    rcases k.who with ⟨k1, _⟩ | ⟨q', hq', k1, _, k3⟩ | ⟨q', hq', k1, k2, k3⟩
    · exact hv (k1 _ hA)
    · have h0 := k1.1
      rcases k3 _ hA with e1 | e1
      · have h3 := hbq q' (hX.1 hq') (Or.inl e1.symm)
        omega
      · have h3 := hbq q' (hX.1 hq') (Or.inr e1.symm)
        omega
    · have e1 : S.target c = S.apex q' := (k2 _ hA).resolve_left hv
      rcases k3 with ⟨_, _, k4⟩ | ⟨_, _, k4⟩
      · have e2 : l = S.pv q' := k4 l m (ol.trans e1)
        refine w2 ?_
        rw [e2]
        exact ⟨_, Reg.pv_mem_tri, k1.2.2⟩
      · have e2 : l = S.lk (S.nx q') := k4 l m (ol.trans e1)
        refine w1 ?_
        rw [e2]
        exact ⟨_, Reg.nx_mem_tri, k1.2.1⟩
  have K := h.beta_conv M hi hc hb f B qn hq B.aq.symm net1 (Or.inr nq) hyA
  obtain ⟨_, _, tu⟩ := h.all_conv M hi K
  obtain ⟨a1, a2, _⟩ := h.beta_a M hi hc hb f'
  obtain ⟨b1, _⟩ := h.beta_sum M hi hc hb f
  have un : S.org (S.frt c) ∈ S.nms X := mem_nms.2 ⟨_, B.fX, rfl⟩
  have netu : 1 ≤ S.net X (S.org (S.frt c)) := (M.net_convex hX un tu).2.2
  have gX : g ∈ X := h.posts_in M rfl ⟨l, l1, ol⟩ hq B.gw.1 B.ga
  have wX : S.lk (S.nx e) ∈ X := by
    rw [← B.gl]
    exact hX.2 _ gX
  refine ⟨K, ?_, ?_, wX⟩
  · intro v hv v1 v2 v3 v4
    have s1 := h.sum_rest M hi
    have b1' : (S.phi X : ℤ) + S.DD X = 1 := by exact_mod_cast b1
    have n0 : ({S.org (S.frt c), v} : Finset V) ⊆ (S.nms X).erase p := by
      intro u hu
      rw [mem_insert, mem_singleton] at hu
      rcases hu with e1 | e1
      · rw [e1]
        exact mem_erase.2 ⟨B.up, un⟩
      · rw [e1]
        exact mem_erase.2 ⟨v1, hv⟩
    have n1 : S.org c ∉ ({S.org (S.frt c), v} : Finset V) := by
      rw [mem_insert, mem_singleton, not_or]
      exact ⟨B.na.symm, v2.symm⟩
    have n2 : S.target c ∉ ({S.org (S.frt c), v} : Finset V) := by
      rw [mem_insert, mem_singleton, not_or]
      exact ⟨B.nq.symm, v4.symm⟩
    have s2 := sum_two_add (N := (S.nms X).erase p) (a := S.org c) (u := S.target c)
      (f := S.net X) (fun v _ => M.net_nonneg hX v) n0
      (mem_erase.2 ⟨a2, mem_nms.2 ⟨c, hc, rfl⟩⟩) (mem_erase.2 ⟨hq, qn⟩) B.aq n1 n2
    rw [sum_pair v3.symm] at s2
    have s3 := M.net_nonneg hX v
    exact le_antisymm (by linarith) s3
  · have eA := hX.1 B.eX
    have elk : S.lk (S.lk (S.nx e)) = S.nx e := t.lk2 _ B.l1.1
    rcases mk_cases hP B.l1 with h1 | h1 | h1
    · -- not flippable: `g₁` is plain, and `E₁` is not a junction
      exfalso
      have h2 : S.Flp (S.lk (S.nx e)) := ⟨B.l1.symm t, h1.2.2, by rw [elk]; exact h1.2.1⟩
      have h3 : S.lk (S.nx e) ∈ S.tri g := by
        rw [← B.gl]
        exact Reg.nx_mem_tri
      have h4 := (M.T1 B.gw (fun h5 => h.nd (hX.tri_sub gX h5)) h3 h2).1
      rw [elk] at h4
      refine B.fl (h4 _ ?_)
      rw [t.tri_nx eA]
      exact Reg.pv_mem_tri
    · exact h1.1
    · -- not reflex at `u₁`, which is convex
      exfalso
      have h2 := M.mark_tot hX wX (by rw [elk]; exact hX.2 _ B.eX) h1.2.1
      have h3 : S.org (S.lk (S.nx e)) = S.org (S.frt c) := by
        rw [t.org_lk B.l1, B.ef]
        rfl
      rw [h3] at h2
      linarith

/-! ### The cases -/

/-- **Lemma 9.6(C)**: if the pair is flippable and `a₁` is convex, the link `q a₁` is reflex at
`q`. The proof flips `z₁ a₁` and uses Lemma 4.7(a) for the new complex -/
theorem MinS.beta_mark (f : S.FFlag d c) (ha : (S.res X).tot (S.org c) < 1) :
    S.Mk (S.pv (S.nb c)) := by
  have t := M.glued
  have hX := h.ts M
  obtain ⟨ln, o, hP⟩ := M.ok
  obtain ⟨e, g, B⟩ := h.beside M hi hc hb (Or.inl f)
  have hcA := f.wt.1.1.1
  have eA := hX.1 B.eX
  have pX : S.pv c ∈ X := hX.pv_mem hc
  have l0 : S.Link (S.pv (S.nb c)) := B.jn _ Reg.pv_mem_tri
  have H := f.wt.six M
  have M' := f.min M
  obtain ⟨w1, w2, _, _⟩ := f.wt' M
  obtain ⟨o1, o2⟩ := f.wt.over_out M B.jn
  rw [B.le] at o1 o2
  have o2' : e ∉ S.tri (S.lk (S.pv c)) := o2
  have o3 : e ∉ S.tri (S.pv c) := by
    rw [t.tri_pv hcA]
    exact o1
  have n1 : S.nx e ∉ S.tri (S.pv c) := t.nx_not_mem_tri (t.pvA hcA) eA o3
  have n2 : S.nx e ∉ S.tri (S.lk (S.pv c)) := t.nx_not_mem_tri f.wt.2.2.2.1 eA o2'
  obtain ⟨q1, q2, _⟩ := ne_of_not_mem_tri o3
  obtain ⟨q3, _, _⟩ := ne_of_not_mem_tri o2'
  have k1 : (S.flip r (S.pv c)).nx e = S.nx e := flip_nx_out o3 o2'
  have k2 : (S.flip r (S.pv c)).ang (S.nx e) = S.ang (S.nx e) := flip_ang_out n1 n2
  have k3 : (S.flip r (S.pv c)).org e = S.org e := flip_org_out q1 q3
  have k4 : (S.flip r (S.pv c)).ang (S.pv (S.nb c)) = S.ang (S.pv (S.nb c)) -
      (1 - (S.ang (S.pv c) + S.ang (S.nx (S.nb c))) - S.gz r (S.pv c)) := flip_ang_e (r := r) H
  have k5 : 0 < 1 - (S.ang (S.pv c) + S.ang (S.nx (S.nb c))) - S.gz r (S.pv c) :=
    (flip_gz (r := r) t H f.fl hP.pos hP.sum1).2.2.1
  have k6 : (S.flip r (S.pv c)).tri e = S.tri e := flip_tri_out t H eA o3 o2'
  have hX' : (S.flip r (S.pv c)).TSet X := flip_tset hX pX B.nbX
  have ht := M.flip_tot_res hX pX B.nbX f.wt.2.2 (S.org c)
  obtain ⟨ln', o', hP'⟩ := M'.ok
  have l0' : (S.flip r (S.pv c)).Link (S.pv (S.nb c)) := l0
  rcases mk_cases hP' l0' with h1 | h1 | h1
  · -- flippable: then `E₁` would be a junction, by `Min.T1` for the new complex
    exfalso
    have h2 : S.pv (S.nb c) ∈ (S.flip r (S.pv c)).tri c := by
      rw [← w2]
      exact Reg.pv_mem_tri
    have h3 := (M'.T1 w1 (fun h5 => h.nd (hX'.tri_sub hc h5)) h2 h1.1).1
    have h4 : (S.flip r (S.pv c)).Jn (S.lk (S.pv (S.nb c))) := h3
    rw [B.le] at h4
    refine B.fl (h4 (S.pv e) ?_)
    rw [k6]
    exact Reg.pv_mem_tri
  · -- reflex at `q` in the new complex, where the triangle has a smaller angle than in `S`
    have h2 : 1 ≤ (S.flip r (S.pv c)).ang (S.pv (S.nb c)) +
        (S.flip r (S.pv c)).ang ((S.flip r (S.pv c)).nx (S.lk (S.pv (S.nb c)))) := h1.1.2
    rw [B.le, k1, k2, k4] at h2
    refine ⟨l0, ?_⟩
    rw [B.le]
    linarith
  · -- not reflex at `a₁`, which is convex before and after the flip
    exfalso
    have h2 : (S.flip r (S.pv c)).Mk (S.lk (S.pv (S.nb c))) := h1.2.1
    rw [B.le] at h2
    have h3 : (S.flip r (S.pv c)).lk e ∈ X := by
      change S.lk e ∈ X
      rw [B.el]
      exact hX.pv_mem B.nbX
    have h4 := M'.mark_tot hX' B.eX h3 h2
    rw [k3, B.oe, ht] at h4
    linarith

/-- **Lemma 9.6(D)**, a flippable pair with `a₁` convex and `q ≠ p`: `X` is rigid with `a₁` and
`u₁` -/
theorem MinS.beta_flip (f : S.FFlag d c) (ha : (S.res X).tot (S.org c) < 1)
    (hq : S.target c ≠ p) : S.IsRigid X p := by
  have t := M.glued
  have hX := h.ts M
  obtain ⟨e, g, B⟩ := h.beside M hi hc hb (Or.inl f)
  have m := h.beta_mark M hi hc hb f ha
  have l1 : S.pv (S.nb c) ∈ X := hX.pv_mem B.nbX
  have l2 : S.lk (S.pv (S.nb c)) ∈ X := by
    rw [B.le]
    exact B.eX
  have w1 : ¬ S.HasWT (S.pv (S.nb c)) :=
    (Jn.of_tri t (hX.1 B.nbX) B.jn Reg.pv_mem_tri).not_hasWT
  have w2 : ¬ S.HasWT (S.lk (S.pv (S.nb c))) := by
    rw [B.le]
    exact B.nw _ Reg.mem_tri_self
  obtain ⟨K, Z, m1, wX⟩ := h.beta_core M hi hc hb (Or.inl f) hq B m l1 l2 rfl w1 w2
  refine ⟨S.org c, S.org (S.frt c), h.rigid_of M hi K fun u hu n1 n2 => ?_⟩
  by_cases e3 : S.org u = S.target c
  · -- if `q` is `x` or `y`: `q a₁` and `q u₁` are reflex there
    refine h.gate_of_two M hu m l1 l2 e3.symm m1 (hX.2 _ B.eX) wX (B.oq.trans e3.symm) ?_
    intro e4
    refine w2 ?_
    rw [e4]
    exact B.wh
  · exact h.gate_of_net_zero M hi hu (Z _ (mem_nms.2 ⟨u, hu.1, rfl⟩) hu.2.2 n1 n2 e3)

/-- **Lemma 9.6(D)**, a counted reflex pair with `a₁` convex and `q ≠ p`: this is impossible -/
theorem MinS.beta_doubled (f : S.DFlag d c) (hn : S.HasWT (S.ob c))
    (_ha : (S.res X).tot (S.org c) < 1) (hq : S.target c ≠ p) : False := by
  have t := M.glued
  have hX := h.ts M
  obtain ⟨e, g, B⟩ := h.beside M hi hc hb (Or.inr f)
  have hbA := hX.1 B.nbX
  have eA := hX.1 B.eX
  have ll : S.Link (S.nx (S.nb c)) := f.jn _ Reg.nx_mem_tri
  have l1 : S.lk (S.nx (S.nb c)) ∈ X := h.behind_in M f.wt f.jn hc B.nbX hq
  have elk : S.lk (S.lk (S.nx (S.nb c))) = S.nx (S.nb c) := t.lk2 _ ll.1
  have l2 : S.lk (S.lk (S.nx (S.nb c))) ∈ X := by
    rw [elk]
    exact hX.2 _ B.nbX
  have j2 : S.Jn (S.lk (S.nx (S.nb c))) := M.behind (Or.inl f)
  have w2 : ¬ S.HasWT (S.lk (S.lk (S.nx (S.nb c)))) := by
    rw [elk]
    exact (Jn.of_tri t hbA f.jn Reg.nx_mem_tri).not_hasWT
  have ol : S.org (S.lk (S.nx (S.nb c))) = S.target c := t.org_lk ll
  have m : S.Mk (S.lk (S.nx (S.nb c))) := by
    rcases h.mk_or_idle M hi f hc B.nbX B.obX l1 with h1 | ⟨h1, h2⟩
    · exact h1
    · -- the only exception of `X` is the wall of `E₁`, so the third vertex of the triangle behind
      -- `z₁ q` is not an exceptional vertex
      exact ((h.free_unique M rfl hi).2.1 _ B.fX B.fw _ (hX.pv_mem l1) h2 h1).elim
  obtain ⟨-, -, m1, -⟩ :=
    h.beta_core M hi hc hb (Or.inr ⟨f, hn⟩) hq B m l1 l2 ol j2.not_hasWT w2
  have hne : S.lk (S.nx (S.nb c)) ≠ S.nx e := by
    intro e4
    refine w2 ?_
    rw [e4]
    exact B.wh
  rcases M.marks_two m m1 (ol.trans B.oq.symm) hne with e1 | e1
  · -- `q z₁` and `q u₁` have a common triangle: `g₁` would be the junction `J₂`
    have e2 : S.lk (S.nx e) = S.pv (S.lk (S.nx (S.nb c))) := by
      rw [e1]
      exact t.lk2 _ (t.pvA ll.2.1)
    have h1 := B.wh
    rw [e2] at h1
    exact (Jn.of_tri t ll.2.1 j2 Reg.pv_mem_tri).not_hasWT h1
  · -- or `E₁` would be `J₁`
    have e2 : S.nx (S.nb c) = S.pv (S.nx e) := by
      rw [← elk, e1]
      exact t.lk2 _ (t.pvA B.l1.1)
    rw [t.pv_nx eA] at e2
    have h1 := (f.wt.over_out M f.jn).2
    rw [B.le, ← e2] at h1
    exact h1 Reg.nx_mem_tri

/-- if `q = p`, only `a₁` and `u₁` can be convex besides `p` -/
theorem MinS.beta_conv_p (f : S.FFlag d c ∨ S.DFlag d c ∧ S.HasWT (S.ob c))
    (B : S.Beside X p c e g) (hq : S.target c = p) :
    ∀ v ∈ S.nms X, v ≠ p → (S.res X).tot v < 1 → v = S.org c ∨ v = S.org (S.frt c) :=
  h.beta_conv M hi hc hb f B (mem_nms.2 ⟨_, B.fX, rfl⟩) B.up B.na (h.beside_net M hi B hq)
    (Or.inl rfl) fun _ _ k _ => (k.not_free M (h.ts M) B.fX B.fw).1

/-- **Lemma 9.6(E)**, a flippable pair with `a₁` convex and `q = p`: this is impossible -/
theorem MinS.beta_flip_p (f : S.FFlag d c) (ha : (S.res X).tot (S.org c) < 1)
    (hq : S.target c = p) : False := by
  have hX := h.ts M
  obtain ⟨e, g, B⟩ := h.beside M hi hc hb (Or.inl f)
  obtain ⟨tp, _, _⟩ := h.all_conv M hi (h.beta_conv_p M hi hc hb (Or.inl f) B hq)
  have h1 : 1 ≤ (S.res X).tot (S.target c) :=
    M.mark_tot hX (hX.pv_mem B.nbX) (by rw [B.le]; exact B.eX) (h.beta_mark M hi hc hb f ha)
  rw [hq] at h1
  linarith

/-- **Lemma 9.6(E)**, a counted reflex pair with `a₁` convex and `q = p`. Then `X` is rigid
with `a₁` and `u₁`. The vertex `z₁` is the end other than `p` of the second link to the rest, and
two links
inside `X` are reflex there -/
theorem MinS.beta_doubled_p (f : S.DFlag d c) (hn : S.HasWT (S.ob c))
    (_ha : (S.res X).tot (S.org c) < 1) (hq : S.target c = p) : S.IsRigid X p := by
  classical
  have t := M.glued
  have hX := h.ts M
  obtain ⟨e, g, B⟩ := h.beside M hi hc hb (Or.inr f)
  have hcA := f.wt.1.1.1
  have hbA := hX.1 B.nbX
  have eA := hX.1 B.eX
  have K := h.beta_conv_p M hi hc hb (Or.inr ⟨f, hn⟩) B hq
  obtain ⟨tp, _, _⟩ := h.all_conv M hi K
  have ll : S.Link (S.nx (S.nb c)) := f.jn _ Reg.nx_mem_tri
  have elk : S.lk (S.lk (S.nx (S.nb c))) = S.nx (S.nb c) := t.lk2 _ ll.1
  -- `J₂` does not lie in `X`: otherwise `p z₁` would be reflex at `p`
  have hJ : S.lk (S.nx (S.nb c)) ∉ X := by
    intro l1
    rcases h.mk_or_idle M hi f hc B.nbX B.obX l1 with h1 | ⟨h1, h2⟩
    · have h3 := M.mark_tot hX l1 (by rw [elk]; exact hX.2 _ B.nbX) h1
      have h4 : S.org (S.lk (S.nx (S.nb c))) = p := (t.org_lk ll).trans hq
      rw [h4] at h3
      linarith
    · exact (h.free_unique M rfl hi).2.1 _ B.fX B.fw _ (hX.pv_mem l1) h2 h1
  have x1 : S.nx (S.nb c) ∈ S.exits X := Reg.mem_exits.2 ⟨hX.2 _ B.nbX, ll, hJ⟩
  have x2 : S.nx e ∈ S.exits X := h.beta_exit M B hq
  have hne : S.nx (S.nb c) ≠ S.nx e := by
    intro e1
    have e2 := t.nx_inj hbA eA e1
    have h1 := (f.wt.over_out M f.jn).2
    rw [B.le, ← e2] at h1
    exact h1 Reg.mem_tri_self
  have x3 : ({S.nx (S.nb c), S.nx e} : Finset D) = S.exits X := by
    refine eq_of_subset_of_card_le (insert_subset x1 (singleton_subset_iff.2 x2)) ?_
    rw [h.card_exits, card_pair hne]
  have x4 : ∀ y ∈ S.exits X, y = S.nx (S.nb c) ∨ y = S.nx e := by
    intro y hy
    rw [← x3, mem_insert, mem_singleton] at hy
    exact hy
  refine ⟨S.org c, S.org (S.frt c), h.rigid_of M hi K fun u hu n1 n2 => ?_⟩
  -- the end of the second link is `z₁`
  have hz : S.org u = S.org (S.pv c) := by
    obtain ⟨u1, u2, u3⟩ := hu
    have uA := hX.1 u1
    rcases u2 with u2 | u2
    · rcases x4 _ u2 with e1 | e1
      · rw [e1]
        exact f.wt.org_nx_nb M
      · exact (u3 (by rw [e1, B.oq, hq])).elim
    · rcases x4 _ u2 with e1 | e1
      · refine (u3 ?_).elim
        have e2 : u = S.nx (S.nx (S.nb c)) := by rw [← e1, t.nx_pv uA]
        rw [e2]
        exact hq
      · refine (n2 ?_).elim
        have e2 : u = S.nx (S.nx e) := by rw [← e1, t.nx_pv uA]
        rw [e2, B.ef]
        rfl
  have elo : S.lk (S.lk (S.nx c)) = S.nx c := t.lk2 _ f.wt.2.1.1
  refine h.gate_of_two M hu f.m1 (hX.pv_mem hc) B.nbX hz.symm f.m2 B.obX
    (by rw [elo]; exact hX.2 _ hc) ?_ ?_
  · rw [hz, t.org_lk f.wt.2.1]
    rfl
  · -- `z₁ a₁` and `z₁ b₁` have different ends
    intro e1
    refine (M.flag_names (Or.inr f)).2.2.2.2.2 ?_
    have e2 : S.dst (S.pv c) = S.org c := t.dst_pv hcA
    have e3 : S.dst (S.lk (S.nx c)) = S.dst c := t.dst_lk f.wt.2.1
    rw [← e2, e1, e3]

/-- **Lemma 9.6**: if the exception of `X` is a wall beside the junction of a critical pair in
`X`, then `X` is rigid -/
theorem MinS.rigid_beta (f : S.FFlag d c ∨ S.DFlag d c) : S.IsRigid X p := by
  rcases f with f | f
  · by_cases ha : (S.res X).tot (S.org c) < 1
    · by_cases hq : S.target c = p
      · exact (h.beta_flip_p M hi hc hb f ha hq).elim
      · exact h.beta_flip M hi hc hb f ha hq
    · by_cases hq : S.target c = p
      · exact (h.beta_flat_p M hi hc hb (Or.inl f) ha hq).elim
      · exact h.beta_flat M hi hc hb (Or.inl f) ha hq
  · by_cases hn : S.HasWT (S.ob c)
    · by_cases ha : (S.res X).tot (S.org c) < 1
      · by_cases hq : S.target c = p
        · exact h.beta_doubled_p M hi hc hb f hn ha hq
        · exact (h.beta_doubled M hi hc hb f hn ha hq).elim
      · by_cases hq : S.target c = p
        · exact (h.beta_flat_p M hi hc hb (Or.inr ⟨f, hn⟩) ha hq).elim
        · exact h.beta_flat M hi hc hb (Or.inr ⟨f, hn⟩) ha hq
    · exact h.beta_uncounted M hi hc hb f hn

end Beta

end Reg
end VertexGuards
