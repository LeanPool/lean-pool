/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.RigidGate

/-! # Rigid fragments: the exception is a wall, first part

The first half of the proof of Lemma 9.6. `X` contains a critical pair with target `q`, and the
only exception of `X` is the loaded wall `a₁u₁` beside its junction. This file shows that there is
no other
critical pair in `X` (`MinS.beta_only`), and that `a₁` has charge 1 and is neither `x` nor `y`
(`MinS.beta_a`). Then it treats the case that the pair is not counted (`MinS.beta_uncounted`) and
the case
that `a₁` is not convex (`MinS.beta_flat`, `MinS.beta_flat_p`). The other parts are in
`RigidBetaD`. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d c s s' u x y : D} {k : ℕ}
  {X : Finset D} {p v c₁ c₂ : V} {A : Finset V}

/-! ## 1. Tools: short fans, the charge at the end of a loaded wall, the triangles behind the
links to the
rest -/

omit [DecidableEq D] in
/-- one step in a fan: after a link the fan goes on -/
theorem Row.beta_next {z : V} {m : ℕ} {ρ : ℕ → D} (R : S.Row z m ρ) {i : ℕ} (hi : i < m) {w : D}
    (e : ρ i = w) (l : S.Link (S.pv w)) : i + 1 < m ∧ ρ (i + 1) = S.lk (S.pv w) := by
  classical
  have h5 : i + 1 < m := by
    by_contra hc
    have h6 : i = m - 1 := by omega
    have h7 : S.Wall (S.pv (ρ i)) := (R.wall_pv_iff hi).2 h6
    rw [e] at h7
    exact h7.2 l
  refine ⟨h5, ?_⟩
  rw [R.succ h5, e]

/-- the two darts that start at a vertex whose fan has two triangles; the first one is the wall
`a` -/
theorem Min.beta_fan2 (M : Min r S d k) {a : D} (w0 : S.Wall a)
    (w1 : S.Wall (S.pv (S.lk (S.pv a)))) (hx : x ∈ S.A) (e : S.org x = S.org a) :
    x = a ∨ x = S.lk (S.pv a) := by
  have h := M.glued
  obtain ⟨m, ρ, R⟩ := M.exists_row w0.1
  have l0 : S.Link (S.pv a) := (M.links_of_wall w0).2
  have r0 : ρ 0 = a := by
    obtain ⟨i, hi, ei⟩ := R.index w0.1 rfl
    have hw : S.Wall (ρ i) := by rw [ei]; exact w0
    have i0 : i = 0 := (R.wall_iff h hi).1 hw
    rw [← i0]
    exact ei
  obtain ⟨m1, r1⟩ := R.beta_next R.pos r0 l0
  have r1 : ρ 1 = S.lk (S.pv a) := r1
  have hw : S.Wall (S.pv (ρ 1)) := by rw [r1]; exact w1
  have m2 : 1 = m - 1 := (R.wall_pv_iff (by omega)).1 hw
  obtain ⟨j, hj, ej⟩ := R.index hx e
  have hj2 : j = 0 ∨ j = 1 := by omega
  rcases hj2 with e1 | e1
  · left
    rw [← ej, e1, r0]
  · right
    rw [← ej, e1, r1]

/-- the three darts that start at a vertex whose fan has three triangles -/
theorem Min.beta_fan3 (M : Min r S d k) {a : D} (w0 : S.Wall a)
    (l1 : S.Link (S.pv (S.lk (S.pv a)))) (w2 : S.Wall (S.pv (S.lk (S.pv (S.lk (S.pv a))))))
    (hx : x ∈ S.A) (e : S.org x = S.org a) :
    x = a ∨ x = S.lk (S.pv a) ∨ x = S.lk (S.pv (S.lk (S.pv a))) := by
  have h := M.glued
  obtain ⟨m, ρ, R⟩ := M.exists_row w0.1
  have l0 : S.Link (S.pv a) := (M.links_of_wall w0).2
  have r0 : ρ 0 = a := by
    obtain ⟨i, hi, ei⟩ := R.index w0.1 rfl
    have hw : S.Wall (ρ i) := by rw [ei]; exact w0
    have i0 : i = 0 := (R.wall_iff h hi).1 hw
    rw [← i0]
    exact ei
  obtain ⟨m1, r1⟩ := R.beta_next R.pos r0 l0
  have r1 : ρ 1 = S.lk (S.pv a) := r1
  have m1 : 1 < m := by omega
  obtain ⟨m2, r2⟩ := R.beta_next m1 r1 l1
  have r2 : ρ 2 = S.lk (S.pv (S.lk (S.pv a))) := r2
  have hw : S.Wall (S.pv (ρ 2)) := by rw [r2]; exact w2
  have m3 : 2 = m - 1 := (R.wall_pv_iff (by omega)).1 hw
  obtain ⟨j, hj, ej⟩ := R.index hx e
  have hj2 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj2 with e1 | e1 | e1
  · left
    rw [← ej, e1, r0]
  · right
    left
    rw [← ej, e1, r1]
  · right
    right
    rw [← ej, e1, r2]

/-- a loaded triangle is not plain -/
theorem Glued.beta_no_wt (h : S.Glued) (hx : x ∈ S.A) (hy : y ∈ S.tri x) (hw : 0 < S.dm y) :
    ¬ S.HasWT x := by
  rintro ⟨w, h1, h2⟩
  have h3 : S.tri w = S.tri x := h.tri_eq hx h1
  have h4 : S.dm y = 0 := h2.dm h (by rw [h3]; exact hy)
  omega

/-- a junction is not plain -/
theorem Glued.beta_jn_wt (h : S.Glued) (hx : x ∈ S.A) (hj : S.Jn x) (hy : y ∈ S.tri x) :
    ¬ S.HasWT y := by
  rintro ⟨w, h1, h2⟩
  rw [h.tri_eq hx hy] at h1
  exact h2.1.1.2 (hj w h1)

/-- **The charge at the end of a loaded wall** of `X` is 1, if no link inside `X` that is a side
of a plain
triangle is reflex there -/
theorem MinS.beta_net {j : ℕ} (M : Min r S d k) (h : MinS r S d X p j) {q : D} (hq : q ∈ X)
    (hw : 0 < S.dm q) (hv : S.org q = v ∨ S.dst q = v)
    (hU : ∀ s ∈ X, S.lk s ∈ X → S.Mk s → S.org s = v → ¬ S.HasWT s ∧ ¬ S.HasWT (S.lk s)) :
    S.net X v = 1 := by
  have hg := M.glued
  have hX := h.ts M
  have hqA : q ∈ S.A := hX.1 hq
  have hvX : ∃ w ∈ X, S.org w = v := by
    rcases hv with e | e
    · exact ⟨q, hq, e⟩
    · exact ⟨S.nx q, hX.2 q hq, e⟩
  have hp : v ≠ p := by
    intro e
    have h0 : S.dm q = 0 := h.bare M q hqA (by rw [← e]; exact hv)
    omega
  have h1 : (S.res X).cop v = 1 := h.cop_one M hvX hp
  have h2 : S.E X v = 1 := by
    have h0 := M.E_eq hX hq hw
    rcases hv with e | e
    · rw [← e]
      exact h0.1
    · rw [← e]
      exact h0.2
  have h3 : S.U X v = 0 := by
    classical
    rw [M.U_eq hX]
    refine Finset.sum_eq_zero fun s hs => ?_
    obtain ⟨a1, a2, a3, a4⟩ := Finset.mem_filter.1 hs
    obtain ⟨b1, b2⟩ := hU s a1 a2 a3 a4
    rw [ite_eq_right b1, ite_eq_right b2]
    rfl
  have h4 : S.v0 v = 0 := by
    by_contra hc
    have h0 : S.dm q = 0 := M.bare (z := v) (by omega) q hqA hv
    omega
  have key : ∀ c, S.Dou X c → S.apex c = v → False := by
    intro c hc e
    have h5 : S.WT c := hc.1
    have hcA : c ∈ S.A := h5.1.1.1
    have h6 : 1 ≤ S.v0 (S.org (S.pv c)) :=
      v0_pos (hg.pvA hcA) (by rw [hg.nx_pv hcA]; exact h5.1)
    have h7 : S.org (S.pv c) = v := e
    rw [h7] at h6
    omega
  have h5 : S.Db X v = 0 := by
    classical
    unfold Db
    exact Nat.add_eq_zero_iff.2
      ⟨Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c _ k => key c k.1 k.2.1),
        Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c _ k => key c k.1 k.2.1)⟩
  unfold net
  rw [h1, h2, h3, h5]
  norm_num

/-- the triangle behind a link that leads out of a fragment is not loaded, if the fragment is not
a Z -/
theorem Side.beta_behind {κ : Gate D} {e q : D} (M : Min r S d k) (H : S.Side d X x y κ)
    (hj : κ.jins = 0) (he : e ∈ S.exits X) (hq : q ∈ S.tri (S.lk e)) : S.dm q = 0 := by
  have h := M.glued
  rw [H.ex, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with e1 | e1
  · rw [e1] at hq
    have hA : S.lk x ∈ S.A := H.x_mem.2.1.2.1
    have h1 : S.WT (S.pv (S.lk x)) := H.gx
    exact h1.dm h (by rw [h.tri_pv hA]; exact hq)
  · rw [e1] at hq
    have hA : S.lk y ∈ S.A := H.y_mem.2.1.2.1
    have h1 := H.gy
    cases κ with
    | wall =>
      have h2 : S.WT (S.nx (S.lk y)) := h1
      exact h2.dm h (by rw [h.tri_nx hA]; exact hq)
    | jout c' =>
      obtain ⟨f, _, hy⟩ : S.DFlag d c' ∧ c' ∉ X ∧ y = S.lk (S.pv (S.nb c')) := h1
      have hb : S.nb c' ∈ S.A := f.wt.nbA
      have h2 : S.lk y = S.pv (S.nb c') := by rw [hy, h.lk2 _ (h.pvA hb)]
      rw [h2, h.tri_pv hb] at hq
      have h3 : S.Link q := f.jn q hq
      by_contra h4
      exact h.dmW q h3.1 (Nat.pos_of_ne_zero h4) h3
    | jin c' =>
      rw [Gate.jins_jin] at hj
      omega

/-- the same for a smallest fragment in either orientation -/
theorem MinS.beta_behind {e q : D} (M : Min r S d k) (h : MinS r S d X p 0)
    (he : e ∈ S.exits X) (hq : q ∈ S.tri (S.lk e)) : S.dm q = 0 := by
  rcases h with ⟨x, y, κ, h, -, hj⟩ | ⟨x, y, κ, h, -, hj⟩
  · exact h.side.beta_behind M hj he hq
  · have hg := M.glued
    have hlA : S.lk e ∈ S.A := (mem_exits.1 he).2.1.2.1
    have h1 : S.mir.dm q = 0 :=
      h.side.beta_behind M.mir hj (by rw [mir_exits]; exact he)
        (by rw [mir_lk, mir_tri hg hlA]; exact hq)
    exact h1

/-! ## 2. The loaded triangle beside `J` determines the critical pair -/

/-- the wall of the loaded triangle `E₁` ends at `a₁` -/
theorem WT.beta_dst_frt (M : Min r S d k) (hw : S.WT c) (hj : S.Jn (S.nb c)) :
    S.dst (S.frt c) = S.org c := by
  have hg := M.glued
  have l1 : S.Link (S.pv (S.nb c)) := hj _ pv_mem_tri
  change S.dst (S.pv (S.lk (S.pv (S.nb c)))) = _
  rw [hg.dst_pv l1.2.1, hg.org_lk l1]
  exact hw.dst_pv_nb M

/-- two critical pairs with the same triangle `E₁` are equal -/
theorem Min.beta_same {c' : D} (M : Min r S d k) (hc : S.WT c) (hj : S.Jn (S.nb c))
    (hc' : S.WT c') (hj' : S.Jn (S.nb c')) (e : S.frt c' = S.frt c) : c' = c := by
  have h := M.glued
  have b1 : S.nb c ∈ S.A := hc.nbA
  have b2 : S.nb c' ∈ S.A := hc'.nbA
  have l1 : S.Link (S.pv (S.nb c)) := hj _ pv_mem_tri
  have l2 : S.Link (S.pv (S.nb c')) := hj' _ pv_mem_tri
  have a1 : S.nx (S.frt c) = S.lk (S.pv (S.nb c)) := h.nx_pv l1.2.1
  have a2 : S.nx (S.frt c') = S.lk (S.pv (S.nb c')) := h.nx_pv l2.2.1
  have e1 : S.lk (S.pv (S.nb c')) = S.lk (S.pv (S.nb c)) := by rw [← a1, ← a2, e]
  have e2 : S.pv (S.nb c') = S.pv (S.nb c) := h.lk_inj l2.1 l1.1 e1
  have e3 : S.nx (S.pv (S.nb c')) = S.nx (S.pv (S.nb c)) := congrArg S.nx e2
  rw [h.nx_pv b2, h.nx_pv b1] at e3
  have e4 : S.pv c' = S.pv c := h.lk_inj hc'.2.2.1 hc.2.2.1 e3
  have e5 : S.nx (S.pv c') = S.nx (S.pv c) := congrArg S.nx e4
  rwa [h.nx_pv hc'.1.1.1, h.nx_pv hc.1.1.1] at e5

/-- the triangle `E₁` cannot belong to two pairs of different orientations: the neighbor of `E₁`
over `q u₁`
is plain for the first one and a junction for the second one -/
theorem Min.beta_mirror {c' : D} (M : Min r S d k) (hj : S.Jn (S.nb c)) (hb : S.FrontBeside c)
    (hc' : S.mir.WT c') (hj' : S.mir.Jn (S.mir.nb c')) (e : S.mir.frt c' = S.frt c) : False := by
  have h := M.glued
  have hcA : c' ∈ S.A := hc'.1.1.1
  have hwS : S.WT c' := (mir_wt h hcA).1 hc'
  have oA : S.ob c' ∈ S.A := hwS.2.1.2.1
  have jo : S.Jn (S.ob c') := by
    rw [mir_nb h hcA] at hj'
    exact (mir_jn h oA).1 hj'
  have l2 : S.Link (S.nx (S.ob c')) := jo _ nx_mem_tri
  have l1 : S.Link (S.pv (S.nb c)) := hj _ pv_mem_tri
  have e1 : S.mir.frt c' = S.nx (S.lk (S.nx (S.ob c'))) := by
    change S.mir.pv (S.mir.lk (S.mir.pv (S.mir.nb c'))) = _
    rw [mir_nb h hcA, mir_pv h oA, mir_lk, mir_pv h l2.2.1]
  have a1 : S.pv (S.frt c) = S.nx (S.lk (S.pv (S.nb c))) := h.pv_pv l1.2.1
  have e2 : S.nx (S.lk (S.pv (S.nb c))) = S.lk (S.nx (S.ob c')) := by
    rw [← a1, ← e, e1, h.pv_nx l2.2.1]
  have h2 : S.WT (S.pv (S.lk (S.nx (S.lk (S.pv (S.nb c)))))) := hb.2
  rw [e2, h.lk2 _ l2.1, h.pv_nx oA] at h2
  exact h2.1.1.2 (jo _ mem_tri_self)

/-- if `X` has an exceptional wall, then for every critical pair in `X` the triangle `E₁` beside
`J` is
loaded, and the next one is plain with the target as its apex; this is the second case of
Lemma 6.7 -/
theorem MinS.beta_beside {c' q : D} (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p)
    (hq : q ∈ X) (hw : S.FreeWish q) (hc' : c' ∈ X) (f : S.FFlag d c' ∨ S.DFlag d c') :
    S.FrontBeside c' := by
  have hJ : S.nb c' ∈ X := (h.inner_nb M hi hc' (M.flag_jn f).1).1
  rcases (h.flag_inside M rfl f hc' hJ).2 with k1 | k1
  · exfalso
    by_cases e : S.target c' = p
    · have h1 := h.p_v0 M
      have h2 : S.v0 (S.target c') = 0 := k1.1
      rw [e] at h2
      omega
    · exact (h.free_unique M rfl hi).2.1 q hq hw (S.pv (S.nb c')) ((h.ts M).pv_mem hJ) e k1
  · exact k1

/-- for a function that is not negative, two values and the sum over a set `B` are together at
most the whole
sum -/
theorem beta_sum3 {W : Type} {t B : Finset W} {g : W → ℤ} (h0 : ∀ u, 0 ≤ g u)
    {a b : W} (ha : a ∈ t) (hb : b ∈ t) (hab : a ≠ b) (hB : B ⊆ t) (h1 : a ∉ B) (h2 : b ∉ B) :
    g a + g b + ∑ u ∈ B, g u ≤ ∑ u ∈ t, g u := by
  classical
  have h3 : insert a (insert b B) ⊆ t :=
    Finset.insert_subset_iff.2 ⟨ha, Finset.insert_subset_iff.2 ⟨hb, hB⟩⟩
  have h4 : ∑ u ∈ insert a (insert b B), g u ≤ ∑ u ∈ t, g u :=
    Finset.sum_le_sum_of_subset_of_nonneg h3 fun u _ _ => h0 u
  have h5 : a ∉ insert b B := fun k => (Finset.mem_insert.1 k).elim hab h1
  rw [Finset.sum_insert h5, Finset.sum_insert h2] at h4
  linarith

/-! ## 3. The exception is a wall beside the junction of a critical pair

The hypothesis is `hb : S.FrontBeside c`. In the letters of Lemma 9.6, `z₁ = apex c`,
`a₁ = org c`, `b₁ = dst c`, `q = target c`, `u₁ = org (frt c)`, and `frt c` is the loaded wall of
`E₁`. -/

section Beta
variable (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p) (hc : c ∈ X)
  (hb : S.FrontBeside c)
include M h hi hc hb

/-- the triangle `E₁` lies in `X`, and its loaded wall is exceptional -/
theorem MinS.beta_front (f : S.FFlag d c ∨ S.DFlag d c) : S.frt c ∈ X ∧ S.FreeWish (S.frt c) := by
  have hg := M.glued
  have hX := h.ts M
  obtain ⟨hw, hj, _, _⟩ := M.flag_jn f
  have hbX : S.nb c ∈ X := (h.inner_nb M hi hc hw).1
  have hbA : S.nb c ∈ S.A := hX.1 hbX
  have l1 : S.Link (S.pv (S.nb c)) := hj _ pv_mem_tri
  have h1 : 0 < S.dm (S.frt c) := hb.1
  have h2 : S.lk (S.pv (S.nb c)) ∈ X := by
    by_contra h3
    have h4 : S.pv (S.nb c) ∈ S.exits X := mem_exits.2 ⟨hX.pv_mem hbX, l1, h3⟩
    have h5 : S.dm (S.frt c) = 0 := h.beta_behind M h4 pv_mem_tri
    omega
  refine ⟨hX.pv_mem h2, h1, fun h3 => ?_⟩
  have h4 : S.WT (S.nx (S.lk (S.nx (S.frt c)))) := h3.2.1
  have e1 : S.nx (S.frt c) = S.lk (S.pv (S.nb c)) := hg.nx_pv (hX.1 h2)
  rw [e1, hg.lk2 _ (hg.pvA hbA), hg.nx_pv hbA] at h4
  exact h4.1.1.2 (hj _ mem_tri_self)

/-- **There is only one critical pair in `X`**: the exceptional wall determines `E₁`, `q`, `J₁`,
and `t₁` -/
theorem MinS.beta_only (f : S.FFlag d c ∨ S.DFlag d c) : S.OnlyFlag d X c := by
  have hg := M.glued
  have hX := h.ts M
  obtain ⟨hw, hj, _, _⟩ := M.flag_jn f
  obtain ⟨q1, q2⟩ := h.beta_front M hi hc hb f
  have h' : MinS r.mir S.mir d X p 0 := mir_minS.2 h
  have hi' : S.mir.Inn X p := (mir_inn hg hX).2 hi
  refine ⟨fun c' hc' f' => ?_, fun c' hc' => ?_⟩
  · have k1 : S.FrontBeside c' := h.beta_beside M hi q1 q2 hc' f'
    obtain ⟨g1, g2⟩ := h.beta_front M hi hc' k1 f'
    have e : S.frt c' = S.frt c := (h.free_unique M rfl hi).1 _ g1 _ q1 g2 q2
    obtain ⟨hw', hj', _, _⟩ := M.flag_jn f'
    exact M.beta_same hw hj hw' hj' e
  · have key : ¬ (S.mir.FFlag d c' ∨ S.mir.DFlag d c') := by
      intro f'
      have q3 : S.mir.FreeWish (S.frt c) := (mir_freeWish M (hX.1 q1)).2 q2
      have k1 : S.mir.FrontBeside c' := h'.beta_beside M.mir hi' q1 q3 hc' f'
      obtain ⟨g1, g2⟩ := h'.beta_front M.mir hi' hc' k1 f'
      have g3 : S.FreeWish (S.mir.frt c') := (mir_freeWish M (hX.1 g1)).1 g2
      have e : S.mir.frt c' = S.frt c := (h.free_unique M rfl hi).1 _ g1 _ q1 g3 q2
      obtain ⟨hw', hj', _, _⟩ := M.mir.flag_jn f'
      exact M.beta_mirror hj hb hw' hj' e
    exact ⟨fun k1 => key (Or.inl k1), fun k1 => key (Or.inr k1)⟩

/-- the three darts that start at `a₁`: they belong to `t₁`, `J₁`, and `E₁` -/
theorem MinS.beta_fan (f : S.FFlag d c ∨ S.DFlag d c) :
    S.lk (S.pv (S.nb c)) ∈ X ∧ ∀ x ∈ S.A, S.org x = S.org c →
      x = c ∨ x = S.nb c ∨ x = S.lk (S.pv (S.nb c)) := by
  have hg := M.glued
  have hX := h.ts M
  obtain ⟨hw, hj, _, _⟩ := M.flag_jn f
  obtain ⟨q1, q2⟩ := h.beta_front M hi hc hb f
  have l1 : S.Link (S.pv (S.nb c)) := hj _ pv_mem_tri
  have wf : S.Wall (S.frt c) := ⟨hX.1 q1, hg.dmW _ (hX.1 q1) q2.1⟩
  have e1 : S.nx (S.frt c) = S.lk (S.pv (S.nb c)) := hg.nx_pv l1.2.1
  refine ⟨?_, fun x hx e => M.beta_fan3 hw.1.1 l1 wf hx e⟩
  rw [← e1]
  exact hX.2 _ q1

/-- **The vertex `a₁`** has charge 1; it is not `p`, and it is neither `x` nor `y` -/
theorem MinS.beta_a (f : S.FFlag d c ∨ S.DFlag d c) :
    S.net X (S.org c) = 1 ∧ S.org c ≠ p ∧ ∀ u, S.GateD X p u → S.org u ≠ S.org c := by
  have hg := M.glued
  have hX := h.ts M
  obtain ⟨hw, hj, _, _⟩ := M.flag_jn f
  obtain ⟨q1, q2⟩ := h.beta_front M hi hc hb f
  obtain ⟨e0X, fan⟩ := h.beta_fan M hi hc hb f
  have hbX : S.nb c ∈ X := (h.inner_nb M hi hc hw).1
  have hbA : S.nb c ∈ S.A := hX.1 hbX
  have l1 : S.Link (S.pv (S.nb c)) := hj _ pv_mem_tri
  have wf : S.Wall (S.frt c) := ⟨hX.1 q1, hg.dmW _ (hX.1 q1) q2.1⟩
  refine ⟨?_, (hi c hc hw.1.1).1, ?_⟩
  · refine h.beta_net M q1 q2.1 (Or.inr (hw.beta_dst_frt M hj)) ?_
    intro s hs hl hm e
    rcases fan s (hX.1 hs) e with e1 | e1 | e1
    · rw [e1] at hm
      exact absurd hm.1 hw.1.1.2
    · exfalso
      rw [e1] at hm
      rcases f with f | f
      · exact f.fl.2.2 hm
      · obtain ⟨ln, o, hP⟩ := M.ok
        rcases mk_cases hP hw.2.2 with k1 | k1 | k1
        · exact k1.2.1 f.m1
        · exact k1.2.1 hm
        · exact k1.1 f.m1
    · rw [e1]
      constructor
      · exact hg.beta_no_wt l1.2.1 (y := S.frt c) pv_mem_tri q2.1
      · rw [hg.lk2 _ l1.1]
        exact hg.beta_jn_wt hbA hj pv_mem_tri
  · intro u hu e
    obtain ⟨u1, u2, u3⟩ := hu
    have no : ∀ s, S.lk s ∈ X → s ∉ S.exits X := fun s hs k1 => (mem_exits.1 k1).2.2 hs
    rcases fan u (hX.1 u1) e with e1 | e1 | e1
    · rw [e1] at u2
      rcases u2 with u2 | u2
      · exact hw.1.1.2 (mem_exits.1 u2).2.1
      · exact no _ hbX u2
    · rw [e1] at u2
      rcases u2 with u2 | u2
      · refine no _ ?_ u2
        rw [hw.lk_nb hg]
        exact hX.pv_mem hc
      · exact no _ e0X u2
    · rw [e1] at u2
      rcases u2 with u2 | u2
      · refine no _ ?_ u2
        rw [hg.lk2 _ l1.1]
        exact hX.pv_mem hbX
      · exact wf.2 (mem_exits.1 u2).2.1

/-- if the pair is flippable or counted, φ(X) + r(X) = 1, and case (iii) of Lemma 7.4 does not
occur -/
theorem MinS.beta_sum (f : S.FFlag d c ∨ S.DFlag d c ∧ S.HasWT (S.ob c)) :
    S.phi X + S.DD X = 1 ∧ ∀ v, ¬ S.Unc d X v ∧ ¬ S.mir.Unc d X v := by
  classical
  have hg := M.glued
  have hX := h.ts M
  have f' : S.FFlag d c ∨ S.DFlag d c := f.imp id fun k1 => k1.1
  obtain ⟨o1, o2⟩ := h.beta_only M hi hc hb f'
  have hw : S.WT c := (M.flag_jn f').1
  obtain ⟨n1, n2⟩ := h.inner_nb M hi hc hw
  have no : S.FFlag d c → S.DFlag d c → False := fun k1 k2 => k1.fl.2.1 k2.m1
  have e2 : S.mir.cntF d X = ∅ :=
    Finset.filter_eq_empty_iff.2 fun c' hc' k1 => (o2 c' hc').1 k1.1
  have e4 : S.mir.cntD d X = ∅ :=
    Finset.filter_eq_empty_iff.2 fun c' hc' k1 => (o2 c' hc').2 k1.1
  constructor
  · rw [M.phi_eq hX h.nd, M.DD_eq hX h.nd, e2, e4]
    rcases f with f | ⟨f, hn⟩
    · have e1 : S.cntF d X = {c} := by
        ext c'
        unfold cntF
        rw [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨k1, k2, _⟩
          exact o1 c' k1 (Or.inl k2)
        · intro e
          rw [e]
          exact ⟨hc, f, n1⟩
      have e3 : S.cntD d X = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun c' hc' k1 => no f ?_
        have e := o1 c' hc' (Or.inr k1.1)
        rw [← e]
        exact k1.1
      rw [e1, e3, Finset.card_singleton, Finset.card_empty]
    · have e1 : S.cntD d X = {c} := by
        ext c'
        unfold cntD
        rw [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨k1, k2, _⟩
          exact o1 c' k1 (Or.inr k2)
        · intro e
          rw [e]
          exact ⟨hc, f, n1, n2, hn⟩
      have e3 : S.cntF d X = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun c' hc' k1 => no ?_ f
        have e := o1 c' hc' (Or.inl k1.1)
        rw [← e]
        exact k1.1
      rw [e1, e3, Finset.card_singleton, Finset.card_empty]
  · intro v
    constructor
    · rintro ⟨c', h1, h2, h3, h4, h5, _⟩
      have e : c' = c := o1 c' h1 (Or.inr h2)
      rw [e] at h2 h5
      rcases f with f | ⟨f, hn⟩
      · exact no f h2
      · exact hg.beta_no_wt (hX.1 n2) nx_mem_tri h5 hn
    · rintro ⟨c', h1, h2, _⟩
      exact (o2 c' h1).2 h2

/-- **Lemma 9.6(A)**: a reflex pair that is not counted. Then `X` is rigid with `a₁` and
`b₁` -/
theorem MinS.beta_uncounted (f : S.DFlag d c) (hn : ¬ S.HasWT (S.ob c)) : S.IsRigid X p := by
  classical
  have hg := M.glued
  have hX := h.ts M
  have f' : S.FFlag d c ∨ S.DFlag d c := Or.inr f
  obtain ⟨o1, o2⟩ := h.beta_only M hi hc hb f'
  obtain ⟨a1, a2, a3⟩ := h.beta_a M hi hc hb f'
  have hw : S.WT c := f.wt
  have hcA : c ∈ S.A := hw.1.1.1
  obtain ⟨n1, n2⟩ := h.inner_nb M hi hc hw
  have oA : S.ob c ∈ S.A := hX.1 n2
  have no : ¬ S.FFlag d c := fun k1 => k1.fl.2.1 f.m1
  -- the sum of the charges is 2
  have e1 : S.cntF d X = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun c' hc' k1 => no ?_
    have e := o1 c' hc' (Or.inl k1.1)
    rw [← e]
    exact k1.1
  have e2 : S.mir.cntF d X = ∅ :=
    Finset.filter_eq_empty_iff.2 fun c' hc' k1 => (o2 c' hc').1 k1.1
  have e3 : S.cntD d X = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun c' hc' k1 => hn ?_
    have e := o1 c' hc' (Or.inr k1.1)
    rw [← e]
    exact k1.2.2.2
  have e4 : S.mir.cntD d X = ∅ :=
    Finset.filter_eq_empty_iff.2 fun c' hc' k1 => (o2 c' hc').2 k1.1
  have p0 : S.phi X = 0 := by
    rw [M.phi_eq hX h.nd, e1, e2]
    rfl
  have d0 : S.DD X = 0 := by
    rw [M.DD_eq hX h.nd, e3, e4]
    rfl
  have s0 : ∑ v ∈ (S.nms X).erase p, S.net X v = 2 := by
    rw [h.sum_rest M hi, p0, d0]
    norm_num
  -- `t₁'` is loaded, and its loaded wall starts at `b₁`
  have nj : ¬ S.Jn (S.ob c) := fun k1 => f.free ⟨k1, fun k2 => h.nd (hX.tri_sub n2 k2)⟩
  obtain ⟨w, w1, w2⟩ := not_jn.1 nj
  have wA : w ∈ S.A := hg.tri_sub oA w1
  have ww : S.Wall w := ⟨wA, w2⟩
  have w3 : 0 < S.dm w := by
    by_contra h0
    have h0' : S.dm w = 0 := by omega
    exact hn ⟨w, w1, M.wt ⟨ww, h0'⟩⟩
  have lo : S.Link (S.ob c) := hw.2.1.symm hg
  have hz : w = S.nx (S.ob c) := by
    rcases mem_tri.1 w1 with e | e | e
    · rw [e] at w2
      exact absurd lo w2
    · exact e
    · exfalso
      have h5 : S.dst w = S.org (S.pv c) := by
        rw [e, hg.dst_pv oA]
        exact hg.org_lk hw.2.1
      have h6 : 1 ≤ S.v0 (S.org (S.pv c)) :=
        v0_pos (hg.pvA hcA) (by rw [hg.nx_pv hcA]; exact hw.1)
      have h7 : S.dm w = 0 := M.bare h6 w wA (Or.inr h5)
      omega
  have wX : w ∈ X := by
    rw [hz]
    exact hX.2 _ n2
  have wo : S.org w = S.dst c := by
    rw [hz]
    exact hg.dst_lk hw.2.1
  have wp : S.pv w = S.ob c := by rw [hz, hg.pv_nx oA]
  have wl : S.lk (S.pv w) = S.nx c := by
    rw [wp]
    exact hg.lk2 _ hw.2.1.1
  have fan : ∀ x ∈ S.A, S.org x = S.org w → x = w ∨ x = S.nx c := by
    intro x hx e
    have h1 : S.Wall (S.pv (S.lk (S.pv w))) := by
      rw [wl, hg.pv_nx hcA]
      exact hw.1.1
    have h2 := M.beta_fan2 ww h1 hx e
    rw [wl] at h2
    exact h2
  have b1 : S.net X (S.dst c) = 1 := by
    refine h.beta_net M wX w3 (Or.inl wo) ?_
    intro s hs hl hm e
    exfalso
    rcases fan s (hX.1 hs) (e.trans wo.symm) with e5 | e5
    · rw [e5] at hm
      exact w2 hm.1
    · rw [e5] at hm
      obtain ⟨ln, o, hP⟩ := M.ok
      rcases mk_cases hP hw.2.1 with k1 | k1 | k1
      · exact k1.2.1 hm
      · exact k1.2.1 f.m2
      · exact k1.1 hm
  have ab : S.org c ≠ S.dst c := (M.corners hcA).1
  have b2 : S.dst c ≠ p := (hi c hc hw.1.1).2
  have am : S.org c ∈ (S.nms X).erase p := Finset.mem_erase.2 ⟨a2, mem_nms.2 ⟨c, hc, rfl⟩⟩
  have bm : S.dst c ∈ (S.nms X).erase p :=
    Finset.mem_erase.2 ⟨b2, mem_nms.2 ⟨S.nx c, hX.2 c hc, rfl⟩⟩
  -- all other vertices have charge 0
  have rest0 : ∀ v ∈ S.nms X, v ≠ p → v ≠ S.org c → v ≠ S.dst c → S.net X v = 0 := by
    intro v h1 h2 h3 h4
    have h5 := beta_sum3 (g := S.net X) (fun u => M.net_nonneg hX u) am bm ab
      (B := {v}) (Finset.singleton_subset_iff.2 (Finset.mem_erase.2 ⟨h2, h1⟩))
      (fun k1 => h3 (Finset.mem_singleton.1 k1).symm) (fun k1 => h4 (Finset.mem_singleton.1
        k1).symm)
    rw [Finset.sum_singleton, s0, a1, b1] at h5
    have h6 := M.net_nonneg hX v
    omega
  refine ⟨S.org c, S.dst c, h.rigid_of M hi (fun v h1 h2 h3 => ?_) fun u hu e5 e6 =>
    h.gate_of_net_zero M hi hu (rest0 _ (mem_nms.2 ⟨u, hu.1, rfl⟩) hu.2.2 e5 e6)⟩
  by_contra k1
  have h4 := rest0 v h1 h2 (fun e => k1 (Or.inl e)) fun e => k1 (Or.inr e)
  have h5 := (M.net_convex hX h1 h3).2.2
  omega

/-- **Lemma 9.6(B)**: `a₁` is not convex. Here `q ≠ p`; the count is `MinS.rigid_last` with
`F = {a₁}` -/
theorem MinS.beta_flat (f : S.FFlag d c ∨ S.DFlag d c ∧ S.HasWT (S.ob c))
    (ha : ¬ (S.res X).tot (S.org c) < 1) (_hq : S.target c ≠ p) : S.IsRigid X p := by
  classical
  have f' : S.FFlag d c ∨ S.DFlag d c := f.imp id fun k => k.1
  obtain ⟨a1, a2, a3⟩ := h.beta_a M hi hc hb f'
  obtain ⟨b1, b2⟩ := h.beta_sum M hi hc hb f
  obtain ⟨e1, e2⟩ := h.beta_front M hi hc hb f'
  have ham : S.org c ∈ (S.nms X).erase p :=
    Finset.mem_erase.2 ⟨a2, mem_nms.2 ⟨c, hc, rfl⟩⟩
  refine h.rigid_last M hi (F := {S.org c}) ?_ ?_ b2 ?_ ?_
  · intro v hv
    rw [Finset.mem_singleton.1 hv]
    exact ha
  · have h3 := h.sum_rest M hi
    have h4 := Finset.sum_sdiff (f := S.net X) (Finset.singleton_subset_iff.2 ham)
    rw [Finset.sum_singleton, a1] at h4
    have b1' : (S.phi X : ℤ) + S.DD X = 1 := by exact_mod_cast b1
    linarith
  · intro v A _ _ k
    rw [Finset.disjoint_singleton_right]
    have k1 := (k.not_free M (h.ts M) e1 e2).2
    -- the exceptional wall ends at `a₁`
    have hJ := (M.flag_jn f').2.1
    have hl : S.Link (S.pv (S.nb c)) := hJ _ pv_mem_tri
    have e3 : S.dst (S.frt c) = S.org c := by
      change S.dst (S.pv (S.lk (S.pv (S.nb c)))) = _
      rw [M.glued.dst_pv hl.2.1, M.glued.org_lk hl]
      exact (f'.elim (fun f => f.wt) fun f => f.wt).dst_pv_nb M
    rw [← e3]
    exact k1
  · intro u hu he
    exact absurd (Finset.mem_singleton.1 he) (a3 u hu)

/-- if `q = p`, the link `p u₁` leads out of `X`, so `u₁` is `x`; and `u₁` has charge 1 -/
theorem MinS.beta_u (f : S.FFlag d c ∨ S.DFlag d c) (hq : S.target c = p) :
    S.net X (S.org (S.frt c)) = 1 ∧ S.org (S.frt c) ≠ p ∧ S.org (S.frt c) ≠ S.org c ∧
      S.lk (S.pv (S.frt c)) ∉ X := by
  have hg := M.glued
  have hX := h.ts M
  obtain ⟨hw, hj, _, _⟩ := M.flag_jn f
  obtain ⟨q1, q2⟩ := h.beta_front M hi hc hb f
  have qA : S.frt c ∈ S.A := hX.1 q1
  have l1 : S.Link (S.pv (S.nb c)) := hj _ pv_mem_tri
  have wf : S.Wall (S.frt c) := ⟨qA, hg.dmW _ qA q2.1⟩
  have lf : S.Link (S.pv (S.frt c)) := (M.links_of_wall wf).2
  have a1 : S.pv (S.frt c) = S.nx (S.lk (S.pv (S.nb c))) := hg.pv_pv l1.2.1
  have wg : S.WT (S.pv (S.lk (S.pv (S.frt c)))) := by
    rw [a1]
    exact hb.2
  -- the plain triangle behind `p u₁` has the apex `p`
  have ap : S.apex (S.pv (S.lk (S.pv (S.frt c)))) = p := by
    change S.org (S.pv (S.pv (S.lk (S.pv (S.frt c))))) = p
    rw [hg.pv_pv lf.2.1]
    have h1 : S.org (S.nx (S.lk (S.pv (S.frt c)))) = S.org (S.pv (S.frt c)) := hg.dst_lk lf
    rw [h1, a1]
    have h2 : S.org (S.nx (S.lk (S.pv (S.nb c)))) = S.org (S.pv (S.nb c)) := hg.dst_lk l1
    rw [h2]
    exact hq
  have out : S.lk (S.pv (S.frt c)) ∉ X := fun k1 => h.quiet M (hX.pv_mem k1) wg.1 ap
  have ne : S.org (S.frt c) ≠ S.org c := by
    have h1 := M.ends_ne qA
    rw [hw.beta_dst_frt M hj] at h1
    exact h1
  refine ⟨?_, ?_, ne, out⟩
  · refine h.beta_net M q1 q2.1 (Or.inl rfl) ?_
    intro s hs hl hm e
    exfalso
    rcases M.beta_fan2 wf wg.1.1 (hX.1 hs) e with e1 | e1
    · rw [e1] at hm
      exact wf.2 hm.1
    · rw [e1] at hs
      exact out hs
  · intro e
    have h0 : S.dm (S.frt c) = 0 := h.bare M _ qA (Or.inl e)
    have h1 := q2.1
    omega

/-- **Lemma 9.6(B) for `q = p`**: this does not occur. The vertices `a₁` and `u₁` have charge
1, and a third convex vertex would have a share in a charge of 2, which is too much -/
theorem MinS.beta_flat_p (f : S.FFlag d c ∨ S.DFlag d c ∧ S.HasWT (S.ob c))
    (ha : ¬ (S.res X).tot (S.org c) < 1) (hq : S.target c = p) : False := by
  classical
  have hX := h.ts M
  have f' : S.FFlag d c ∨ S.DFlag d c := f.imp id fun k1 => k1.1
  obtain ⟨hw, hj, _, _⟩ := M.flag_jn f'
  obtain ⟨a1, a2, a3⟩ := h.beta_a M hi hc hb f'
  obtain ⟨b1, b2⟩ := h.beta_sum M hi hc hb f
  obtain ⟨q1, q2⟩ := h.beta_front M hi hc hb f'
  obtain ⟨u1, u2, u3, _⟩ := h.beta_u M hi hc hb f' hq
  have ed : S.dst (S.frt c) = S.org c := hw.beta_dst_frt M hj
  have am : S.org c ∈ (S.nms X).erase p := Finset.mem_erase.2 ⟨a2, mem_nms.2 ⟨c, hc, rfl⟩⟩
  have um : S.org (S.frt c) ∈ (S.nms X).erase p :=
    Finset.mem_erase.2 ⟨u2, mem_nms.2 ⟨_, q1, rfl⟩⟩
  have s0 : ∑ v ∈ (S.nms X).erase p, S.net X v = 3 := by
    have h1 := h.sum_rest M hi
    have h2 : (S.phi X : ℤ) + S.DD X = 1 := by exact_mod_cast b1
    linarith
  -- a convex vertex other than `p`, `a₁`, and `u₁`
  obtain ⟨v, v1, v2, v3, v4⟩ : ∃ v ∈ S.nms X, v ≠ p ∧ v ≠ S.org (S.frt c) ∧
      (S.res X).tot v < 1 := by
    obtain ⟨a, ha1, b, hb1, c', hc1, n1, n2, n3, t1, t2, t3, -⟩ := h.three M hi
    by_contra k1
    have k2 : ∀ v ∈ S.nms X, (S.res X).tot v < 1 → v = p ∨ v = S.org (S.frt c) := by
      intro v hv tv
      by_contra k3
      exact k1 ⟨v, hv, fun e => k3 (Or.inl e), fun e => k3 (Or.inr e), tv⟩
    rcases k2 a ha1 t1 with e1 | e1 <;> rcases k2 b hb1 t2 with e2 | e2 <;>
      rcases k2 c' hc1 t3 with e3 | e3 <;>
      first
        | exact n1 (e1.trans e2.symm)
        | exact n2 (e1.trans e3.symm)
        | exact n3 (e2.trans e3.symm)
  rcases h.pay M v1 v2 v4 with ⟨A, hA⟩ | ⟨q, hq1, hq2, e⟩ | k1 | k1
  · obtain ⟨c1, c2⟩ := hA.not_free M hX q1 q2
    rw [ed] at c2
    have c3 : p ∉ A := hA.not_p M h v2
    have c4 : A ⊆ (S.nms X).erase p := fun u hu =>
      Finset.mem_erase.2 ⟨fun e => c3 (by rw [← e]; exact hu), hA.sub hu⟩
    have h5 := beta_sum3 (g := S.net X) (fun u => M.net_nonneg hX u) am um u3.symm c4 c2 c1
    have h6 := hA.two
    rw [s0, a1, u1] at h5
    omega
  · have e1 : q = S.frt c := (h.free_unique M rfl hi).1 _ hq1 _ q1 hq2 q2
    rw [e1] at e
    rcases e with e | e
    · exact v3 e.symm
    · rw [ed] at e
      rw [← e] at v4
      exact ha v4
  · exact (b2 v).1 k1
  · exact (b2 v).2 k1

end Beta

end Reg
end VertexGuards
