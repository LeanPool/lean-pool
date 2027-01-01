/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.OuterA
public import LeanPool.VertexGuards.Corners.Core.RigidGate

/-! # Rigid fragments: the exception is a vertex, the counts

For Lemma 9.7. `v` is the exceptional vertex `y₀`: it is not the apex of a plain triangle,
and no loaded wall ends there. So a plain triangle at `v` has its wall at `v`, and it is the first
or the last
triangle in the fan of `v`.

* `MinS.idle_net`: the charge of `v` is at least `2 - U`. `Min.idle_tot`: if a link inside `X` is
reflex at a
  vertex, this vertex is not convex.
* `Min.idle_row_one`: if two neighbors in the fan of `v` are junctions, then `U ≤ 1`. This is used
for a
  flippable pair.
* `Min.idle_two`: if `F` is a nonempty set of links that are reflex at `v` and lie between two
junctions, then
  `U + |F| ≤ 2`. This is used for reflex pairs. Both facts belong to equation (9.4).
* `MinS.rest_two`, `MinS.rest_sum`, `MinS.idle_finish`: the sums, and the end of both cases. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {r : Rule V} {S : Reg D V} {d c c' s x y w : D} {k : ℕ}
  {X : Finset D} {p v u : V}

/-! ## 1. One vertex -/

/-- the charge of an exceptional vertex is at least `2 - U` -/
theorem MinS.idle_net (M : Min r S d k) (h : MinS r S d X p 0) (hv : v ∈ S.nms X) (hp : v ≠ p)
    (ht : S.Idle v) : 2 - (S.U X v : ℤ) ≤ S.net X v := by
  classical
  have hX := h.ts M
  have e1 : (S.res X).cop v = 1 := h.cop_one M (mem_nms.1 hv) hp
  have e2 : S.E X v = 0 := by
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun q hq => ?_)
    rintro ⟨h1, h2⟩
    have := ht.2 q (hX.1 hq) h2
    omega
  unfold net
  rw [e1, e2]
  push_cast
  omega

/-- if a link inside `X` is reflex at a vertex, this vertex is not convex in `X` -/
theorem Min.idle_tot (M : Min r S d k) (hX : S.TSet X) (h1 : s ∈ X) (h2 : S.lk s ∈ X)
    (hm : S.Mk s) : ¬ (S.res X).tot (S.org s) < 1 := by
  classical
  obtain ⟨ln, o, hP⟩ := M.ok
  have hg := M.glued
  have h3 : ({s, S.back s} : Finset D) ⊆ X.filter fun z => S.org z = S.org s := by
    intro z hz
    rw [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_filter.2 ⟨h1, rfl⟩
    · exact mem_filter.2 ⟨hX.2 _ h2, hg.org_back hm.1⟩
  have h4 := sum_le_sum_of_subset_of_nonneg (f := S.ang) h3 fun z hz _ =>
    (hP.pos z (hX.1 (mem_filter.1 hz).1)).le
  rw [sum_pair (hP.back_ne hm.1).symm] at h4
  have h5 : (S.res X).tot (S.org s) = ∑ z ∈ X.filter (fun z => S.org z = S.org s), S.ang z :=
    (S.res X).tot_eq (S.org s)
  have h6 := hm.2
  rw [h5, not_lt]
  exact h6.trans h4

/-- a pair that counts in `U` at an exceptional vertex: the wall of its plain triangle ends or
starts at this
vertex -/
theorem Min.idle_pair (M : Min r S d k) (ht : S.Idle v) (hx : x ∈ S.A) (hw : S.HasWT x)
    (hm : (S.Mk x ∧ S.org x = v) ∨ (S.Mk (S.lk x) ∧ S.dst x = v)) :
    (S.Mk x ∧ S.org x = v ∧ S.Wall (S.pv x)) ∨
      (S.Mk (S.lk x) ∧ S.dst x = v ∧ S.Wall (S.nx x)) := by
  have hg := M.glued
  obtain ⟨c, hc, hc2⟩ := hw
  have h0 := ht.1
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨h1, h2, ?_⟩
    rcases Reg.mem_tri.1 hc with rfl | rfl | rfl
    · exact (hc2.1.1.2 h1.1).elim
    · have := v0_pos hx hc2.1
      rw [h2] at this
      omega
    · exact hc2.1.1
  · refine Or.inr ⟨h1, h2, ?_⟩
    rcases Reg.mem_tri.1 hc with rfl | rfl | rfl
    · exact (hc2.1.1.2 ((hg.link_lk hx).1 h1.1)).elim
    · exact hc2.1.1
    · have h3 : 1 ≤ S.v0 (S.org (S.nx x)) := v0_pos (hg.nxA x hx) hc2.1
      have h4 : S.org (S.nx x) = v := h2
      rw [h4] at h3
      omega

/-- **Equation (9.4) for one pair**: if two neighbors in the fan of an exceptional vertex are
junctions, the fan has at least four triangles, so its first and its last link are not both reflex
there, and
`U ≤ 1` -/
theorem Min.idle_row_one (M : Min r S d k) (hX : S.TSet X) (ht : S.Idle v) (hy : y ∈ S.A)
    (e : S.org y = v) (j1 : S.Jn y) (j2 : S.Jn (S.lk (S.pv y))) : S.U X v ≤ 1 := by
  classical
  have hg := M.glued
  obtain ⟨m, ρ, R⟩ := M.exists_row hy
  rw [e] at R
  -- the places of the two junctions
  obtain ⟨a, ha, ea⟩ := R.index hy e
  have a0 : a ≠ 0 := by
    rintro rfl
    exact R.first.2 (ea ▸ j1 y Reg.mem_tri_self)
  have a1 : a + 1 < m := by
    by_contra hc
    obtain rfl : a = m - 1 := by omega
    exact R.last.2 (ea ▸ j1 _ Reg.pv_mem_tri)
  have a2 : a + 1 ≠ m - 1 := by
    intro h1
    have h2 := R.last
    rw [← h1, R.succ a1, ea] at h2
    exact h2.2 (j2 _ Reg.pv_mem_tri)
  -- the place of a pair of the first kind, and of the second kind
  have kP : ∀ b ∈ S.A, S.org b = v → S.Wall (S.pv b) → ρ (m - 1) = b := by
    intro b hb h1 h2
    obtain ⟨i, hi, ei⟩ := R.index hb h1
    rw [← (R.wall_pv_iff hi).1 (by rw [ei]; exact h2), ei]
  have kQ : ∀ b ∈ S.A, S.Mk (S.lk b) → S.dst b = v → S.Wall (S.nx b) → ρ 1 = S.lk b := by
    intro b hb h1 h2 h3
    obtain ⟨i, hi, ei⟩ := R.index (hg.nxA b hb) h2
    obtain rfl := (R.wall_iff hg hi).1 (by rw [ei]; exact h3)
    rw [R.succ (by omega), ei, hg.pv_nx hb]
  have far : S.Mk (ρ 1) → S.Mk (ρ (m - 1)) → False := by
    intro h1 h2
    have := M.row_marks R (show 1 < m - 1 by omega) (by omega) h1 h2
    omega
  refine card_le_one.2 fun b hb b' hb' => ?_
  obtain ⟨b1, b2, b3, b4⟩ := mem_filter.1 hb
  obtain ⟨c1, c2, c3, c4⟩ := mem_filter.1 hb'
  have bA := hX.1 b1
  have cA := hX.1 c1
  rcases M.idle_pair ht bA b2 b4 with ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩ <;>
    rcases M.idle_pair ht cA c2 c4 with ⟨y1, y2, y3⟩ | ⟨y1, y2, y3⟩
  · exact (kP b bA x2 x3).symm.trans (kP b' cA y2 y3)
  · exact (far (kQ b' cA y1 y2 y3 ▸ y1) (kP b bA x2 x3 ▸ x1)).elim
  · exact (far (kQ b bA x1 x2 x3 ▸ x1) (kP b' cA y2 y3 ▸ y1)).elim
  · exact hg.lk_inj bA cA ((kQ b bA x1 x2 x3).symm.trans (kQ b' cA y1 y2 y3))

/-- `s` is a link inside `X` that is reflex at `v` and lies between two junctions -/
def JMk (S : Reg D V) (X : Finset D) (v : V) (s : D) : Prop :=
  (s ∈ X ∧ S.lk s ∈ X ∧ S.Mk s ∧ S.org s = v) ∧ S.Jn s ∧ S.Jn (S.lk s)

/-- **Equation (9.4) for reflex pairs.** Links between two junctions that are reflex at `v`
contribute nothing to `U`. Another link that is reflex at `v` is a side of a triangle at such a
link, so it
contributes at most 1. And at most two links are reflex at `v` -/
theorem Min.idle_two (M : Min r S d k) (hX : S.TSet X) {F : Finset D} (hF : ∀ s ∈ F, S.JMk X v s)
    (hne : F.Nonempty) : S.U X v + F.card ≤ 2 := by
  classical
  have hg := M.glued
  obtain ⟨s₁, hs₁⟩ := hne
  obtain ⟨⟨p1, p2, p3, p4⟩, p5, p6⟩ := hF s₁ hs₁
  let G : Finset D := X.filter fun s => S.lk s ∈ X ∧ S.Mk s ∧ S.org s = v
  let g : D → ℕ := fun s => (if S.HasWT s then 1 else 0) + if S.HasWT (S.lk s) then 1 else 0
  have hU : S.U X v = ∑ s ∈ G, g s := M.U_eq hX v
  have hFG : F ⊆ G := fun s hs => mem_filter.2 ⟨(hF s hs).1.1, (hF s hs).1.2⟩
  have hG : G.card ≤ 2 := by
    by_contra hc
    obtain ⟨a, ha, b, hb, e, he, n1, n2, n3⟩ := two_lt_card.1 (not_le.1 hc)
    obtain ⟨_, _, a3, a4⟩ := mem_filter.1 ha
    obtain ⟨_, _, b3, b4⟩ := mem_filter.1 hb
    obtain ⟨_, _, e3, e4⟩ := mem_filter.1 he
    exact M.marks_three a3 b3 e3 (a4.trans b4.symm) (a4.trans e4.symm) n1 n2 n3
  have g0 : ∀ s ∈ F, g s = 0 := by
    intro s hs
    obtain ⟨_, h1, h2⟩ := hF s hs
    change (if S.HasWT s then 1 else 0) + (if S.HasWT (S.lk s) then 1 else 0) = 0
    rw [ite_eq_right h1.no_hasWT, ite_eq_right h2.no_hasWT]
  have g1 : ∀ s ∈ G \ F, g s ≤ 1 := by
    intro s hs
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hs
    obtain ⟨h3, _, h5, h6⟩ := mem_filter.1 h1
    have hn : s₁ ≠ s := fun e => h2 (e ▸ hs₁)
    change (if S.HasWT s then 1 else 0) + (if S.HasWT (S.lk s) then 1 else 0) ≤ 1
    rcases M.marks_two p3 h5 (p4.trans h6.symm) hn with e | e
    · -- `lk s` lies in the triangle of `s₁`
      have e1 : S.lk s = S.pv s₁ := by
        rw [e]
        exact hg.lk2 _ (hg.pvA (hX.1 p1))
      have h7 : ¬ S.HasWT (S.lk s) := by
        rw [e1, hg.hasWT_eq (hX.1 p1) Reg.pv_mem_tri]
        exact p5.no_hasWT
      rw [ite_eq_right h7]
      split_ifs <;> omega
    · -- `s` lies in the triangle of `lk s₁`
      have e1 : S.lk s₁ = S.pv s := by
        rw [e]
        exact hg.lk2 _ (hg.pvA (hX.1 h3))
      have h7 : ¬ S.HasWT s := by
        rw [← hg.hasWT_eq (hX.1 h3) Reg.pv_mem_tri, ← e1]
        exact p6.no_hasWT
      rw [ite_eq_right h7]
      split_ifs <;> omega
  have h1 : ∑ s ∈ G, g s ≤ (G \ F).card := by
    rw [← sum_sdiff hFG, sum_eq_zero g0, add_zero]
    refine (sum_le_card_nsmul _ _ 1 g1).trans ?_
    rw [smul_eq_mul, mul_one]
  have h2 : (G \ F).card + F.card = G.card := card_sdiff_add_card_eq_card hFG
  omega

/-! ## 2. The sums -/

/-- the charge of the vertices other than `p` and `v`, and that of `v`, are together 2 + φ(X) +
r(X) -/
theorem MinS.rest_sum (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p)
    (hv : v ∈ S.nms X) (hp : v ≠ p) [DecidableEq V] :
    ∑ w ∈ (S.nms X).erase p \ {v}, S.net X w + S.net X v = 2 + S.phi X + S.DD X := by
  rw [← h.sum_rest M hi, ← sum_sdiff (singleton_subset_iff.2 (mem_erase.2 ⟨hp, hv⟩)), sum_singleton]

/-- if `v` is not convex, two convex vertices are neither `p` nor `v`, so the vertices other than
`p` and `v`
have together a charge of at least 2 -/
theorem MinS.rest_two (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p)
    (hv : ¬ (S.res X).tot v < 1) [DecidableEq V] :
    2 ≤ ∑ w ∈ (S.nms X).erase p \ {v}, S.net X w := by
  have hX := h.ts M
  have two : ∀ a b, a ∈ S.nms X → b ∈ S.nms X → a ≠ b → a ≠ p → b ≠ p → (S.res X).tot a < 1 →
      (S.res X).tot b < 1 → 2 ≤ ∑ w ∈ (S.nms X).erase p \ {v}, S.net X w := by
    intro a b ha hb hab hap hbp ta tb
    have h1 : ({a, b} : Finset V) ⊆ (S.nms X).erase p \ {v} := by
      intro w hw
      rw [mem_insert, mem_singleton] at hw
      rw [mem_sdiff, mem_erase, mem_singleton]
      rcases hw with rfl | rfl
      · exact ⟨⟨hap, ha⟩, fun e => hv (e ▸ ta)⟩
      · exact ⟨⟨hbp, hb⟩, fun e => hv (e ▸ tb)⟩
    have h2 := sum_le_sum_of_subset_of_nonneg h1 fun w _ _ => M.net_nonneg hX w
    rw [sum_pair hab] at h2
    have h3 := (M.net_convex hX ha ta).2.2
    have h4 := (M.net_convex hX hb tb).2.2
    omega
  obtain ⟨a, ha, b, hb, e, he, n1, n2, n3, ta, tb, te, _⟩ := h.three M hi
  by_cases ap : a = p
  · exact two b e hb he n3 (fun h1 => n1 (ap.trans h1.symm)) (fun h1 => n2 (ap.trans h1.symm)) tb te
  · by_cases bp : b = p
    · exact two a e ha he n2 ap (fun h1 => n3 (bp.trans h1.symm)) ta te
    · exact two a b ha hb n1 ap bp ta tb

open Classical in
/-- **The end of both cases** of Lemma 9.7: `MinS.rigid_last` with `F = {y₀}` -/
theorem MinS.idle_finish (M : Min r S d k) (h : MinS r S d X p 0) (hi : S.Inn X p) (ht : S.Idle v)
    (hv : ¬ (S.res X).tot v < 1) (hu : ∀ v, ¬ S.Unc d X v ∧ ¬ S.mir.Unc d X v)
    (hs : ∑ w ∈ (S.nms X).erase p \ {v}, S.net X w ≤ 2)
    (hg : ∀ x, S.GateD X p x → S.org x = v → S.GateOK X x) : S.IsRigid X p := by
  refine h.rigid_last M hi (F := {v}) ?_ hs hu ?_ fun x hx e => hg x hx (mem_singleton.1 e)
  · intro w hw
    rwa [mem_singleton.1 hw]
  · intro w A _ tw hA
    rw [disjoint_singleton_right]
    exact Pay.not_idle M (h.ts M) hA ht fun e => hv (e ▸ tw)

end Reg
end VertexGuards
