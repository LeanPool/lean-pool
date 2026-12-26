/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.CapGlue

/-! # The induction for a part, and the flips that it gives

`Min.solve_part` is Lemma 4.1. It also gives the flips as flips of the part `B`, because
`Reach.join` needs them in this form. `Min.solve_rest` is the special case without additional
demands.
`Side.with_two` is the solution for `X` that is used at the end of Section 10 when at least two
of `p`, `x'`, `y'` lie in `G₀`. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

variable {D V : Type} [DecidableEq D] {r : Rule V} {S T U W T₀ : Reg D V} {d e x y o z w : D}
  {k j : ℕ} {X B C : Finset D} {κ : Gate D} {a b v : V} {α β γ : ℝ} {G G₀ G₁ : Finset V}
  {u₁ v₁ : D → ℕ}

theorem Same.of_part (hr : Reach r d S T)
    (h : Same C ((S.res B).more u₁ v₁) ((T.res B).more u₁ v₁)) : Same C S T :=
  ⟨h.nx, h.lk, h.org, h.ang, fun z _ => by rw [hr.dm], fun z _ => by rw [hr.am]⟩

/-- **Lemma 4.1** for a connected part `B` with additional demands `u₁` on walls and `v₁` at
vertices, and with the root `e`. After allowed flips in `B` there is a set of at most `j` vertices
that hits
or supports every triangle of the part, satisfies all demands, and hits the triangle of `e` -/
theorem Min.solve_part (M : Min r S d k) (hB : S.TSet B) (hc : (S.res B).Conn) (hBA : B ≠ S.A)
    (hu : ∀ x ∈ B, 0 < u₁ x → ¬ (S.res B).Link x) (hv : ∀ x ∈ B, 0 < v₁ x → ¬ (S.res B).Link x)
    (he : e ∈ B) (hd : d ∈ B → e ∈ S.tri d)
    (hj : (S.res B).val6 + 6 * (∑ x ∈ B, u₁ x) + 12 * (∑ x ∈ B, v₁ x) ≤ 18 * j + 6) :
    ∃ (T : Reg D V) (G : Finset V), Reach r d S T ∧
      Reach r e ((S.res B).more u₁ v₁) ((T.res B).more u₁ v₁) ∧ ((S.res B).more u₁ v₁).OK ∧
      Same (S.A \ B) S T ∧ T.TSet B ∧ G.card ≤ j ∧
      (∀ x ∈ B, (T.res B).Fed G x) ∧ T.Hit G e ∧
      (∀ x ∈ B, 0 < u₁ x → S.org x ∈ G ∨ S.dst x ∈ G) ∧ ∀ x ∈ B, 0 < v₁ x → S.org x ∈ G := by
  have hP : ((S.res B).more u₁ v₁).OK := by
    obtain ⟨l, p, h⟩ := M.ok.part hB hc
    exact ⟨l, p, h.more hu hv⟩
  have hcard : ((S.res B).more u₁ v₁).A.card < S.A.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hB.1, hBA⟩)
  have hK : ((S.res B).more u₁ v₁).Kf r e := M.ih r ((S.res B).more u₁ v₁) hP hcard e he
  have hval : ((S.res B).more u₁ v₁).val6 ≤ 18 * j + 6 := by
    have h1 : ((S.res B).more u₁ v₁).val6 =
        (S.res B).val6 + 6 * (∑ x ∈ B, u₁ x) + 12 * (∑ x ∈ B, v₁ x) := val6_more (S.res B) u₁ v₁
    omega
  obtain ⟨T', h1, G, h2, h3⟩ := hK j hval
  obtain ⟨T, k1, rfl, k3, k4⟩ := Reach.lift M.ok hB hd h1
  have hg := hP.glued
  have hfed : ∀ x ∈ B, ((T.res B).more u₁ v₁).Fed G x := fun x hx => h3.2 x hx
  refine ⟨T, G, k1, h1, hP, k3, k4, h2, fun x hx => Fed.less (hfed x hx), h3.1, ?_, ?_⟩
  · intro x hx h0
    have a1 : 0 < S.dm x + u₁ x := by omega
    have a2 : ((S.res B).more u₁ v₁).Wall x := ⟨hx, hg.dmW x hx a1⟩
    obtain ⟨w1, w2⟩ := h1.walls hP a2
    have a3 : 0 < ((T.res B).more u₁ v₁).dm x := by
      rw [h1.dm]
      exact a1
    have a4 := (hfed x hx).2.2.1 a3
    rwa [w1, w2] at a4
  · intro x hx h0
    have a1 : 0 < S.am x + v₁ x := by omega
    have a2 : ((S.res B).more u₁ v₁).Wall x := ⟨hx, hg.amW x hx a1⟩
    obtain ⟨w1, _⟩ := h1.walls hP a2
    have a3 : 0 < ((T.res B).more u₁ v₁).am x := by
      rw [h1.am]
      exact a1
    have a4 := (hfed x hx).2.2.2 a3
    rwa [w1] at a4

/-- The same for a part `B` with at most three links to the other triangles, without additional
demands. Such
a part is connected or empty. The set hits the root `d` if it lies in `B`, and the leaves of `B`
are not
changed by the flips -/
theorem Min.solve_rest (M : Min r S d k) (hB : S.TSet B) (hBA : B ≠ S.A)
    (h3 : (S.exits B).card ≤ 3) (hj : (S.res B).val6 ≤ 18 * j + 6) :
    ∃ (T : Reg D V) (G : Finset V), Reach r d S T ∧ Same (S.A \ B) S T ∧ G.card ≤ j ∧
      (∀ x ∈ B, (T.res B).Fed G x) ∧ (d ∈ B → T.Hit G d) ∧
      ∀ x ∈ B, (S.res B).Leaf x → Same (S.tri x) S T := by
  by_cases hne : B.Nonempty
  · have hc := M.conn_of_exits hB hne h3
    obtain ⟨e, he, hd⟩ := exists_wanted d hne
    obtain ⟨T, G, h1, h2, hP, h4, -, h5, h6, h7, -, -⟩ :=
      M.solve_part (u₁ := fun _ => 0) (v₁ := fun _ => 0) hB hc hBA
        (fun _ _ h => absurd h (Nat.lt_irrefl 0)) (fun _ _ h => absurd h (Nat.lt_irrefl 0)) he
        (fun h => by rw [hd h]; exact Reg.mem_tri_self) (j := j) (by simpa using hj)
    refine ⟨T, G, h1, h4, h5, h6, fun h => ?_, fun x hx hl => ?_⟩
    · rw [← hd h]
      exact h7
    · have h8 : ((S.res B).more (fun _ => 0) (fun _ => 0)).Leaf x := hl
      exact Same.of_part h1 (h2.frozen hP hx (Or.inr (Or.inr h8))).1
  · have h0 := Finset.not_nonempty_iff_eq_empty.1 hne
    subst h0
    exact ⟨S, ∅, .refl, Same.refl _ _, by simp, by simp, by simp, by simp⟩

section Alone
variable (H : S.Side d X x y κ) (M : Min r S d k) (hj : κ.jins = 0) (hi : S.Inn X (S.org x))
include H M

theorem Side.ne_A : X ≠ S.A := fun e => H.nd (e ▸ M.hd)

omit M in
theorem Side.org_mem (ha : a = S.org x ∨ a = S.dst x ∨ a = S.org y) : ∃ z ∈ X, S.org z = a := by
  rcases ha with rfl | rfl | rfl
  · exact ⟨x, H.x_mem.1, rfl⟩
  · exact ⟨S.nx x, H.ts.2 _ H.x_mem.1, rfl⟩
  · exact ⟨y, H.y_mem.1, rfl⟩

include hj hi

/-- **A solution for `X` with one vertex more** that contains two given vertices `a` and `b` among
`p`, `x'`,
`y'`; the additional demands are one at `a` and one at `b` -/
theorem Side.with_two (ha : a = S.org x ∨ a = S.dst x ∨ a = S.org y)
    (hb : b = S.org x ∨ b = S.dst x ∨ b = S.org y) :
    ∃ U G, S.Inside r d X U ∧ 18 * G.card ≤ (S.res X).val6 + 18 ∧
      (∀ z ∈ X, (U.res X).Fed G z) ∧ a ∈ G ∧ b ∈ G := by
  have hv := H.vi hi
  rw [hj] at hv
  obtain ⟨m, hm⟩ : ∃ m, (S.res X).val6 = 18 * m := ⟨(S.res X).val6 / 18, by omega⟩
  obtain ⟨ln, i₀, hP⟩ := M.ok.part H.ts (H.connX M)
  obtain ⟨za, hza, rfl⟩ := H.org_mem ha
  obtain ⟨zb, hzb, rfl⟩ := H.org_mem hb
  obtain ⟨wa, ha1, ha2⟩ := hP.name_has_wall (x := za) hza
  obtain ⟨wb, hb1, hb2⟩ := hP.name_has_wall (x := zb) hzb
  have hs : ∑ p ∈ X, (wishAt wa 1 p + wishAt wb 1 p) = 2 := by
    rw [Finset.sum_add_distrib, wishAt_sum (B := X) ha1.1, wishAt_sum (B := X) hb1.1]
  obtain ⟨U, G, h1, h2, -, h4, h5, h6, h7, -, -, h8⟩ :=
    M.solve_part (e := x) (u₁ := fun _ => 0) (v₁ := fun p => wishAt wa 1 p + wishAt wb 1 p)
      (j := m + 1) H.ts (H.connX M) (H.ne_A M)
      (fun _ _ h => absurd h (Nat.lt_irrefl 0)) (fun p _ h => by
        rcases Nat.lt_or_ge 0 (wishAt wa 1 p) with h0 | h0
        · rw [wishAt_eq h0]
          exact ha1.2
        · rw [wishAt_eq (show 0 < wishAt wb 1 p by omega)]
          exact hb1.2) H.x_mem.1 (fun h => absurd h H.nd)
      (by rw [hs, hm]; simp; omega)
  refine ⟨U, G, ⟨⟨_, _, _, h2⟩, h1, h4, h5⟩, by omega, h7, ?_, ?_⟩
  · have := h8 wa ha1.1 (by rw [wishAt_self]; omega)
    rwa [show S.org wa = S.org za from ha2] at this
  · have := h8 wb hb1.1 (by rw [wishAt_self]; omega)
    rwa [show S.org wb = S.org zb from hb2] at this

end Alone

end Reg
end VertexGuards
