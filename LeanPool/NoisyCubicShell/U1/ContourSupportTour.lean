/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.ThermalSimpleBridge

/-! # Contour Support Tour -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

variable {T : Type*} [DecidableEq T]

/-- A finite ordered contour tour, counting only the later visited vertices in its
vertex list. Unlike a simple path it may deliberately backtrack. -/
inductive SupportWalk (R : T → T → Prop) : T → T → List T → Prop
  | nil {a : T} : SupportWalk R a a []
  |
  cons {a b c : T} {xs : List T} (he : R a b) (p : SupportWalk R b c xs) :
    SupportWalk R a c (b :: xs)

/-- Exact visited support of a walk including its starting vertex. -/
def walkSupport (a : T) (xs : List T) : Finset T :=
  insert a xs.toFinset

theorem walkSupport_cons (a b : T) (xs : List T) :
    walkSupport a (b :: xs) = insert a (walkSupport b xs) := by simp [walkSupport]

/-- Joining one new adjacent site to a walk only adds an out-and-back pair of steps.
The old path length and exact visited support are otherwise preserved. -/
theorem SupportWalk.insert_visit {R : T → T → Prop} (hsym : ∀ ⦃a b⦄, R a b → R b a) {a b : T}
    {xs : List T} (p : SupportWalk R a b xs) {u v : T} (hu : u ∈ walkSupport a xs)
    (he : R u v) :
    ∃ ys,
      SupportWalk R a b ys ∧
        ys.length = xs.length + 2 ∧ walkSupport a ys = insert v (walkSupport a xs) :=
  by
  induction p with
  | @nil a' =>
    have hual : u = a' := by simpa [walkSupport] using hu
    subst u
    refine ⟨[v, a'], .cons he (.cons (hsym he) .nil), by simp, ?_⟩
    simp [walkSupport]
  | @cons a' c b xs hEdge path ih =>
    have hmem := hu
    rw [walkSupport_cons, mem_insert] at hmem
    rcases hmem with hEq | hInside
    · subst u
      refine ⟨v :: a' :: c :: xs, .cons he (.cons (hsym he) (.cons hEdge path)), by simp, ?_⟩
      simp [walkSupport]
    · obtain ⟨ys, hys, hlen, hs⟩ := ih hInside
      refine ⟨c :: ys, .cons hEdge hys, by simp [hlen], ?_⟩
      rw [walkSupport_cons, hs, walkSupport_cons, insert_comm]

omit [DecidableEq T] in
/-- A path within a connected support must cross the boundary of any partial
visited support separating the root from its endpoint. -/
theorem reach_occupied_crossing (R : T → T → Prop) (S U : Finset T) {a b : T} (ha : a ∈ U)
    (hb : b ∉ U) (hpath : Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ R x y) a b) :
    ∃ x ∈ U, ∃ y ∈ S, y ∉ U ∧ R x y := by
  classical
  induction hpath with
  | refl => exact False.elim (hb ha)
  | @tail u v p he ih =>
    by_cases hU : u ∈ U
    · exact ⟨u, hU, v, he.2.1, hb, he.2.2⟩
    · exact ih hU

/-- A connected occupied support of size s has a closed rooted tree tour with
exactly 2(s−1) moves. Its exact visited support recovers the support from the tour. -/
theorem connected_rooted_support_tour (R : T → T → Prop) (hSym : ∀ ⦃a b⦄, R a b → R b a)
    (S : Finset T) (a : T) (ha : a ∈ S)
    (hConn : ∀ b ∈ S, Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ R x y) a b) :
    ∃ xs, SupportWalk R a a xs ∧ xs.length = 2 * (S.card - 1) ∧ walkSupport a xs = S :=
  by
  have hTour (k : ℕ) (hk : k + 1 ≤ S.card) :
    ∃ xs,
      SupportWalk R a a xs ∧
        xs.length = 2 * k ∧ (walkSupport a xs).card = k + 1 ∧ walkSupport a xs ⊆ S :=
    by
    induction k with
    | zero =>
      refine ⟨[], .nil, by simp, by simp [walkSupport], ?_⟩
      simpa [walkSupport] using ha
    | succ k ih =>
      obtain ⟨xs, p, hlen, hcard, hsub⟩ := ih (by omega)
      let U := walkSupport a xs
      have hU : a ∈ U := mem_insert_self _ _
      have hnot : ¬S ⊆ U := by
        intro h
        have hh := card_le_card h
        change S.card ≤ (walkSupport a xs).card at hh
        omega
      obtain ⟨b, hb, hbU⟩ : ∃ b ∈ S, b ∉ U := by by_contra! h; exact hnot h
      obtain ⟨x, hx, y, hy, hyU, hxy⟩ := reach_occupied_crossing R S U hU hbU (hConn b hb)
      obtain ⟨ys, py, hys, hvis⟩ := p.insert_visit hSym hx hxy
      refine ⟨ys, py, by omega, ?_, ?_⟩
      · rw [hvis, card_insert_of_notMem hyU, hcard]
      · rw [hvis]
        exact insert_subset hy hsub
  have hpos := card_pos.mpr (show S.Nonempty from ⟨a, ha⟩)
  obtain ⟨xs, p, hlen, hcard, hsub⟩ := hTour (S.card - 1) (by omega)
  exact ⟨xs, p, hlen, eq_of_subset_of_card_le hsub (by omega)⟩

end
end U1.OpenFace
