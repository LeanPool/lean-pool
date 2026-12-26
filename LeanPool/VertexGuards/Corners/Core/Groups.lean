/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.RowMin
public import LeanPool.VertexGuards.Corners.Core.Serve

/-! # Groups as classes of vertices

This is `Min.serve_all` from `Serve.lean` (Lemma 4.6 for all groups) in another form.
There a group is a set of darts. Here it is a class of vertices: two vertices are in the same class
if sides of the triangles in the rest and walls in `Q` lead from one to the other. -/

@[expose] public section

noncomputable section

namespace VertexGuards

variable {D V : Type} [DecidableEq D] {S T : Reg D V} {r : Rule V} {d x : D} {k : ℕ}

namespace Reg

/-- a side in `E` goes from `u` to `v` -/
def Nb (S : Reg D V) (E : Finset D) (u v : V) : Prop := ∃ x ∈ E, S.org x = u ∧ S.dst x = v

/-- the group of the vertex `v` -/
def cls (S : Reg D V) (E : Finset D) (v : V) : Quot (S.Nb E) := Quot.mk _ v

open Classical in
/-- all groups of the sides in `E` -/
def clss (S : Reg D V) (E : Finset D) : Finset (Quot (S.Nb E)) :=
  E.image fun x => S.cls E (S.org x)

open Classical in
/-- `6 (w - 1)` for the weight `w` of the group `g`: the triangles of `Y` and the walls `Q` in it -/
def clv (S : Reg D V) (Y Q : Finset D) (g : Quot (S.Nb (Y ∪ Q))) : ℕ :=
  (S.res (Y.filter fun x => S.cls (Y ∪ Q) (S.org x) = g)).val6 +
    12 * (Q.filter fun x => S.cls (Y ∪ Q) (S.org x) = g).card

omit [DecidableEq D] in
theorem cls_eq_iff {E : Finset D} {u v : V} : S.cls E u = S.cls E v ↔ S.Tie E u v := by
  classical
  constructor
  · intro e P hP hu
    have h1 : ∀ a b, S.Nb E a b → P a = P b := by
      rintro _ _ ⟨x, hx, rfl, rfl⟩
      exact propext (hP x hx)
    have h2 : Quot.lift P h1 (S.cls E u) = Quot.lift P h1 (S.cls E v) := congrArg _ e
    exact (show P u = P v from h2) ▸ hu
  · intro h
    exact (h (fun w => S.cls E u = S.cls E w)
      (fun x hx => ⟨fun e => e.trans (Quot.sound ⟨x, hx, rfl, rfl⟩),
        fun e => e.trans (Quot.sound ⟨x, hx, rfl, rfl⟩).symm⟩) rfl)

open Classical in
/-- the sum of the bounds is the same for both forms of the groups -/
theorem sum_groups_eq (S : Reg D V) (Y Q : Finset D) :
    ∑ g ∈ S.groups Y Q ∅, (S.gv (g ∩ Y) (g ∩ Q) + 12 * (S.anc ∅ g).card + 6) / 18 =
      ∑ g ∈ S.clss (Y ∪ Q), (S.clv Y Q g + 6) / 18 := by
  set f : Quot (S.Nb (Y ∪ Q)) → Finset D := fun q =>
    (Y ∪ Q).filter fun x => S.cls (Y ∪ Q) (S.org x) = q with hf
  have h1 : ∀ x, S.grp Y Q ∅ x = f (S.cls (Y ∪ Q) (S.org x)) := by
    intro x
    ext y
    rw [mem_grp, hf, Finset.mem_filter, Finset.union_empty, cls_eq_iff]
    exact and_congr_right fun _ => ⟨Tie.symm, Tie.symm⟩
  have h2 : S.groups Y Q ∅ = (S.clss (Y ∪ Q)).image f := by
    ext g
    simp only [mem_groups, clss, Finset.mem_image, Finset.union_empty]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, (h1 x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, h1 x⟩
  rw [h2, Finset.sum_image]
  · refine Finset.sum_congr rfl fun q _ => ?_
    have e1 : f q ∩ Y = Y.filter fun x => S.cls (Y ∪ Q) (S.org x) = q := by
      ext x
      simp only [hf, Finset.mem_inter, Finset.mem_filter, Finset.mem_union]
      tauto
    have e2 : f q ∩ Q = Q.filter fun x => S.cls (Y ∪ Q) (S.org x) = q := by
      ext x
      simp only [hf, Finset.mem_inter, Finset.mem_filter, Finset.mem_union]
      tauto
    have e3 : (S.anc ∅ (f q)).card = 0 := by
      refine Nat.le_zero.1 ((Srv.card_anc_le S ∅ (f q)).trans ?_)
      rw [Finset.inter_empty, Finset.card_empty]
    rw [e1, e2, e3]
    rfl
  · intro q hq q' _ e
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
    have h3 : x ∈ f (S.cls (Y ∪ Q) (S.org x)) := Finset.mem_filter.2 ⟨hx, rfl⟩
    have e : f (S.cls (Y ∪ Q) (S.org x)) = f q' := e
    rw [e] at h3
    exact (Finset.mem_filter.1 h3).2

/-- **All groups of the rest, one after the other** (Lemma 4.6 without prescribed
vertices). The triangles `K` are taken out; `Q` are walls of `K`, in the applications loaded ones.
After some allowed flips outside `K` there is a set `G` of at most as many vertices as the sum of
`⌊w / 3⌋` over the groups. It contains an end of each wall in `Q`, every triangle of the rest is hit
or supported, and the root is hit if it lies in the rest. The leaves of the rest are not changed -/
theorem Min.serve_all' (M : Min r S d k) {K Q : Finset D} (hK : S.TSet K) (hne : K.Nonempty)
    (_hQ : ∀ q ∈ Q, q ∈ K ∧ S.Wall q) :
    ∃ T, Reach r d S T ∧ Same K S T ∧
      (∀ x ∈ S.A \ K, (S.res (S.A \ K)).Leaf x → Same (S.tri x) S T) ∧
      ∃ G : Finset V,
        G.card ≤ ∑ g ∈ S.clss (S.A \ K ∪ Q), (S.clv (S.A \ K) Q g + 6) / 18 ∧
        (∀ q ∈ Q, S.org q ∈ G ∨ S.dst q ∈ G) ∧
        (∀ x ∈ S.A \ K, (T.res (S.A \ K)).Fed G x) ∧ (d ∈ S.A \ K → T.Hit G d) := by
  obtain ⟨T, h1, h2, _, G, h4, h5, h6, h7, _, h9⟩ := M.serve_all hK hne Q ∅ fun _ => mem_tri_self
  exact ⟨T, h1, h2, h9, G, h4.trans (sum_groups_eq S _ Q).le, h7, h5, h6⟩

end Reg
end VertexGuards
