/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MixedParityCertificates.ParityRaw

/-!
# Surviving support and common neighbors

For a fixed failure record, support inclusion transfers a simple path
without changing its vertex list or length. Alternatively, if every pair
of distinct surviving vertices in the target has a surviving common
neighbor, both parities have simple witnesses of length at most three.
The alternative may be chosen separately for every failure record.
-/

@[expose] public section
namespace ParityCommon

open ParityRaw

variable {V E : Type} {src dst : E → V} {S T : E → Prop}
  {s t u v : V} {X vs : List V} {F ds old out : List E} {f n p : Nat}

/-- Adjacency in the simple support after both kinds of failure. -/
structure Adj (src dst : E → V) (S : E → Prop) (X : List V) (F : List E)
    (x y : V) : Prop where
  /-- The first endpoint survives. -/
  left : x ∉ X
  /-- The second endpoint survives. -/
  right : y ∉ X
  /-- The endpoints are different. -/
  ne : x ≠ y
  /-- Some retained edge joining the endpoints survives. -/
  edge : ∃ e, S e ∧ e ∉ F ∧ Joins src dst e x y

theorem Adj.symm (h : Adj src dst S X F s t) : Adj src dst S X F t s := by
  obtain ⟨e, keep, live, ends⟩ := h.edge
  exact ⟨h.right, h.left, Ne.symm h.ne, e, keep, live, Or.elim ends Or.inr Or.inl⟩

/-- Every pair of distinct surviving vertices has a common surviving neighbor. -/
def Common (src dst : E → V) (S : E → Prop) (X : List V) (F : List E) : Prop :=
  ∀ x y, x ∉ X → y ∉ X → x ≠ y →
    ∃ z, Adj src dst S X F x z ∧ Adj src dst S X F y z

/-- Every pair adjacent in the surviving part of S is also adjacent in that of T. -/
def Covers (src dst : E → V) (S T : E → Prop) (X : List V) (F : List E) : Prop :=
  ∀ x y, Adj src dst S X F x y → Adj src dst T X F x y

/-- The same pairs are adjacent after the failures in S and T. -/
def SameSupport (src dst : E → V) (S T : E → Prop) (X : List V) (F : List E) : Prop :=
  ∀ x y, Adj src dst S X F x y ↔ Adj src dst T X F x y

theorem SameSupport.covers (h : SameSupport src dst S T X F) :
    Covers src dst S T X F := fun x y => (h x y).mp

theorem covers_of_subset (sub : ∀ e, S e → T e) : Covers src dst S T X F := by
  intro x y h
  obtain ⟨e, keep, live, ends⟩ := h.edge
  exact ⟨h.left, h.right, h.ne, e, sub e keep, live, ends⟩

/-- A sparse list of surviving representatives can witness the common
neighbors for a larger support. -/
theorem Common.mono (h : Common src dst S X F) (cover : Covers src dst S T X F) :
    Common src dst T X F := by
  intro x y hx hy ne
  obtain ⟨z, xz, yz⟩ := h x y hx hy ne
  exact ⟨z, cover x z xz, cover y z yz⟩

/-! ## Simple paths in the original types -/

theorem first_mem (walk : Walk src dst S X F s t vs ds) : s ∈ vs := by
  induction walk with
  | start => simp
  | extend _ _ _ _ _ _ ih => exact List.mem_append.mpr (Or.inl ih)

theorem last_mem (walk : Walk src dst S X F s t vs ds) : t ∈ vs := by
  cases walk <;> simp

theorem endpoints (walk : Walk src dst S X F s t vs ds) {e : E} (he : e ∈ ds) :
    src e ∈ vs ∧ dst e ∈ vs := by
  induction walk with
  | start => simp at he
  | extend prev _ _ _ _ ends ih =>
    rcases List.mem_append.mp he with earlier | last
    · obtain ⟨l, r⟩ := ih earlier
      exact ⟨List.mem_append.mpr (Or.inl l), List.mem_append.mpr (Or.inl r)⟩
    · have eq := List.mem_singleton.mp last
      subst e
      have tail := last_mem prev
      rcases ends with ⟨l, r⟩ | ⟨l, r⟩ <;> simp [l, r, tail]

theorem edge_simple (walk : Walk src dst S X F s t vs ds) (simple : vs.Nodup) :
    ds.Nodup := by
  induction walk with
  | start => exact List.nodup_nil
  | extend prev _ _ _ _ ends ih =>
    obtain ⟨nd, fresh⟩ := ParityModel.Network.nodup_last.mp simple
    refine ParityModel.Network.nodup_last.mpr ⟨ih nd, ?_⟩
    intro earlier
    obtain ⟨l, r⟩ := endpoints prev earlier
    rcases ends with ⟨_, eq⟩ | ⟨eq, _⟩
    · exact fresh (eq ▸ r)
    · exact fresh (eq ▸ l)

theorem only_empty (walk : Walk src dst S X F s t vs ds) (simple : vs.Nodup)
    (eq : t = s) : ds = [] := by
  cases walk with
  | start => rfl
  | extend prev _ _ _ _ _ =>
    have fresh := (ParityModel.Network.nodup_last.mp simple).2
    rw [eq] at fresh
    exact False.elim (fresh (first_mem prev))

theorem answer_self (live : s ∉ X) :
    Answer src dst S X F s s p ↔ p = 0 := by
  constructor
  · rintro ⟨_, _, walk, nd, _, bit⟩
    rw [only_empty walk nd rfl] at bit
    exact bit.symm
  · intro eq
    subst p
    exact ⟨[s], [], .start live, by simp, List.nodup_nil, rfl⟩

/-- An exact-length witness, retaining the two simplicity checks. -/
def Length (src dst : E → V) (S : E → Prop) (X : List V) (F : List E)
    (s t : V) (n : Nat) : Prop :=
  ∃ (vs : List V) (ds : List E), Walk src dst S X F s t vs ds ∧
    vs.Nodup ∧ ds.Nodup ∧ ds.length = n

theorem Length.of_walk (walk : Walk src dst S X F s t vs ds)
    (nd : vs.Nodup) (len : ds.length = n) : Length src dst S X F s t n :=
  ⟨vs, ds, walk, nd, edge_simple walk nd, len⟩

theorem Length.answer (h : Length src dst S X F s t n) :
    Answer src dst S X F s t (n % 2) := by
  obtain ⟨ys, es, walk, nd, clean, len⟩ := h
  exact ⟨ys, es, walk, nd, clean, by rw [len]⟩

/-! ## Changing the representatives on a surviving support -/

/-- Each new step chooses an identity surviving in T. Vertex simplicity
ensures the chosen identities are automatically distinct. -/
theorem Covers.lift (cover : Covers src dst S T X F)
    (path : Walk src dst S X F s t vs ds) (nd : vs.Nodup) :
    ∃ es : List E, Walk src dst T X F s t vs es ∧ es.length = ds.length := by
  induction path with
  | start live => exact ⟨[], .start live, rfl⟩
  | @extend u v _ _ g prev left right keep live ends ih =>
    obtain ⟨simple, fresh⟩ := ParityModel.Network.nodup_last.mp nd
    obtain ⟨es, walk, len⟩ := ih simple
    have next := cover u v ⟨left, right,
      fun eq => fresh (eq ▸ last_mem prev), g, keep, live, ends⟩
    obtain ⟨e, chosen, survives, joins⟩ := next.edge
    exact ⟨es ++ [e], .extend walk left right chosen survives joins, by simp [len]⟩

theorem Covers.length (cover : Covers src dst S T X F)
    (h : Length src dst S X F s t n) : Length src dst T X F s t n := by
  obtain ⟨_, _, path, nd, _, len⟩ := h
  obtain ⟨_, walk, eq⟩ := cover.lift path nd
  exact Length.of_walk walk nd (eq.trans len)

theorem Covers.answer (cover : Covers src dst S T X F)
    (h : Answer src dst S X F s t p) : Answer src dst T X F s t p := by
  obtain ⟨ys, es, path, nd, _, bit⟩ := h
  obtain ⟨zs, walk, eq⟩ := cover.lift path nd
  exact ⟨ys, zs, walk, nd, edge_simple walk nd, by rw [eq, bit]⟩

theorem SameSupport.answer_iff (same : SameSupport src dst S T X F) :
    Answer src dst S X F s t p ↔ Answer src dst T X F s t p := by
  have reverse : Covers src dst T S X F := fun x y => (same x y).mpr
  exact ⟨same.covers.answer, reverse.answer⟩

theorem SameSupport.length_iff (same : SameSupport src dst S T X F) :
    Length src dst S X F s t n ↔ Length src dst T X F s t n := by
  have reverse : Covers src dst T S X F := fun x y => (same x y).mpr
  exact ⟨same.covers.length, reverse.length⟩

/-! ## Two and one or three edges -/

theorem Adj.one (h : Adj src dst S X F s t) : Length src dst S X F s t 1 := by
  obtain ⟨e, keep, live, ends⟩ := h.edge
  have path : Walk src dst S X F s t [s,t] [e] :=
    .extend (ys := [s]) (ds := []) (e := e) (.start h.left) h.left h.right keep live ends
  exact Length.of_walk path (by simp [h.ne]) rfl

theorem two (a : Adj src dst S X F s u) (b : Adj src dst S X F u t) (ne : s ≠ t) :
    Length src dst S X F s t 2 := by
  obtain ⟨e, ke, le, je⟩ := a.edge
  obtain ⟨g, kg, lg, jg⟩ := b.edge
  have first : Walk src dst S X F s u [s,u] [e] :=
    .extend (ys := [s]) (ds := []) (e := e) (.start a.left) a.left a.right ke le je
  have path : Walk src dst S X F s t [s,u,t] [e,g] :=
    .extend (ys := [s,u]) (ds := [e]) (e := g) first b.left b.right kg lg jg
  exact Length.of_walk path (by simp [a.ne, ne, b.ne]) rfl

theorem three (a : Adj src dst S X F s u) (b : Adj src dst S X F u v)
    (c : Adj src dst S X F v t) (sv : s ≠ v) (st : s ≠ t) (ut : u ≠ t) :
    Length src dst S X F s t 3 := by
  obtain ⟨e, ke, le, je⟩ := a.edge
  obtain ⟨g, kg, lg, jg⟩ := b.edge
  obtain ⟨h, kh, lh, jh⟩ := c.edge
  have first : Walk src dst S X F s u [s,u] [e] :=
    .extend (ys := [s]) (ds := []) (e := e) (.start a.left) a.left a.right ke le je
  have second : Walk src dst S X F s v [s,u,v] [e,g] :=
    .extend (ys := [s,u]) (ds := [e]) (e := g) first b.left b.right kg lg jg
  have path : Walk src dst S X F s t [s,u,v,t] [e,g,h] :=
    .extend (ys := [s,u,v]) (ds := [e,g]) (e := h) second c.left c.right kh lh jh
  exact Length.of_walk path (by simp [a.ne, b.ne, c.ne, sv, st, ut]) rfl

/-- For the second common neighbor, coincidence with t gives the direct
edge. Otherwise all four vertices of the three-step path are distinct. -/
theorem Common.short (common : Common src dst S X F) (hs : s ∉ X) (ht : t ∉ X)
    (ne : s ≠ t) :
    Length src dst S X F s t 2 ∧
      (Length src dst S X F s t 1 ∨ Length src dst S X F s t 3) := by
  obtain ⟨u, su, tu⟩ := common s t hs ht ne
  refine ⟨two su tu.symm ne, ?_⟩
  obtain ⟨v, sv, uv⟩ := common s u hs su.right su.ne
  by_cases same : v = t
  · subst v
    exact Or.inl sv.one
  · exact Or.inr (three sv uv.symm tu.symm su.ne ne same)

theorem Common.both (common : Common src dst S X F) (hs : s ∉ X) (ht : t ∉ X)
    (ne : s ≠ t) : Answer src dst S X F s t 0 ∧ Answer src dst S X F s t 1 := by
  obtain ⟨even, odd⟩ := common.short hs ht ne
  refine ⟨even.answer, ?_⟩
  rcases odd with direct | longer
  · exact direct.answer
  · exact longer.answer

theorem Common.answer (common : Common src dst S X F) (hs : s ∉ X) (ht : t ∉ X)
    (ne : s ≠ t) (bit : p < 2) : Answer src dst S X F s t p := by
  have both := common.both hs ht ne
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
  · exact both.1
  · exact both.2

/-! ## The alternative is per failure record, before the query -/

theorem transfer_answer (alternative : Covers src dst S T X F ∨ Common src dst T X F)
    (hs : s ∉ X) (ht : t ∉ X) (h : Answer src dst S X F s t p) :
    Answer src dst T X F s t p := by
  rcases alternative with cover | common
  · exact cover.answer h
  · by_cases eq : s = t
    · subst t
      exact (answer_self hs).mpr ((answer_self hs).mp h)
    · exact common.answer hs ht eq (answer_lt h)

theorem answer_full (h : Answer src dst S X F s t p) :
    Answer src dst (fun _ => True) X F s t p := by
  have cover : Covers src dst S (fun _ => True) X F := covers_of_subset (fun _ _ => trivial)
  exact cover.answer h

/-- All failures are drawn from the original graph. In particular, F may
include identities that do not belong to either candidate list. -/
theorem transfer (base : Good src dst f old)
    (records : ∀ (X : List V) (F : List E), X.Nodup → F.Nodup → X.length + F.length ≤ f →
      Covers src dst (fun e => e ∈ old) (fun e => e ∈ out) X F ∨
      Common src dst (fun e => e ∈ out) X F) :
    Good src dst f out := by
  intro X F nx nf budget s t hs ht p bit
  constructor
  · intro h
    have prior := (base X F nx nf budget s t hs ht p bit).mp h
    exact transfer_answer (records X F nx nf budget) hs ht prior
  · exact answer_full

theorem good_of_cover_or_common
    (records : ∀ (X : List V) (F : List E), X.Nodup → F.Nodup → X.length + F.length ≤ f →
      Covers src dst (fun _ => True) (fun e => e ∈ out) X F ∨
      Common src dst (fun e => e ∈ out) X F) :
    Good src dst f out := by
  intro X F nx nf budget s t hs ht p _
  exact ⟨transfer_answer (records X F nx nf budget) hs ht, answer_full⟩

theorem good_of_same_or_common
    (records : ∀ (X : List V) (F : List E), X.Nodup → F.Nodup → X.length + F.length ≤ f →
      SameSupport src dst (fun _ => True) (fun e => e ∈ out) X F ∨
      Common src dst (fun e => e ∈ out) X F) :
    Good src dst f out := by
  apply good_of_cover_or_common
  intro X F nx nf budget
  rcases records X F nx nf budget with same | common
  · exact Or.inl same.covers
  · exact Or.inr common

theorem good_of_common
    (records : ∀ (X : List V) (F : List E), X.Nodup → F.Nodup → X.length + F.length ≤ f →
      Common src dst (fun e => e ∈ out) X F) :
    Good src dst f out :=
  good_of_cover_or_common (fun X F nx nf h => Or.inr (records X F nx nf h))

/-- It suffices to establish the all-pairs common-neighbor property only
when a particular surviving adjacency in S has disappeared in T. -/
theorem cover_or_common_of_loss
    (loss : ∀ x y, Adj src dst S X F x y → ¬ Adj src dst T X F x y →
      Common src dst T X F) :
    Covers src dst S T X F ∨ Common src dst T X F := by
  by_cases found : Common src dst T X F
  · exact Or.inr found
  · refine Or.inl ?_
    intro x y oldEdge
    exact Classical.byContradiction (fun miss => found (loss x y oldEdge miss))

theorem transfer_on_loss (base : Good src dst f old)
    (loss : ∀ (X : List V) (F : List E), X.Nodup → F.Nodup → X.length + F.length ≤ f →
      ∀ x y, Adj src dst (fun e => e ∈ old) X F x y →
        ¬ Adj src dst (fun e => e ∈ out) X F x y → Common src dst (fun e => e ∈ out) X F) :
    Good src dst f out :=
  transfer base (fun X F nx nf h => cover_or_common_of_loss (loss X F nx nf h))

theorem good_on_loss
    (loss : ∀ (X : List V) (F : List E), X.Nodup → F.Nodup → X.length + F.length ≤ f →
      ∀ x y, Adj src dst (fun _ => True) X F x y →
        ¬ Adj src dst (fun e => e ∈ out) X F x y → Common src dst (fun e => e ∈ out) X F) :
    Good src dst f out :=
  good_of_cover_or_common (fun X F nx nf h => cover_or_common_of_loss (loss X F nx nf h))

/-! ## Interfaces in terms of original edge witnesses -/

theorem covers_iff :
    Covers src dst S T X F ↔
      ∀ x y, x ∉ X → y ∉ X → x ≠ y →
        ∀ e, S e → e ∉ F → Joins src dst e x y →
          ∃ g, T g ∧ g ∉ F ∧ Joins src dst g x y := by
  constructor
  · intro cover x y hx hy ne e he live joins
    exact (cover x y ⟨hx, hy, ne, e, he, live, joins⟩).edge
  · intro lift x y oldEdge
    obtain ⟨e, he, live, joins⟩ := oldEdge.edge
    exact ⟨oldEdge.left, oldEdge.right, oldEdge.ne,
      lift x y oldEdge.left oldEdge.right oldEdge.ne e he live joins⟩

theorem common_iff :
    Common src dst S X F ↔
      ∀ x y, x ∉ X → y ∉ X → x ≠ y →
        ∃ z, z ∉ X ∧ x ≠ z ∧ y ≠ z ∧
          (∃ e, S e ∧ e ∉ F ∧ Joins src dst e x z) ∧
          (∃ g, S g ∧ g ∉ F ∧ Joins src dst g y z) := by
  constructor
  · intro common x y hx hy ne
    obtain ⟨z, l, r⟩ := common x y hx hy ne
    exact ⟨z, l.right, l.ne, r.ne, l.edge, r.edge⟩
  · intro witness x y hx hy ne
    obtain ⟨z, hz, xz, yz, l, r⟩ := witness x y hx hy ne
    exact ⟨z, ⟨hx, hz, xz, l⟩, ⟨hy, hz, yz, r⟩⟩

end ParityCommon
end
