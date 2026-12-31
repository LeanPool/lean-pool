/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import Std

/-!
# A clique and an induced matching give a weakly chordal graph

The vertices outside the clique may include isolated vertices of the
induced matching. There are no restrictions on edges across the partition
and no finiteness hypothesis on the ambient graph.
-/

@[expose] public section
namespace SunWeak

variable {V : Type u} {E F : V → V → Prop} {B : V → Prop} {k : Nat}

/-- A simple graph with a clique B and maximum degree at most one on its
remaining vertices. The complement of B is implicit in the last field. -/
structure CliqueMatching (E : V → V → Prop) (B : V → Prop) : Prop where
  /-- Adjacency is symmetric. -/
  symm : ∀ x y, E x y → E y x
  /-- No vertex is adjacent to itself. -/
  irrefl : ∀ x, ¬ E x x
  /-- Every two distinct vertices in B are adjacent. -/
  clique : ∀ x y, B x → B y → x ≠ y → E x y
  /-- Each vertex outside B has at most one neighbor outside B. -/
  matching : ∀ x y z, ¬ B x → ¬ B y → ¬ B z → E x y → E x z → y = z

/-- Simple graph complement, excluding loops. -/
def complement (E : V → V → Prop) (x y : V) : Prop := x ≠ y ∧ ¬ E x y

/-- Forward step on the cyclic order, including the wrap from k-1 to 0. -/
def nextTo (i j : Fin k) : Prop :=
  i.val + 1 = j.val ∨ i.val + 1 = j.val + k

/-- One of the two indices is the cyclic successor of the other. -/
def cycleAdj (i j : Fin k) : Prop := nextTo i j ∨ nextTo j i

/-- An injective enumeration with all and only the edges of a cycle. -/
structure InducedCycle (E : V → V → Prop) (f : Fin k → V) : Prop where
  /-- The induced cycle has at least three vertices. -/
  size : 3 ≤ k
  /-- Distinct positions in the cycle represent distinct vertices. -/
  inj : ∀ i j, f i = f j → i = j
  /-- The enumerated vertices are adjacent exactly when their indices are cyclic neighbors. -/
  edges : ∀ i j, E (f i) (f j) ↔ cycleAdj i j

/-- The graph has no induced cycle of length at least five. -/
def NoLongHole (E : V → V → Prop) : Prop :=
  ∀ k : Nat, 5 ≤ k → ∀ f : Fin k → V, ¬ InducedCycle E f

/-- The graph and its loopless complement have no induced cycles of length five or more. -/
def WeaklyChordal (E : V → V → Prop) : Prop :=
  NoLongHole E ∧ NoLongHole (complement E)

private def shift (s i : Fin k) : Fin k :=
  ⟨if s.val + i.val < k then s.val + i.val else s.val + i.val - k,
    by split <;> omega⟩

private theorem shift_val (s i : Fin k) :
    (shift s i).val = s.val + i.val ∨ (shift s i).val + k = s.val + i.val := by
  simp only [shift]
  split <;> omega

private theorem shift_next (s i j : Fin k) :
    nextTo (shift s i) (shift s j) ↔ nextTo i j := by
  have hi := shift_val s i
  have hj := shift_val s j
  unfold nextTo
  omega

/-- Rotate a cycle to begin at any specified vertex of its enumeration. -/
theorem InducedCycle.rebase {f : Fin k → V} (c : InducedCycle F f) (s : Fin k) :
    ∃ g : Fin k → V, InducedCycle F g ∧ g ⟨0, by have := c.size; omega⟩ = f s := by
  refine ⟨fun i => f (shift s i), ⟨c.size, ?_, ?_⟩, ?_⟩
  · intro i j he
    have heq := congrArg Fin.val (c.inj _ _ he)
    have hi := shift_val s i
    have hj := shift_val s j
    apply Fin.ext
    omega
  · intro i j
    exact (c.edges (shift s i) (shift s j)).trans
      (or_congr (shift_next s i j) (shift_next s j i))
  · apply congrArg f
    apply Fin.ext
    simp [shift, s.isLt]

private theorem distinct {f : Fin k → V} (c : InducedCycle F f)
    (i j : Fin k) (h : i ≠ j) : f i ≠ f j :=
  fun e => h (c.inj i j e)

/-- Two distinct neighbours of an outside vertex cannot both be outside. -/
private theorem third (H : CliqueMatching E B) {x y z : V} (hne : y ≠ z)
    (exy : E x y) (exz : E x z) (hx : ¬ B x) (hy : ¬ B y) : B z :=
  Classical.byContradiction fun hz => hne (H.matching x y z hx hy hz exy exz)

/-- A fork in the original graph on the cycle vertices meets the clique.
The cycle itself may be in either graph. -/
private theorem rooted (H : CliqueMatching E B) {f : Fin k → V}
    (c : InducedCycle F f) (i j l : Fin k) (hne : j ≠ l)
    (eij : E (f i) (f j)) (eil : E (f i) (f l)) :
    ∃ g : Fin k → V, InducedCycle F g ∧ B (g ⟨0, by have := c.size; omega⟩) := by
  have hit : ∃ s, B (f s) := by
    by_cases hi : B (f i)
    · exact ⟨i, hi⟩
    by_cases hj : B (f j)
    · exact ⟨j, hj⟩
    exact ⟨l, third H (distinct c j l hne) eij eil hi hj⟩
  obtain ⟨s, hs⟩ := hit
  obtain ⟨g, cg, eg⟩ := c.rebase s
  exact ⟨g, cg, eg.symm ▸ hs⟩

/-- In the host, positions 2 and 3 are outside B once 0 is in B.
The path 1,2,3 forces 1 into B, and 2,3,4 then forces 4 into B.
Positions 1 and 4 are nonconsecutive even when k = 5. -/
theorem CliqueMatching.noLongHole (H : CliqueMatching E B) : NoLongHole E := by
  intro k hk f c
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  let d : Fin k := ⟨2, by omega⟩
  let e : Fin k := ⟨3, by omega⟩
  let t : Fin k := ⟨4, by omega⟩
  have va : a.val = 0 := rfl
  have vb : b.val = 1 := rfl
  have vd : d.val = 2 := rfl
  have ve : e.val = 3 := rfl
  have vt : t.val = 4 := rfl
  obtain ⟨g, cg, ha⟩ := rooted H c b a d (by omega)
    ((c.edges b a).mpr (by unfold cycleAdj nextTo; omega))
    ((c.edges b d).mpr (by unfold cycleAdj nextTo; omega))
  change B (g a) at ha
  have outside (i j : Fin k) (hi : B (g i)) (hne : i ≠ j)
      (hn : ¬ cycleAdj i j) : ¬ B (g j) :=
    fun hj => hn ((cg.edges i j).mp (H.clique _ _ hi hj (distinct cg i j hne)))
  have hd := outside a d ha (by omega) (by unfold cycleAdj nextTo; omega)
  have he := outside a e ha (by omega) (by unfold cycleAdj nextTo; omega)
  have hb := third H (distinct cg e b (by omega))
    ((cg.edges d e).mpr (by unfold cycleAdj nextTo; omega))
    ((cg.edges d b).mpr (by unfold cycleAdj nextTo; omega)) hd he
  have ht := third H (distinct cg d t (by omega))
    ((cg.edges e d).mpr (by unfold cycleAdj nextTo; omega))
    ((cg.edges e t).mpr (by unfold cycleAdj nextTo; omega)) he hd
  exact outside b t hb (by omega) (by unfold cycleAdj nextTo; omega) ht

private theorem hostEdge {f : Fin k → V} (c : InducedCycle (complement E) f)
    (i j : Fin k) (hne : i ≠ j) (hn : ¬ cycleAdj i j) : E (f i) (f j) :=
  Classical.byContradiction fun h =>
    hn ((c.edges i j).mp ⟨distinct c i j hne, h⟩)

/-- In the complement, the neighbours -1 and 1 of a clique vertex 0
lie outside B. They form a matched pair in the host. Then -1 cannot
have another outside neighbour 2 in the host, nor can 1 have another
outside neighbour 3. This puts two consecutive vertices 2,3 in B. -/
theorem CliqueMatching.noLongAntihole (H : CliqueMatching E B) :
    NoLongHole (complement E) := by
  intro k hk f c
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  let d : Fin k := ⟨2, by omega⟩
  let e : Fin k := ⟨3, by omega⟩
  let p : Fin k := ⟨k - 1, by omega⟩
  have va : a.val = 0 := rfl
  have vb : b.val = 1 := rfl
  have vd : d.val = 2 := rfl
  have ve : e.val = 3 := rfl
  have vp : p.val = k - 1 := rfl
  obtain ⟨g, cg, ha⟩ := rooted H c a d e (by omega)
    (hostEdge c a d (by omega) (by unfold cycleAdj nextTo; omega))
    (hostEdge c a e (by omega) (by unfold cycleAdj nextTo; omega))
  change B (g a) at ha
  have outside (i j : Fin k) (hi : B (g i)) (h : cycleAdj i j) : ¬ B (g j) := by
    have hcomp := (cg.edges i j).mpr h
    exact fun hj => hcomp.2 (H.clique _ _ hi hj hcomp.1)
  have hp := outside a p ha (by unfold cycleAdj nextTo; omega)
  have hb := outside a b ha (by unfold cycleAdj nextTo; omega)
  have hpb := hostEdge cg p b (by omega) (by unfold cycleAdj nextTo; omega)
  have hd := third H (distinct cg b d (by omega)) hpb
    (hostEdge cg p d (by omega) (by unfold cycleAdj nextTo; omega)) hp hb
  have he := third H (distinct cg p e (by omega)) (H.symm _ _ hpb)
    (hostEdge cg b e (by omega) (by unfold cycleAdj nextTo; omega)) hb hp
  exact outside d e hd (by unfold cycleAdj nextTo; omega) he

/-- A clique plus a matching, with arbitrary edges between the two parts,
has neither an induced cycle nor an induced anticycle of length at least 5. -/
theorem CliqueMatching.weaklyChordal (H : CliqueMatching E B) : WeaklyChordal E :=
  ⟨H.noLongHole, H.noLongAntihole⟩

end SunWeak
