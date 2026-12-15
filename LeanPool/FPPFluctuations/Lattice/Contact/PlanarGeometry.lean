/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Planar.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
import LeanPool.FPPFluctuations.Lattice.Planar.Adjacency
import LeanPool.FPPFluctuations.Lattice.Planar.Rectangle
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.FinCases

/-! Exterior connections and truncation of the three arms in the contact argument. -/

@[expose] public section

open Set

namespace FPPLattice

open CurvatureVariance SimpleGraph

/-- Two walks from the same face into the two balls. The exterior connection is constructed
from the two start ordinates. -/
structure ContactArm (N : ℤ) where
  /-- Column of the two initial arm vertices. -/
  face : ℤ
  /-- Column used to delimit the allowed arm region. -/
  exterior : ℤ
  /-- Starting height of the left arm at the face. -/
  i : ℤ
  /-- Starting height of the right arm at the face. -/
  j : ℤ
  /-- Endpoint of the left arm. -/
  p : Vertex 1
  /-- Endpoint of the right arm. -/
  q : Vertex 1
  /-- Lattice walk from height `i` at the face to `p`. -/
  left : (latticeGraph 1).Walk (vtx face i) p
  /-- Lattice walk from height `j` at the face to `q`. -/
  right : (latticeGraph 1).Walk (vtx face j) q
  left_strip : ∀ x ∈ left.support, InStrip 0 N x
  right_strip : ∀ x ∈ right.support, InStrip 0 N x
  face_exterior : (face = 0 ∧ exterior = -1) ∨ (face = N ∧ exterior = N + 1)

namespace ContactArm

variable {N : ℤ}

/-- The supports before truncation, within the strip. -/
def inside (A : ContactArm N) : Set (Vertex 1) :=
  {x | x ∈ A.left.support ∨ x ∈ A.right.support}

/-- The exterior column segment connecting the two extended starts. -/
def outside (A : ContactArm N) : Set (Vertex 1) :=
  vtx A.exterior '' Icc (min A.i A.j) (max A.i A.j)

private theorem outside_mem (A : ContactArm N) {y : ℤ} (hy : y ∈ Icc (min A.i A.j) (max A.i A.j)) :
    vtx A.exterior y ∈ A.outside :=
  ⟨y, hy, rfl⟩

private theorem outside_col (A : ContactArm N) {x : Vertex 1} (hx : x ∈ A.outside) :
    x.1 = A.exterior := by
  obtain ⟨y, _, rfl⟩ := hx
  rfl

private theorem outside_not_strip (A : ContactArm N) {x : Vertex 1} (hx : x ∈ A.outside) :
    ¬ InStrip 0 N x := by
  have hc := A.outside_col hx
  rintro ⟨hl, hu⟩
  rcases A.face_exterior with ⟨_, he⟩ | ⟨_, he⟩ <;> omega

private theorem inside_strip (A : ContactArm N) {x : Vertex 1} (hx : x ∈ A.inside) :
    InStrip 0 N x :=
  hx.elim (A.left_strip x) (A.right_strip x)

theorem outside_disjoint_of_exterior_ne {A B : ContactArm N} (h : A.exterior ≠ B.exterior) :
    Disjoint A.outside B.outside :=
  Set.disjoint_left.mpr fun _ hA hB => h ((A.outside_col hA).symm.trans (B.outside_col hB))

theorem outside_disjoint_of_max_lt_min {A B : ContactArm N}
    (h : max A.i A.j < min B.i B.j) : Disjoint A.outside B.outside := by
  apply Set.disjoint_left.mpr
  rintro x ⟨y, hy, rfl⟩ ⟨z, hz, he⟩
  have hyz : y = z := (congrArg vtxY he).symm
  exact h.not_ge (hz.1.trans (hyz ▸ hy.2))

private theorem exterior_adj (A : ContactArm N) (y : ℤ) :
    (latticeGraph 1).Adj (vtx A.exterior y) (vtx A.face y) := by
  rw [latticeGraph_adj_iff]
  change |A.exterior - A.face| + |y - y| = 1
  rcases A.face_exterior with ⟨hf, he⟩ | ⟨hf, he⟩ <;> rw [he, hf] <;> simp [show N + 1 - N = 1 by
  omega]

private theorem column_walk_up (a i : ℤ) (n : ℕ) :
    ∃ w : (latticeGraph 1).Walk (vtx a i) (vtx a (i + n)),
      ∀ x ∈ w.support, x ∈ vtx a '' Icc i (i + n) := by
  induction n with
  | zero =>
    have he : i + (0 : ℕ) = i := by simp
    let w : (latticeGraph 1).Walk (vtx a i) (vtx a i) := .nil
    refine ⟨w.copy rfl (congrArg (vtx a) he.symm), ?_⟩
    intro x hx
    have hx' : x ∈ w.support := by simpa only [Walk.support_copy] using hx
    exact ⟨i, ⟨le_rfl, by rw [he]⟩, (Walk.mem_support_nil_iff.mp hx').symm⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    have ha : (latticeGraph 1).Adj (vtx a (i + n)) (vtx a (i + (n + 1 : ℕ))) := by
      rw [latticeGraph_adj_iff]
      change |a - a| + |(i + n) - (i + (n + 1 : ℕ))| = 1
      rw [show (i + n : ℤ) - (i + (n + 1 : ℕ)) = -1 by omega]
      simp
    refine ⟨w.append ha.toWalk, ?_⟩
    intro x hx
    rw [Walk.support_append] at hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := hw x hx
      exact ⟨y, ⟨hy.1, by have := hy.2; omega⟩, rfl⟩
    · simp only [Adj.support_toWalk, List.tail_cons, List.mem_singleton] at hx
      exact ⟨_, ⟨by omega, le_rfl⟩, hx.symm⟩

private theorem column_walk (a i j : ℤ) :
    ∃ w : (latticeGraph 1).Walk (vtx a i) (vtx a j),
      ∀ x ∈ w.support, x ∈ vtx a '' Icc (min i j) (max i j) := by
  have up (s t : ℤ) (hst : s ≤ t) :
      ∃ w : (latticeGraph 1).Walk (vtx a s) (vtx a t),
        ∀ x ∈ w.support, x ∈ vtx a '' Icc s t := by
    have he : s + (Int.toNat (t - s) : ℤ) = t := by omega
    obtain ⟨w, hw⟩ := column_walk_up a s (t - s).toNat
    refine ⟨w.copy rfl (congrArg (vtx a) he), ?_⟩
    intro x hx
    have hx' := hw x (by simpa only [Walk.support_copy] using hx)
    rwa [he] at hx'
  rcases le_total i j with hij | hji
  · simpa only [min_eq_left hij, max_eq_right hij] using up i j hij
  · obtain ⟨w, hw⟩ := up j i hji
    refine ⟨w.reverse, ?_⟩
    simpa only [Walk.support_reverse, List.mem_reverse, min_eq_right hji, max_eq_left hji] using hw

private theorem walks_from_exterior (A : ContactArm N) :
    (∃ w : (latticeGraph 1).Walk (vtx A.exterior A.i) A.p,
      ∀ x ∈ w.support, x ∈ {z | z ∈ A.left.support} ∪ A.outside) ∧
    (∃ w : (latticeGraph 1).Walk (vtx A.exterior A.i) A.q,
      ∀ x ∈ w.support, x ∈ {z | z ∈ A.right.support} ∪ A.outside) := by
  have hi := A.outside_mem (y := A.i) ⟨min_le_left _ _, le_max_left _ _⟩
  refine ⟨⟨.cons (A.exterior_adj A.i) A.left, ?_⟩, ?_⟩
  · intro x hx
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inr hi
    · exact Or.inl hx
  · obtain ⟨w, hw⟩ := column_walk A.exterior A.i A.j
    refine ⟨w.append (.cons (A.exterior_adj A.j) A.right), ?_⟩
    intro x hx
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.mem_append] at hx
    exact hx.elim (fun h => Or.inr (hw x h)) (fun h => Or.inl h)

private def component (A : ContactArm N) (B : Set (Vertex 1)) : Set (Vertex 1) :=
  {x | ∃ w : (latticeGraph 1).Walk (vtx A.exterior A.i) x,
    ∀ z ∈ w.support, z ∈ (A.inside ∪ A.outside) \ B}

private theorem component_subset (A : ContactArm N) (B : Set (Vertex 1)) :
    A.component B ⊆ (A.inside ∪ A.outside) \ B :=
  fun _ ⟨w, hw⟩ => hw _ w.end_mem_support

private theorem component_connected (A : ContactArm N) (B : Set (Vertex 1)) :
    IsWalkConnected (A.component B) := by
  classical
  rintro x ⟨u, hu⟩ y ⟨v, hv⟩
  refine ⟨u.reverse.append v, ?_⟩
  intro z hz
  rw [Walk.support_append, List.mem_append, Walk.support_reverse, List.mem_reverse] at hz
  rcases hz with hz | hz
  · exact ⟨u.takeUntil z hz, fun w hw => hu w (u.support_takeUntil_subset_support hz hw)⟩
  · have hz' := List.mem_of_mem_tail hz
    exact ⟨v.takeUntil z hz', fun w hw => hv w (v.support_takeUntil_subset_support hz' hw)⟩

private theorem exists_adj_before_entry {E B : Set (Vertex 1)} {u v : Vertex 1}
    (w : (latticeGraph 1).Walk u v) (hw : ∀ z ∈ w.support, z ∈ E)
    (hu : u ∉ B) (hv : v ∈ B) :
    ∃ x y, y ∈ B ∧ (latticeGraph 1).Adj x y ∧
      ∃ w' : (latticeGraph 1).Walk u x, ∀ z ∈ w'.support, z ∈ E \ B := by
  induction w with
  | nil => exact (hu hv).elim
  | @cons u t v e w ih =>
    by_cases ht : t ∈ B
    · exact ⟨u, t, ht, e, .nil, fun z hz => by
        rw [Walk.mem_support_nil_iff.mp hz]
        exact ⟨hw u (Walk.start_mem_support _), hu⟩⟩
    · obtain ⟨x, y, hy, hxy, w', hw'⟩ := ih
        (fun z hz => hw z (Walk.support_subset_support_cons w e hz)) ht hv
      refine ⟨x, y, hy, hxy, .cons e w', ?_⟩
      intro z hz
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨hw _ (Walk.start_mem_support _), hu⟩
      · exact hw' z hz

private theorem component_adj (A : ContactArm N) {B C : Set (Vertex 1)}
    (hB : B ⊆ {x | InStrip 0 N x}) (hC : C ⊆ {x | InStrip 0 N x})
    (hp : A.p ∈ B) (hq : A.q ∈ C)
    (hl : Disjoint {x | x ∈ A.left.support} C)
    (hr : Disjoint {x | x ∈ A.right.support} B) :
    IsAdjSets (A.component (B ∪ C)) B ∧ IsAdjSets (A.component (B ∪ C)) C := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := A.walks_from_exterior
  have hi := A.outside_mem (y := A.i) ⟨min_le_left _ _, le_max_left _ _⟩
  have hs : vtx A.exterior A.i ∉ B ∪ C :=
    fun h => A.outside_not_strip hi (h.elim (fun h => hB h) (fun h => hC h))
  obtain ⟨x, y, hy, hxy, w, hw⟩ := exists_adj_before_entry (B := B) u hu (fun h => hs (Or.inl h)) hp
  obtain ⟨x', y', hy', hxy', w', hw'⟩ := exists_adj_before_entry (B := C) v hv (fun h => hs (Or.inr
  h)) hq
  refine ⟨⟨x, ⟨w, ?_⟩, y, hy, hxy⟩, ⟨x', ⟨w', ?_⟩, y', hy', hxy'⟩⟩
  · intro z hz
    obtain ⟨hz, hn⟩ := hw z hz
    exact ⟨hz.elim (fun h => Or.inl (Or.inl h)) Or.inr, fun h =>
      h.elim hn (fun hCz => hz.elim (fun h => Set.disjoint_left.mp hl h hCz)
        (fun h => A.outside_not_strip h (hC hCz)))⟩
  · intro z hz
    obtain ⟨hz, hn⟩ := hw' z hz
    exact ⟨hz.elim (fun h => Or.inl (Or.inr h)) Or.inr, fun h =>
      h.elim (fun hBz => hz.elim (fun h => Set.disjoint_left.mp hr h hBz)
        (fun h => A.outside_not_strip h (hB hBz))) hn⟩

private theorem component_finite (A : ContactArm N) (S : Set (Vertex 1)) :
    (A.component S).Finite :=
  ((A.left.support.finite_toSet.union A.right.support.finite_toSet).union
    ((finite_Icc _ _).image (vtx A.exterior))).subset fun _ hx => (A.component_subset S hx).1

private theorem component_disjoint {A D : ContactArm N} {S : Set (Vertex 1)}
    (hi : Disjoint (A.inside \ S) (D.inside \ S)) (ho : Disjoint A.outside D.outside) :
    Disjoint (A.component S) (D.component S) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨hx, hxs⟩ := A.component_subset S hx
  obtain ⟨hy, hys⟩ := D.component_subset S hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact Set.disjoint_left.mp hi ⟨hx, hxs⟩ ⟨hy, hys⟩
  · exact D.outside_not_strip hy (A.inside_strip hx)
  · exact A.outside_not_strip hx (D.inside_strip hy)
  · exact Set.disjoint_left.mp ho hx hy

/-- Two strip balls cannot each meet the ends of three separated arms whose exterior
connections reach the left or right boundary. -/
theorem not_three_contact_arms {B C : Set (Vertex 1)} (P : Fin 3 → ContactArm N)
    (hB : B ⊆ {x | InStrip 0 N x}) (hC : C ⊆ {x | InStrip 0 N x})
    (hfB : B.Finite) (hfC : C.Finite) (hcB : IsWalkConnected B) (hcC : IsWalkConnected C)
    (hBC : Disjoint B C) (hp : ∀ i, (P i).p ∈ B) (hq : ∀ i, (P i).q ∈ C)
    (hl : ∀ i, Disjoint {x | x ∈ (P i).left.support} C)
    (hr : ∀ i, Disjoint {x | x ∈ (P i).right.support} B)
    (hi : Pairwise fun i j => Disjoint ((P i).inside \ (B ∪ C)) ((P j).inside \ (B ∪ C)))
    (ho : Pairwise fun i j => Disjoint (P i).outside (P j).outside) : False := by
  let R (i : Fin 3) := (P i).component (B ∪ C)
  let S := (B ∪ C) ∪ ⋃ i, R i
  have hS : S.Finite := (hfB.union hfC).union
    (finite_iUnion fun i => (P i).component_finite (B ∪ C))
  obtain ⟨lo, hlo⟩ := (hS.image vtxY).bddBelow
  obtain ⟨hiY, hhi⟩ := (hS.image vtxY).bddAbove
  have hY (x : Vertex 1) (hx : x ∈ S) : lo ≤ vtxY x ∧ vtxY x ≤ hiY :=
    ⟨hlo ⟨x, hx, rfl⟩, hhi ⟨x, hx, rfl⟩⟩
  have hinner (x : Vertex 1) (hx : InStrip 0 N x) (hxs : x ∈ S) :
      InRect (-1 + 1) (N + 1 - 1) (lo - 1 + 1) (hiY + 1 - 1) x := by
    simpa only [neg_add_cancel, add_sub_cancel_right, sub_add_cancel] using
      (show InRect 0 N lo hiY x from ⟨hx.1, hx.2, (hY x hxs).1, (hY x hxs).2⟩)
  have hadj (i : Fin 3) : IsAdjSets (R i) B ∧ IsAdjSets (R i) C :=
    (P i).component_adj hB hC (hp i) (hq i) (hl i) (hr i)
  refine not_three_arms_rect (-1) (N + 1) (lo - 1) (hiY + 1) B C R hcB hcC
    (fun x hx => hinner x (hB hx) (Or.inl (Or.inl hx)))
    (fun x hx => hinner x (hC hx) (Or.inl (Or.inr hx))) hBC
    (fun i => (P i).component_connected _) ?_
    (fun i j hij => component_disjoint (hi hij) (ho hij)) ?_
    (fun i => (hadj i).1) (fun i => (hadj i).2) ?_
  · intro i x hx
    have hym := hY x (Or.inr (mem_iUnion.mpr ⟨i, hx⟩))
    obtain ⟨hex, _⟩ := (P i).component_subset _ hx
    refine ⟨?_, ?_, by omega, by omega⟩
    all_goals
      rcases hex with hex | hex
      · obtain ⟨_, _⟩ := (P i).inside_strip hex
        omega
      · have hc := (P i).outside_col hex
        have hN : 0 ≤ N := ((P i).left_strip _ (P i).left.start_mem_support).1.trans
          ((P i).left_strip _ (P i).left.start_mem_support).2
        rcases (P i).face_exterior with ⟨_, he⟩ | ⟨_, he⟩ <;> omega
  · exact fun i => Set.disjoint_left.mpr fun x hx => ((P i).component_subset _ hx).2
  · intro i
    let A := P i
    have h := A.outside_mem (y := A.i) ⟨min_le_left _ _, le_max_left _ _⟩
    refine ⟨vtx A.exterior A.i, ⟨.nil, ?_⟩, ?_⟩
    · intro z hz
      rw [Walk.mem_support_nil_iff.mp hz]
      exact ⟨Or.inr h, fun hz => A.outside_not_strip h (hz.elim (fun h => hB h) (fun h => hC h))⟩
    · intro hs
      exact A.outside_not_strip h ⟨by simpa only [neg_add_cancel] using hs.1,
        by simpa only [add_sub_cancel_right] using hs.2.1⟩

end ContactArm
end FPPLattice
