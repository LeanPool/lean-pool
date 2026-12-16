/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Probability.Distributions.SetBernoulli
import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPFluctuations.Lattice.Planar.Defs
import LeanPool.FPPFluctuations.Lattice.Planar.Adjacency
import LeanPool.FPPFluctuations.Planar.ThreeArmsLattice
import LeanPool.FPPFluctuations.Planar.Approx.Lattice
import LeanPool.FPPLimitShape.AhlbergHoffman.Bridge.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-! Extend each arm along a straight outward segment to apply the square three-arms obstruction. -/

public section

namespace FPPLattice

open CurvatureVariance Set
open FPPFluctuations.Planar
open AhlbergHoffman.Bridge (toVertex)

private theorem planar_latConnected_image {S : Set (Vertex 1)} (hS : IsWalkConnected S) :
    LatConnected (toVertex.symm '' S) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨p, hp⟩ := hS x hx y hy
  refine ⟨p.length, fun n => toVertex.symm (p.getVert n), ?_, ?_, ?_, ?_⟩
  · exact congrArg toVertex.symm p.getVert_zero
  · exact congrArg toVertex.symm p.getVert_length
  · intro n _
    exact ⟨_, hp _ (p.getVert_mem_support _), rfl⟩
  · intro n hn
    exact (latticeGraph_adj_iff _ _).mp (p.adj_getVert_succ hn)

private theorem planar_adjacent_images {K B : Set (Vertex 1)} (h : IsAdjSets K B) :
    ∃ x ∈ toVertex.symm '' K, ∃ y ∈ toVertex.symm '' B, LatAdj x y := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, (latticeGraph_adj_iff x y).mp hxy⟩

private def planarRect (a₁ a₂ b₁ b₂ : ℤ) : Set (ℤ × ℤ) :=
  {z | a₁ ≤ z.1 ∧ z.1 ≤ a₂ ∧ b₁ ≤ z.2 ∧ z.2 ≤ b₂}

private def clipRect (a₁ a₂ b₁ b₂ : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  (min a₂ (max a₁ z.1), min b₂ (max b₁ z.2))

private inductive RectFace where
  | left | right | bottom | top

private def onRectFace (a₁ a₂ b₁ b₂ : ℤ) (p : ℤ × ℤ) : RectFace → Prop
  | .left => p.1 = a₁
  | .right => p.1 = a₂
  | .bottom => p.2 = b₁
  | .top => p.2 = b₂

private def outwardPoint (p : ℤ × ℤ) (face : RectFace) (t : ℤ) : ℤ × ℤ :=
  match face with
  | .left => (p.1 - t, p.2)
  | .right => (p.1 + t, p.2)
  | .bottom => (p.1, p.2 - t)
  | .top => (p.1, p.2 + t)

private def outwardLength (N : ℤ) (p : ℤ × ℤ) : RectFace → ℤ
  | .left => N + p.1
  | .right => N - p.1
  | .bottom => N + p.2
  | .top => N - p.2

private theorem exists_rect_face {a₁ a₂ b₁ b₂ : ℤ} {p : ℤ × ℤ}
    (hp : p ∈ planarRect a₁ a₂ b₁ b₂)
    (hb : p ∉ planarRect (a₁ + 1) (a₂ - 1) (b₁ + 1) (b₂ - 1)) :
    ∃ face, onRectFace a₁ a₂ b₁ b₂ p face := by
  change a₁ ≤ p.1 ∧ p.1 ≤ a₂ ∧ b₁ ≤ p.2 ∧ p.2 ≤ b₂ at hp
  change ¬ (a₁ + 1 ≤ p.1 ∧ p.1 ≤ a₂ - 1 ∧ b₁ + 1 ≤ p.2 ∧ p.2 ≤ b₂ - 1) at hb
  by_cases hL : p.1 = a₁
  · exact ⟨.left, hL⟩
  by_cases hR : p.1 = a₂
  · exact ⟨.right, hR⟩
  by_cases hB : p.2 = b₁
  · exact ⟨.bottom, hB⟩
  exact ⟨.top, show p.2 = b₂ by omega⟩

private theorem outward_zero (p : ℤ × ℤ) (face : RectFace) : outwardPoint p face 0 = p := by
  cases face <;> simp [outwardPoint]

private theorem outward_adj (p : ℤ × ℤ) (face : RectFace) (t : ℤ) :
    LatAdj (outwardPoint p face t) (outwardPoint p face (t + 1)) := by
  cases face
  · have h : p.1 - t - (p.1 - (t + 1)) = 1 := by omega
    simp [outwardPoint, LatAdj, h]
  · have h : p.1 + t - (p.1 + (t + 1)) = -1 := by omega
    simp [outwardPoint, LatAdj, h]
  · have h : p.2 - t - (p.2 - (t + 1)) = 1 := by omega
    simp [outwardPoint, LatAdj, h]
  · have h : p.2 + t - (p.2 + (t + 1)) = -1 := by omega
    simp [outwardPoint, LatAdj, h]

private theorem outwardLength_nonneg {N : ℤ} {p : ℤ × ℤ} (hp : p ∈ LatBox N)
    (face : RectFace) : 0 ≤ outwardLength N p face := by
  change |p.1| ≤ N ∧ |p.2| ≤ N at hp
  obtain ⟨hx, hy⟩ := hp
  rw [abs_le] at hx hy
  cases face <;> simp only [outwardLength] <;> omega

private theorem outward_mem_box {N t : ℤ} {p : ℤ × ℤ} (hp : p ∈ LatBox N)
    {face : RectFace} (ht : 0 ≤ t) (hle : t ≤ outwardLength N p face) :
    outwardPoint p face t ∈ LatBox N := by
  change |p.1| ≤ N ∧ |p.2| ≤ N at hp
  obtain ⟨hx, hy⟩ := hp
  rw [abs_le] at hx hy
  change |(outwardPoint p face t).1| ≤ N ∧ |(outwardPoint p face t).2| ≤ N
  simp only [abs_le]
  cases face <;> simp only [outwardPoint, outwardLength] at * <;> omega

private theorem outward_end_not_mem_inner_box (N : ℤ) (p : ℤ × ℤ) (face : RectFace) :
    outwardPoint p face (outwardLength N p face) ∉ LatBox (N - 1) := by
  change ¬ (|(outwardPoint p face _).1| ≤ N - 1 ∧ |(outwardPoint p face _).2| ≤ N - 1)
  simp only [abs_le]
  cases face <;> simp only [outwardPoint, outwardLength] <;> omega

private theorem clipRect_outward {a₁ a₂ b₁ b₂ t : ℤ} {p : ℤ × ℤ} {face : RectFace}
    (hp : p ∈ planarRect a₁ a₂ b₁ b₂) (hface : onRectFace a₁ a₂ b₁ b₂ p face)
    (ht : 0 ≤ t) : clipRect a₁ a₂ b₁ b₂ (outwardPoint p face t) = p := by
  change a₁ ≤ p.1 ∧ p.1 ≤ a₂ ∧ b₁ ≤ p.2 ∧ p.2 ≤ b₂ at hp
  apply Prod.ext
  · cases face <;> simp only [clipRect, outwardPoint, onRectFace] at * <;> omega
  · cases face <;> simp only [clipRect, outwardPoint, onRectFace] at * <;> omega

private theorem outward_eq_of_mem_rect {a₁ a₂ b₁ b₂ t : ℤ} {p : ℤ × ℤ} {face : RectFace}
    (hface : onRectFace a₁ a₂ b₁ b₂ p face)
    (hz : outwardPoint p face t ∈ planarRect a₁ a₂ b₁ b₂) (ht : 0 ≤ t) :
    outwardPoint p face t = p := by
  suffices t = 0 by rw [this, outward_zero]
  change a₁ ≤ (outwardPoint p face t).1 ∧ (outwardPoint p face t).1 ≤ a₂ ∧
    b₁ ≤ (outwardPoint p face t).2 ∧ (outwardPoint p face t).2 ≤ b₂ at hz
  cases face <;> simp only [outwardPoint, onRectFace] at * <;> omega

private def outwardSegment (N : ℤ) (p : ℤ × ℤ) (face : RectFace) : Set (ℤ × ℤ) :=
  {z | ∃ t : ℤ, 0 ≤ t ∧ t ≤ outwardLength N p face ∧ outwardPoint p face t = z}

private theorem planar_connected_union_outwardSegment {N : ℤ} {p : ℤ × ℤ} {face : RectFace}
    {S : Set (ℤ × ℤ)} (hS : LatConnected S) (hp : p ∈ S) :
    LatConnected (S ∪ outwardSegment N p face) := by
  have fromBase : ∀ z ∈ S ∪ outwardSegment N p face,
      ApproxWalk (S ∪ outwardSegment N p face) p z := by
    intro z hz
    rcases hz with hz | ⟨t, ht, htN, rfl⟩
    · exact (show ApproxWalk S p z from hS p hp z hz).mono subset_union_left
    · refine ⟨t.toNat, fun n => outwardPoint p face n, ?_, ?_, ?_, ?_⟩
      · exact outward_zero p face
      · exact congrArg (outwardPoint p face) (Int.toNat_of_nonneg ht)
      · intro n hn
        exact Or.inr ⟨n, Int.natCast_nonneg n, by omega, rfl⟩
      · intro n _
        change LatAdj (outwardPoint p face n) (outwardPoint p face (↑(n + 1) : ℤ))
        rw [Int.natCast_succ]
        exact outward_adj p face n
  intro x hx y hy
  exact (fromBase x hx).symm.trans (fromBase y hy)

/-- **The `K₃,₃` obstruction** (lattice.tex Lemma `planar` l.262; aperture.tex l.237), in a lattice
rectangle: two disjoint walk-connected sets in the open rectangle and three pairwise disjoint
walk-connected sets in the closed rectangle, disjoint from both, each adjacent to both and each
meeting the boundary of the rectangle, do not exist. -/
theorem not_three_arms_rect (a₁ a₂ b₁ b₂ : ℤ) (B₁ B₂ : Set (Vertex 1))
    (K : Fin 3 → Set (Vertex 1)) (hB₁ : IsWalkConnected B₁) (hB₂ : IsWalkConnected B₂)
    (hB₁r : ∀ x ∈ B₁, InRect (a₁ + 1) (a₂ - 1) (b₁ + 1) (b₂ - 1) x)
    (hB₂r : ∀ x ∈ B₂, InRect (a₁ + 1) (a₂ - 1) (b₁ + 1) (b₂ - 1) x) (hB : Disjoint B₁ B₂)
    (hK : ∀ i, IsWalkConnected (K i)) (hKr : ∀ i, ∀ x ∈ K i, InRect a₁ a₂ b₁ b₂ x)
    (hKK : Pairwise fun i j => Disjoint (K i) (K j)) (hKB : ∀ i, Disjoint (K i) (B₁ ∪ B₂))
    (hK₁ : ∀ i, IsAdjSets (K i) B₁) (hK₂ : ∀ i, IsAdjSets (K i) B₂)
    (hKout : ∀ i, ∃ x ∈ K i, ¬ InRect (a₁ + 1) (a₂ - 1) (b₁ + 1) (b₂ - 1) x) : False := by
  let R := planarRect a₁ a₂ b₁ b₂
  let B₁' := toVertex.symm '' B₁
  let B₂' := toVertex.symm '' B₂
  let A (i : Fin 3) := toVertex.symm '' K i
  have hA (i : Fin 3) : A i ⊆ R := by
    rintro _ ⟨x, hx, rfl⟩
    exact hKr i x hx
  have inner_subset (B : Set (Vertex 1))
      (h : ∀ x ∈ B, InRect (a₁ + 1) (a₂ - 1) (b₁ + 1) (b₂ - 1) x) :
      toVertex.symm '' B ⊆ R := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h x hx
    change a₁ ≤ x.1 ∧ x.1 ≤ a₂ ∧ b₁ ≤ vtxY x ∧ vtxY x ≤ b₂
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hR₁ : B₁' ⊆ R := inner_subset B₁ hB₁r
  have hR₂ : B₂' ⊆ R := inner_subset B₂ hB₂r
  have hAA : Pairwise fun i j => Disjoint (A i) (A j) :=
    fun _ _ hij => disjoint_image_of_injective toVertex.symm.injective (hKK hij)
  have hAB (i : Fin 3) : Disjoint (A i) (B₁' ∪ B₂') := by
    change Disjoint (toVertex.symm '' K i) (toVertex.symm '' B₁ ∪ toVertex.symm '' B₂)
    rw [← image_union]
    exact disjoint_image_of_injective toVertex.symm.injective (hKB i)
  choose x hx hxout using hKout
  let p (i : Fin 3) := toVertex.symm (x i)
  have hp (i : Fin 3) : p i ∈ A i := ⟨x i, hx i, rfl⟩
  have hex (i : Fin 3) : ∃ f, onRectFace a₁ a₂ b₁ b₂ (p i) f :=
    exists_rect_face (hA i (hp i)) (hxout i)
  choose face hface using hex
  -- A square centered at the origin suffices, even when the rectangle is not centered.
  let M := max (max |a₁| |a₂|) (max |b₁| |b₂|)
  let N := M + 1
  have hbox : R ⊆ LatBox (N - 1) := by
    intro z hz
    change a₁ ≤ z.1 ∧ z.1 ≤ a₂ ∧ b₁ ≤ z.2 ∧ z.2 ≤ b₂ at hz
    change |z.1| ≤ M + 1 - 1 ∧ |z.2| ≤ M + 1 - 1
    have ha₁ : |a₁| ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    have ha₂ : |a₂| ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    have hb₁ : |b₁| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hb₂ : |b₂| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    rw [abs_le] at ha₁ ha₂ hb₁ hb₂
    simp only [abs_le]
    omega
  have hbox' : R ⊆ LatBox N := by
    intro z hz
    obtain ⟨h₁, h₂⟩ := hbox hz
    exact ⟨h₁.trans (by omega), h₂.trans (by omega)⟩
  let T (i : Fin 3) := outwardSegment N (p i) (face i)
  let A' (i : Fin 3) := A i ∪ T i
  have hbase (i : Fin 3) : p i ∈ R := hA i (hp i)
  have hpoint (i : Fin 3) {z : ℤ × ℤ} (ht : z ∈ T i) (hz : z ∈ R) : z = p i := by
    obtain ⟨t, ht, _, rfl⟩ := ht
    exact outward_eq_of_mem_rect (hface i) hz ht
  have hclip (i : Fin 3) {z : ℤ × ℤ} (ht : z ∈ T i) :
      clipRect a₁ a₂ b₁ b₂ z = p i := by
    obtain ⟨t, ht, _, rfl⟩ := ht
    exact clipRect_outward (hbase i) (hface i) ht
  refine latticeNoThreeArms N B₁' B₂' A' (planar_latConnected_image hB₁)
    (planar_latConnected_image hB₂) (hR₁.trans hbox) (hR₂.trans hbox)
    (disjoint_image_of_injective toVertex.symm.injective hB)
    (fun i => planar_connected_union_outwardSegment (planar_latConnected_image (hK i)) (hp i))
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro i z hz
    rcases hz with hz | ⟨t, ht, hlen, rfl⟩
    · exact hbox' (hA i hz)
    · exact outward_mem_box (hbox' (hbase i)) ht hlen
  · intro i j hij
    apply disjoint_left.mpr
    intro z hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact disjoint_left.mp (hAA hij) hi hj
    · have he := hpoint j hj (hA i hi)
      exact disjoint_left.mp (hAA hij) hi (he.symm ▸ hp j)
    · have he := hpoint i hi (hA j hj)
      exact disjoint_left.mp (hAA hij) (he.symm ▸ hp i) hj
    · have he : p i = p j := (hclip i hi).symm.trans (hclip j hj)
      exact disjoint_left.mp (hAA hij) (hp i) (he.symm ▸ hp j)
  · intro i
    apply disjoint_left.mpr
    intro z hz hzB
    rcases hz with hz | hz
    · exact disjoint_left.mp (hAB i) hz hzB
    · have he := hpoint i hz (hzB.elim (fun h => hR₁ h) (fun h => hR₂ h))
      exact disjoint_left.mp (hAB i) (he.symm ▸ hp i) hzB
  · intro i
    obtain ⟨u, hu, v, hv, h⟩ := planar_adjacent_images (hK₁ i)
    exact ⟨u, Or.inl hu, v, hv, h⟩
  · intro i
    obtain ⟨u, hu, v, hv, h⟩ := planar_adjacent_images (hK₂ i)
    exact ⟨u, Or.inl hu, v, hv, h⟩
  · intro i
    let t := outwardLength N (p i) (face i)
    exact ⟨outwardPoint (p i) (face i) t,
      Or.inr ⟨t, outwardLength_nonneg (hbox' (hbase i)) _, le_rfl, rfl⟩,
      outward_end_not_mem_inner_box N (p i) (face i)⟩

end FPPLattice
