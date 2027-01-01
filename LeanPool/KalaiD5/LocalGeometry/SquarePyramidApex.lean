/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.SquarePyramidFigures

/-!
# No four-polytope has only square-pyramid facets and vertex figures (Steps 4-8)

`PolytopeSet.not_squarePyramid_facets_and_figures`: a four-polytope `X` cannot have both (H1) every
facet a square pyramid (`5` vertices, `5` facets) and (H2) every vertex of label `(1, 1)`. At each
vertex `v` the partner `p v` and the apex facet `G v` with base `B v` are chosen from
`exists_partner_of_label_eq_one` and `exists_apexFacet_base_of_label_eq_one`.
* Step 4: for `x` a vertex of `B w`, `G x ≠ G w` (only the apex of a square pyramid has four
  neighbours inside it), so `p x ∈ G w`, `p x ≠ w`, hence `[x, p x]` is an edge of the square `B w`.
* Step 5: `x` has two neighbours in `B w`, one is `p x`; let `y` be the other.
* Steps 6-7: `y ∈ V(B x) ⊆ N(x)`, and Step 4 at `x` puts `p y ∈ V(B x) ⊆ N(x)`.
* Step 8: `x, y, p y` are distinct and pairwise adjacent in the square `B w`, contradicting
  `not_isEdge_of_ncard_eq_four`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- In a square pyramid only the apex has four neighbours: two vertices with at least four
neighbours each coincide. -/
private theorem eq_of_four_le_ncard_isEdge {K : Set E} (hK : PolytopeSet K)
    (h3 : finrank ℝ (vectorSpan ℝ K) = 3) (h5 : (extremePoints ℝ K).ncard = 5)
    (hf5 : Nat.card {L : Face K // L.rank = 3} = 5) {v v' : E} (hv : v ∈ extremePoints ℝ K)
    (hv' : v' ∈ extremePoints ℝ K) (h : 4 ≤ {u | IsEdge K v u}.ncard)
    (h' : 4 ≤ {u | IsEdge K v' u}.ncard) : v = v' := by
  obtain ⟨B, a, -, -, hBa, -, -, hb⟩ := exists_squarePyramid_base hK h3 h5 hf5
  have key : ∀ u ∈ extremePoints ℝ K, 4 ≤ {z | IsEdge K u z}.ncard → u = a := fun u hu hu4 ↦ by
    by_cases huB : u ∈ (B : Set E)
    · have hu' : u ∈ extremePoints ℝ (B : Set E) := B.isFaceOf.extremePoints_eq ▸ ⟨huB, hu⟩
      have := (hb u hu').1
      rw [natCard_edges_mem_eq_ncard_isEdge hK hu] at this
      omega
    · exact mem_singleton_iff.1 (hBa ▸ (⟨hu, huB⟩ : u ∈ extremePoints ℝ K \ (B : Set E)))
  exact (key v hv h).trans (key v' hv' h').symm

/-- (QA3, Steps 4-8): a polytope of dimension `4` cannot have both (H1) every
facet a square pyramid (`5` vertices, `5` facets) and (H2) every vertex of label `(1, 1)`. -/
theorem not_squarePyramid_facets_and_figures (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    ¬ ((∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard = 5 ∧
        Nat.card {K : Face (G : Set E) // K.rank = 3} = 5) ∧
      ∀ w ∈ extremePoints ℝ X, degreeExcess X w = 1 ∧ facetExcess X w = 1) := by
  classical
  rintro ⟨hfac, hlab⟩
  have hne : X.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, vectorSpan_empty] at h4
    simp at h4
  obtain ⟨w₀, hw₀⟩ := hX.extremePoints_nonempty hne
  have : Nonempty (Face X) := ⟨⟨X, IsFaceOf.self hX.convex⟩⟩
  -- the partner `p v`, the apex facet `G v` and its base `B v` at every vertex `v`
  have hdat' : ∀ v, ∃ (p : E) (G B : Face X), v ∈ extremePoints ℝ X →
      (IsEdge X v p ∧ edgeDefect X (segment ℝ v p) = 1 ∧
        ∀ w', IsEdge X v w' → w' ≠ p → edgeDefect X (segment ℝ v w') = 0) ∧
      (G.rank = 4 ∧ B.rank = 3 ∧ B ≤ G ∧ v ∉ (B : Set E) ∧
        extremePoints ℝ (G : Set E) = insert v (extremePoints ℝ (B : Set E)) ∧
        extremePoints ℝ (B : Set E) = {w' | IsEdge X v w'} \ {p} ∧
        ∀ G' : Face X, G'.rank = 4 → v ∈ (G' : Set E) → G' ≠ G → p ∈ (G' : Set E)) := by
    intro v
    by_cases hv : v ∈ extremePoints ℝ X
    · obtain ⟨hα, hβ⟩ := hlab v hv
      obtain ⟨p, hvp, hp1, hp0⟩ := hX.exists_partner_of_label_eq_one h4 hv hα hβ
      obtain ⟨G, B, hG, hB, hBG, hvB, hVG, h⟩ :=
        hX.exists_apexFacet_base_of_label_eq_one h4 hv hα hβ hfac
      obtain ⟨hVB, hG'⟩ := h p hvp hp1
      exact ⟨p, G, B, fun _ ↦ ⟨⟨hvp, hp1, hp0⟩, hG, hB, hBG, hvB, hVG, hVB, hG'⟩⟩
    · exact ⟨v, ⟨X, IsFaceOf.self hX.convex⟩, ⟨X, IsFaceOf.self hX.convex⟩, fun h ↦ (hv h).elim⟩
  choose p G B hdat using hdat'
  have hBpoly : ∀ v, PolytopeSet (B v : Set E) := fun v ↦ (B v).isFaceOf.polytopeSet hX
  have hGpoly : ∀ v, PolytopeSet (G v : Set E) := fun v ↦ (G v).isFaceOf.polytopeSet hX
  have hB2 : ∀ v ∈ extremePoints ℝ X, finrank ℝ (vectorSpan ℝ (B v : Set E)) = 2 := fun v hv ↦
    (B v).finrank_vectorSpan_of_rank_eq_add_one (hdat v hv).2.2.1
  have hG3 : ∀ v ∈ extremePoints ℝ X, finrank ℝ (vectorSpan ℝ (G v : Set E)) = 3 := fun v hv ↦
    (G v).finrank_vectorSpan_of_rank_eq_add_one (hdat v hv).2.1
  -- a vertex of `B v` is a vertex of `X` lying in `B v`
  have hVB_mem : ∀ v ∈ extremePoints ℝ X, ∀ x ∈ extremePoints ℝ (B v : Set E),
      x ∈ (B v : Set E) ∧ x ∈ extremePoints ℝ X := fun v hv x hx ↦ by
    have h : extremePoints ℝ (B v : Set E) = (B v : Set E) ∩ extremePoints ℝ X :=
      (B v).isFaceOf.extremePoints_eq
    exact (congrArg (x ∈ ·) h).mp hx
  have hVG_mem : ∀ v ∈ extremePoints ℝ X, ∀ x ∈ extremePoints ℝ (G v : Set E),
      x ∈ (G v : Set E) ∧ x ∈ extremePoints ℝ X := fun v hv x hx ↦ by
    have h : extremePoints ℝ (G v : Set E) = (G v : Set E) ∩ extremePoints ℝ X :=
      (G v).isFaceOf.extremePoints_eq
    exact (congrArg (x ∈ ·) h).mp hx
  have hvVG : ∀ v ∈ extremePoints ℝ X, v ∈ extremePoints ℝ (G v : Set E) := fun v hv ↦
    (hdat v hv).2.2.2.2.2.1 ▸ mem_insert _ _
  have hvG : ∀ v ∈ extremePoints ℝ X, v ∈ (G v : Set E) := fun v hv ↦
    (hVG_mem v hv v (hvVG v hv)).1
  have hmemVB : ∀ v ∈ extremePoints ℝ X, ∀ x, x ∈ extremePoints ℝ (B v : Set E) ↔
      IsEdge X v x ∧ x ≠ p v := fun v hv x ↦ by
    rw [(hdat v hv).2.2.2.2.2.2.1]; rfl
  have hB4 : ∀ v ∈ extremePoints ℝ X, (extremePoints ℝ (B v : Set E)).ncard = 4 := fun v hv ↦ by
    have h5 := (hfac (G v) (hdat v hv).2.1).1
    have hvB : v ∉ extremePoints ℝ (B v : Set E) := fun h ↦ (hdat v hv).2.2.2.2.1 (hVB_mem v hv v
    h).1
    rw [(hdat v hv).2.2.2.2.2.1, ncard_insert_of_notMem hvB (hBpoly v).extremePoints_finite] at h5
    omega
  -- a partner is determined by its defect
  have hpart : ∀ v ∈ extremePoints ℝ X, ∀ x, IsEdge X v x →
      edgeDefect X (segment ℝ v x) = 1 → x = p v := fun v hv x hx hx1 ↦ by
    by_contra h
    rw [(hdat v hv).1.2.2 x hx h] at hx1
    exact zero_ne_one hx1
  have hsymm : ∀ v ∈ extremePoints ℝ X, ∀ x ∈ extremePoints ℝ X, p x = v → x = p v :=
    fun v hv x hx h ↦ by
      have h1 := (hdat x hx).1.1
      have h2 := (hdat x hx).1.2.1
      rw [h] at h1 h2
      exact hpart v hv x h1.symm (by rwa [segment_symm])
  -- only the apex of `G v` has four neighbours in `G v`, so `G x ≠ G w` for `x ∈ V(B w)`
  have hdeg4 : ∀ v ∈ extremePoints ℝ X, 4 ≤ {z | IsEdge (G v : Set E) v z}.ncard := fun v hv ↦ by
    rw [← hB4 v hv]
    refine ncard_le_ncard (fun z hz ↦ ?_)
      ((hGpoly v).extremePoints_finite.subset fun z hz ↦ IsEdge.mem_extremePoints_right hz)
    obtain ⟨hzB, hzX⟩ := hVB_mem v hv z hz
    have hzG : z ∈ (G v : Set E) := (hdat v hv).2.2.2.1 hzB
    exact (isEdge_face_iff (G v) (hvG v hv) hzG).2 (((hmemVB v hv z).1 hz).1)
  have hGne : ∀ w ∈ extremePoints ℝ X, ∀ x ∈ extremePoints ℝ (B w : Set E), G x ≠ G w :=
    fun w hw x hx heq ↦ by
    have hxX := (hVB_mem w hw x hx).2
    have h1 := hdeg4 x hxX
    have h2 := hVG_mem x hxX
    rw [heq] at h1
    have hxV : x ∈ extremePoints ℝ (G w : Set E) := heq ▸ hvVG x hxX
    have hwx := eq_of_four_le_ncard_isEdge (hGpoly w) (hG3 w hw) (hfac (G w) (hdat w hw).2.1).1
      (hfac (G w) (hdat w hw).2.1).2 (hvVG w hw) hxV (hdeg4 w hw) h1
    exact (hdat w hw).2.2.2.2.1 (hwx ▸ (hVB_mem w hw x hx).1)
  -- Step 4: the partner of a base vertex is a base neighbour
  have step4 : ∀ w ∈ extremePoints ℝ X, ∀ x ∈ extremePoints ℝ (B w : Set E),
      p x ∈ extremePoints ℝ (B w : Set E) ∧ IsEdge (B w : Set E) x (p x) := fun w hw x hx ↦ by
    obtain ⟨hxB, hxX⟩ := hVB_mem w hw x hx
    have hxG : x ∈ (G w : Set E) := (hdat w hw).2.2.2.1 hxB
    have hpG : p x ∈ (G w : Set E) :=
      (hdat x hxX).2.2.2.2.2.2.2 (G w) (hdat w hw).2.1 hxG (hGne w hw x hx).symm
    have hpX := (hdat x hxX).1.1.mem_extremePoints_right
    have hpw : p x ≠ w := fun h ↦ by
      have hxw := hsymm w hw x hxX h
      exact ((hmemVB w hw x).1 hx).2 hxw
    have hpV : p x ∈ extremePoints ℝ (G w : Set E) := (G w).isFaceOf.extremePoints_eq ▸ ⟨hpG, hpX⟩
    rw [(hdat w hw).2.2.2.2.2.1] at hpV
    have hpB : p x ∈ extremePoints ℝ (B w : Set E) := hpV.resolve_left hpw
    exact ⟨hpB, (isEdge_face_iff (B w) hxB (hVB_mem w hw _ hpB).1).2 (hdat x hxX).1.1⟩
  -- Step 5: a base neighbour `y` of `x` other than `p x`
  obtain ⟨x, hx⟩ : (extremePoints ℝ (B w₀ : Set E)).Nonempty :=
    nonempty_of_ncard_ne_zero (by rw [hB4 w₀ hw₀]; norm_num)
  obtain ⟨hxB, hxX⟩ := hVB_mem w₀ hw₀ x hx
  obtain ⟨y, hxy, hyp⟩ : ∃ y, IsEdge (B w₀ : Set E) x y ∧ y ≠ p x := by
    by_contra h
    push Not at h
    have hN : {u | IsEdge (B w₀ : Set E) x u}.ncard = 2 := by
      rw [← natCard_edges_mem_eq_ncard_isEdge (hBpoly w₀) hx]
      exact (hBpoly w₀).natCard_polygon_edges_mem (hB2 w₀ hw₀) hx
    have : {u | IsEdge (B w₀ : Set E) x u} ⊆ {p x} := fun u hu ↦ h u hu
    have := ncard_le_ncard this (finite_singleton _)
    rw [ncard_singleton] at this
    omega
  have hyV : y ∈ extremePoints ℝ (B w₀ : Set E) := hxy.mem_extremePoints_right
  obtain ⟨hyB, hyX⟩ := hVB_mem w₀ hw₀ y hyV
  have hxy' : IsEdge X x y := (isEdge_face_iff (B w₀) hxB hyB).1 hxy
  have hxyne : x ≠ y := (isEdge_iff_isFaceOf_segment.1 hxy').1
  -- Steps 6-7: `y ∈ V(B x)`, and `p y ∈ V(B x) ⊆ N(x)`
  have hyBx : y ∈ extremePoints ℝ (B x : Set E) := (hmemVB x hxX y).2 ⟨hxy', hyp⟩
  obtain ⟨hpyBx, -⟩ := step4 x hxX y hyBx
  have hxpy : IsEdge X x (p y) := ((hmemVB x hxX _).1 hpyBx).1
  -- Step 8: the contradiction in the square `B w₀`
  obtain ⟨hpyB, hypy⟩ := step4 w₀ hw₀ y hyV
  have hpyx : x ≠ p y := fun h ↦ hyp (hsymm x hxX y hyX h.symm)
  have hxpyB : IsEdge (B w₀ : Set E) x (p y) :=
    (isEdge_face_iff (B w₀) hxB (hVB_mem w₀ hw₀ _ hpyB).1).2 hxpy
  exact not_isEdge_of_ncard_eq_four (hBpoly w₀) (hB2 w₀ hw₀) (hB4 w₀ hw₀) hx hyV hpyB hxyne
    (isEdge_iff_isFaceOf_segment.1 hypy).1 hpyx hxy hypy hxpyB

end PolytopeSet

end KalaiD5
