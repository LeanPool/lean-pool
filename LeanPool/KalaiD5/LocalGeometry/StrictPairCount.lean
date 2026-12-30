/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.ExactZeroSets

/-!
# Counting strict pairs through labelled vertices

Setting (S): `F` is a polytope with core point `0` in a finite-dimensional real vector space `W`,
`e : ι ≃ {G : Face F // G.rank = finrank ℝ W}` indexes its facets by a finite type, and
`ν i = facetNormal F (e i)`. The vertices are labelled by an arbitrary type `α` through
`ev : α ≃ extremePoints ℝ F`.

* `card_le_natCard_isStrictlyAntipodal_of_labels`: a finite set `s` of ordered pairs of distinct
  labels `(a, b)` whose missing sets meet in a realized exact zero set of the dependency body has at
  most as many elements as there are ordered strictly antipodal pairs of `F`. The map
  `(a, b) ↦ (ev a, ev b)` is injective into the vertex pairs counted by
  `natCard_isStrictlyAntipodal_eq_natCard_exists_mem_depBody`, a finite type since the
  vertex set of a polytope is finite (`PolytopeSet.extremePoints_finite`).
-/

@[expose] public section

open Set Module

namespace KalaiD5

namespace PolytopeSet

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

/-- Part (b), read through labellings `ev` of the vertices and `e` of the
facets: if every ordered pair `(a, b) ∈ s` consists of distinct labels and the missing sets
`Z_a = {i | ev a ∉ G i}`, `Z_b` meet in a realized exact zero set of the dependency body of the
facet normals, then `s` has at most as many elements as there are ordered strictly antipodal pairs
of `F`. -/
theorem card_le_natCard_isStrictlyAntipodal_of_labels {F : Set W} (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {α ι : Type*} [Fintype ι]
    (ev : α ≃ extremePoints ℝ F) (e : ι ≃ {G : Face F // G.rank = finrank ℝ W})
    (s : Finset (α × α))
    (hs : ∀ q ∈ s, q.1 ≠ q.2 ∧
      ∃ z ∈ depBody (fun i ↦ facetNormal F ((e i : Face F) : Set W)),
        {i | z i = 0} = {i | (ev q.1 : W) ∉ ((e i : Face F) : Set W)} ∩
          {i | (ev q.2 : W) ∉ ((e i : Face F) : Set W)}) :
    s.card ≤ Nat.card {p : W × W // IsStrictlyAntipodal F p.1 p.2} := by
  rw [natCard_isStrictlyAntipodal_eq_natCard_exists_mem_depBody e hF h0]
  have hV : Finite (extremePoints ℝ F) := hF.extremePoints_finite.to_subtype
  have hfin : Finite {p : W × W // p.1 ∈ extremePoints ℝ F ∧ p.2 ∈ extremePoints ℝ F ∧
      p.1 ≠ p.2 ∧ ∃ z ∈ depBody fun i ↦ facetNormal F ((e i : Face F) : Set W),
        {i | z i = 0} = {i | p.1 ∉ ((e i : Face F) : Set W)} ∩
          {i | p.2 ∉ ((e i : Face F) : Set W)}} :=
    Finite.of_injective (fun p ↦ ((⟨p.val.1, p.property.1⟩ : extremePoints ℝ F),
        (⟨p.val.2, p.property.2.1⟩ : extremePoints ℝ F)))
      fun p p' h ↦ Subtype.ext (Prod.ext (congrArg (fun x ↦ (x.1 : W)) h)
        (congrArg (fun x ↦ (x.2 : W)) h))
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective
    (fun q ↦ ⟨((ev q.val.1 : W), (ev q.val.2 : W)), (ev q.val.1).property, (ev q.val.2).property,
      fun h ↦ (hs q.val q.property).1 (ev.injective (Subtype.ext h)), (hs q.val q.property).2⟩) ?_
  intro q q' h
  have h1 : (ev q.val.1 : W) = ev q'.val.1 := congrArg (fun x ↦ x.val.1) h
  have h2 : (ev q.val.2 : W) = ev q'.val.2 := congrArg (fun x ↦ x.val.2) h
  exact Subtype.ext (Prod.ext (ev.injective (Subtype.ext h1)) (ev.injective (Subtype.ext h2)))

end PolytopeSet

end KalaiD5
