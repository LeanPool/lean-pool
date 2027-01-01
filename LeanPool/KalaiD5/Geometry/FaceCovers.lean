/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.FaceStructure

/-!
# Covers of a face

Let `A` be a face of a polytope `R` (in a real vector space, no topology, no finite dimension).
* `Face.coe_inter_eq_of_rank_eq_add_one`: two distinct faces `R₁ ≠ R₂` of rank `rk A + 1` that
  contain `A` meet exactly in `A`. The intersection is a face containing `A`
  (`IsFaceOf.inter`); it is properly contained in `R₁`, since otherwise `R₁ ≤ R₂` with equal
  ranks, contradicting `Face.rank_strictMono`; so its rank is `rk A`, and strict monotonicity
  gives equality with `A`.
* `Face.extremePoints_inter_eq_of_rank_eq_add_one`: the same for vertex sets, from
  `IsFaceOf.extremePoints_eq`.
* `Face.extremePoints_ssubset_of_lt`: `A < G` implies `V(A) ⊊ V(G)`, because a face is the
  convex hull of its vertices.

No hypothesis `dim A < dim R` is needed. The last clause of the lemma (if
`r = dim R - 1` then `R` is the only `(r+1)`-face containing `A`) is `Face.coe_eq_iff_rank_eq`.
-/

@[expose] public section

open Set

namespace KalaiD5

namespace Face

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {R : Set E}

/-- Two distinct faces of rank `rk A + 1` containing a face `A` meet exactly in `A`. -/
theorem coe_inter_eq_of_rank_eq_add_one (hR : PolytopeSet R) {A R₁ R₂ : Face R}
    (h₁ : A ≤ R₁) (h₂ : A ≤ R₂) (hr₁ : R₁.rank = A.rank + 1) (hr₂ : R₂.rank = A.rank + 1)
    (hne : R₁ ≠ R₂) : (R₁ : Set E) ∩ (R₂ : Set E) = (A : Set E) := by
  let I : Face R := ⟨(R₁ : Set E) ∩ R₂, R₁.isFaceOf.inter R₂.isFaceOf⟩
  have hAI : A ≤ I := fun x hx ↦ ⟨h₁ hx, h₂ hx⟩
  have hI₁ : I ≤ R₁ := fun x hx ↦ hx.1
  have hI₁' : I < R₁ := by
    refine lt_of_le_of_ne hI₁ fun h ↦ hne ?_
    have hle : R₁ ≤ R₂ := fun x hx ↦ (h ▸ hx : x ∈ I).2
    rcases hle.lt_or_eq with hlt | heq
    · have := rank_strictMono hR hlt
      omega
    · exact heq
  have hlt := rank_strictMono hR hI₁'
  have hAI' : A = I := by
    refine hAI.eq_of_not_lt fun h ↦ ?_
    have := rank_strictMono hR h
    omega
  exact congrArg (fun F : Face R ↦ (F : Set E)) hAI'.symm

/-- Two distinct faces of rank `rk A + 1` containing a face `A` have exactly the vertices of `A`
in common. -/
theorem extremePoints_inter_eq_of_rank_eq_add_one (hR : PolytopeSet R) {A R₁ R₂ : Face R}
    (h₁ : A ≤ R₁) (h₂ : A ≤ R₂) (hr₁ : R₁.rank = A.rank + 1) (hr₂ : R₂.rank = A.rank + 1)
    (hne : R₁ ≠ R₂) :
    Set.extremePoints ℝ (R₁ : Set E) ∩ Set.extremePoints ℝ (R₂ : Set E) =
      Set.extremePoints ℝ (A : Set E) := by
  have h : Set.extremePoints ℝ ((R₁ : Set E) ∩ R₂) =
      Set.extremePoints ℝ (R₁ : Set E) ∩ Set.extremePoints ℝ (R₂ : Set E) :=
    R₁.isFaceOf.extremePoints_inter R₂.isFaceOf
  rw [← h, coe_inter_eq_of_rank_eq_add_one hR h₁ h₂ hr₁ hr₂ hne]

/-- A strictly larger face has strictly more vertices. -/
theorem extremePoints_ssubset_of_lt (hR : PolytopeSet R) {A G : Face R} (h : A < G) :
    Set.extremePoints ℝ (A : Set E) ⊂ Set.extremePoints ℝ (G : Set E) := by
  have hA : Set.extremePoints ℝ (A : Set E) = (A : Set E) ∩ Set.extremePoints ℝ R :=
    A.isFaceOf.extremePoints_eq
  have hG : Set.extremePoints ℝ (G : Set E) = (G : Set E) ∩ Set.extremePoints ℝ R :=
    G.isFaceOf.extremePoints_eq
  have hAp : PolytopeSet (A : Set E) := A.isFaceOf.polytopeSet hR
  have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hR
  refine ssubset_of_subset_of_ne ?_ fun heq ↦ h.ne ?_
  · rw [hA, hG]
    exact inter_subset_inter_left _ h.le
  · refine SetLike.coe_injective ?_
    rw [← hAp.convexHull_extremePoints, ← hGp.convexHull_extremePoints, heq]

end Face

end KalaiD5
