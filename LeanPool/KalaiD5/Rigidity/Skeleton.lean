/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.Edge
public import LeanPool.KalaiD5.Geometry.FaceStructure
public import LeanPool.KalaiD5.Geometry.Vertices
public import LeanPool.KalaiD5.Rigidity.Framework

/-!
# Apex choices, the triangulated two-skeleton and fan triangles

An apex choice picks a vertex `apex C` of every 2-face `C` (a face of rank `3`). It is total on
`Face P` so that no dependent rank argument is needed; its value on other faces is irrelevant.
The triangulated two-skeleton `twoSkeleton P a` consists of the edges of `P` and the fan diagonals
`s(apex C, y)`, `y` a vertex of `C` other than the apex with `[apex C, y]` not an edge. Every bar
has two distinct endpoints (`not_isDiag_of_mem_twoSkeleton`), each a vertex of `P`
(`mem_extremePoints_of_mem_twoSkeleton`). Antipodal apex choices are not
defined here.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- An apex choice on `P`: one vertex `apex C` of every 2-face
`C` of `P`. -/
structure ApexChoice (P : Set E) where
  /-- The apex of a face (meaningful for 2-faces, i.e. faces of rank `3`). -/
  apex : Face P → E
  /-- The apex of a 2-face is one of its vertices. -/
  apex_mem : ∀ C : Face P, C.rank = 3 → apex C ∈ Set.extremePoints ℝ (C : Set E)

/-- The apex choice induced on a face `F` of `P`: a 2-face of
`F` is a 2-face of `P` (`Face.ofFace`) and keeps its apex. -/
def ApexChoice.restrict {P : Set E} (a : ApexChoice P) (F : Face P) :
    ApexChoice (F : Set E) where
  apex G := a.apex (F.ofFace G)
  apex_mem G hG := a.apex_mem (F.ofFace G) hG

/-- The triangulated two-skeleton `B_P`: the edges of `P`, and
the fan diagonals `s(apex C, y)` of the 2-faces `C`, where `y` is a vertex of `C` other than the
apex and `[apex C, y]` is not an edge. -/
def twoSkeleton (P : Set E) (a : ApexChoice P) : Set (Sym2 E) :=
  {e | ∃ x y, e = s(x, y) ∧ (IsEdge P x y ∨ ∃ C : Face P, C.rank = 3 ∧ x = a.apex C ∧
    y ∈ Set.extremePoints ℝ (C : Set E) ∧ y ≠ x ∧ ¬ IsEdge P x y)}

open Classical in
/-- The fan triangles `{c_C, y, z}` of `P`: `C` a 2-face of `P` with apex
`c_C`, and `[y, z]` an edge of `C` not containing `c_C`. -/
def fanTriangles (P : Set E) (a : ApexChoice P) : Set (Finset E) :=
  {t | ∃ C : Face P, C.rank = 3 ∧ ∃ y z, y ∈ (C : Set E) ∧ z ∈ (C : Set E) ∧ IsEdge P y z ∧
    a.apex C ≠ y ∧ a.apex C ≠ z ∧ t = {a.apex C, y, z}}

/-- Every bar of the triangulated two-skeleton has two distinct endpoints. -/
theorem not_isDiag_of_mem_twoSkeleton {P : Set E} {a : ApexChoice P} {e : Sym2 E}
    (he : e ∈ twoSkeleton P a) : ¬ e.IsDiag := by
  obtain ⟨x, y, rfl, h⟩ := he
  rw [Sym2.mk_isDiag_iff]
  rcases h with h | ⟨_, _, _, _, hyx, _⟩
  · exact (isEdge_iff_isFaceOf_segment.1 h).1
  · exact hyx.symm

/-- Every endpoint of a bar of the triangulated two-skeleton is a vertex of `P`
(the cone-rigidity lemma, polytope form). No polytope hypothesis is needed: an endpoint of an edge
is an extreme point of the segment, hence of `P`, and the apex and `y` are extreme points of a face.
-/
theorem mem_extremePoints_of_mem_twoSkeleton {P : Set E} {a : ApexChoice P} {e : Sym2 E}
    (he : e ∈ twoSkeleton P a) {z : E} (hz : z ∈ e) : z ∈ Set.extremePoints ℝ P := by
  obtain ⟨x, y, rfl, h⟩ := he
  rw [Sym2.mem_iff] at hz
  rcases h with h | ⟨C, hC, rfl, hy, -, -⟩
  · have hF := (isEdge_iff_isFaceOf_segment.1 h).2
    have hz' : z ∈ Set.extremePoints ℝ (segment ℝ x y) := by
      rw [extremePoints_segment]
      exact hz
    rw [hF.isExtreme.extremePoints_eq] at hz'
    exact hz'.2
  · have hF : IsExtreme ℝ P (C : Set E) := C.isFaceOf.isExtreme
    rw [hF.extremePoints_eq] at hy
    have hx := a.apex_mem C hC
    rw [hF.extremePoints_eq] at hx
    rcases hz with rfl | rfl
    · exact hx.2
    · exact hy.2

/-- Every polytope has an apex choice, so quantifying over apex choices
is not vacuous. A 2-face is a nonempty polytope (`Face.rank_eq_zero_iff`,
`IsFaceOf.polytopeSet`), hence has a vertex (`PolytopeSet.extremePoints_nonempty`). -/
theorem ApexChoice.nonempty {P : Set E} (hP : PolytopeSet P) : Nonempty (ApexChoice P) := by
  classical
  have hv : ∀ C : Face P, C.rank = 3 → (Set.extremePoints ℝ (C : Set E)).Nonempty := fun C hC ↦
    (C.isFaceOf.polytopeSet hP).extremePoints_nonempty
      (nonempty_iff_ne_empty.2 fun h ↦ by rw [(Face.rank_eq_zero_iff C).2 h] at hC; omega)
  exact ⟨⟨fun C ↦ if h : C.rank = 3 then (hv C h).some else 0,
    fun C hC ↦ by simpa only [hC, dite_true] using (hv C hC).some_mem⟩⟩

end KalaiD5
