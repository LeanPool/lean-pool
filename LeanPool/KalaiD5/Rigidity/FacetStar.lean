/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.VertexStar

/-!
# Vertex stars and facets agree

If two trivial motions `z ↦ β z + b` have a difference lying in a subspace `K` of the dual at the
vertex `v` of a face `F` and at its neighbours in `F`, then the difference lies in `K` on the whole
affine span of `F`: the preimage of `K` under the affine map `z ↦ β z + b` is an affine subspace
containing the star, and the star spans `aff F` (`IsFaceOf.affineSpan_insert_setOf_isEdge`).
The hypotheses that `F` is a facet, that `aff R = E`, and that `ν` is a normal are not
used, so the statements below drop them; `K` is any subspace, and `K = ℝ ν` gives the facet
form (`IsFaceOf.trivialMotion_sub_mem_span_of_vertexStar`).
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace IsFaceOf

/-- Let `v` be a vertex of the polytope `X` lying in a face
`F`. If the affine map `z ↦ β z + b` takes values in the subspace `K` at `v` and at the neighbours
of `v` in `F`, then it does so on all of `aff F`. -/
theorem trivialMotion_mem_of_vertexStar {X F : Set E} (hX : PolytopeSet X) (hF : IsFaceOf F X)
    {v : E} (hv : v ∈ Set.extremePoints ℝ X) (hvF : v ∈ F) (β : E →ₗ[ℝ] Module.Dual ℝ E)
    (b : Module.Dual ℝ E) (K : Submodule ℝ (Module.Dual ℝ E))
    (h : ∀ y ∈ insert v {w | IsEdge X v w ∧ w ∈ F}, β y + b ∈ K) :
    ∀ z ∈ affineSpan ℝ F, β z + b ∈ K := by
  rw [← hF.affineSpan_insert_setOf_isEdge hX hv hvF]
  intro z hz
  let f : E →ᵃ[ℝ] Module.Dual ℝ E := β.toAffineMap + AffineMap.const ℝ E b
  have hf : ∀ z, f z = β z + b := fun z ↦ rfl
  have hle : affineSpan ℝ (insert v {w | IsEdge X v w ∧ w ∈ F}) ≤
      (AffineSubspace.comap f (K : AffineSubspace ℝ (Module.Dual ℝ E))) :=
    affineSpan_le.2 fun y hy ↦ by simpa [AffineSubspace.mem_comap, hf] using h y hy
  simpa [AffineSubspace.mem_comap, hf] using hle hz

/-- Let `v` be a vertex of the polytope `X` lying in a
face `F`, and let `u` be a velocity that equals the trivial motion `βv y + bv` on `v` and its
neighbours, and agrees with the trivial motion `βF y + bF` modulo `ℝ ν` on the vertices of `F`.
Then the difference of the two trivial motions maps `aff F` into `ℝ ν`. -/
theorem trivialMotion_sub_mem_span_of_vertexStar {X F : Set E} (hX : PolytopeSet X)
    (hF : IsFaceOf F X) {v : E} (hv : v ∈ Set.extremePoints ℝ X) (hvF : v ∈ F)
    (u : E → Module.Dual ℝ E) (βv βF : E →ₗ[ℝ] Module.Dual ℝ E) (bv bF ν : Module.Dual ℝ E)
    (hstar : ∀ y ∈ insert v {w | IsEdge X v w}, u y = βv y + bv)
    (hfacet : ∀ y ∈ Set.extremePoints ℝ F, u y - (βF y + bF) ∈ Submodule.span ℝ {ν}) :
    ∀ z ∈ affineSpan ℝ F, (βv - βF) z + (bv - bF) ∈ Submodule.span ℝ {ν} := by
  refine hF.trivialMotion_mem_of_vertexStar hX hv hvF (βv - βF) (bv - bF) _ fun y hy ↦ ?_
  have hyF : y ∈ Set.extremePoints ℝ F := by
    have hyX : y ∈ Set.extremePoints ℝ X := by
      rcases hy with rfl | ⟨hy, -⟩
      · exact hv
      · exact hy.mem_extremePoints_right
    have hyF : y ∈ F := by
      rcases hy with rfl | ⟨-, hy⟩
      · exact hvF
      · exact hy
    rw [hF.isExtreme.extremePoints_eq]
    exact ⟨hyF, hyX⟩
  have hs := hstar y (by
    rcases hy with rfl | ⟨hy, -⟩
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ hy)
  have := hfacet y hyF
  rw [hs] at this
  convert this using 1
  simp only [LinearMap.sub_apply]
  abel

end IsFaceOf

end KalaiD5
