/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.PrismMates
public import LeanPool.KalaiD5.LocalGeometry.NineVertexAttachment

/-!
# Prism ridges inside a face of a polytope

Both lemmas
transfer a statement about a polytope `P` to the faces of an ambient polytope `X` that
lie in a face of `X`, through `Face.exists_ofFace_eq`. There is no dimension-five
hypothesis.

Notation: `A = simplexModel 3 ×ˢ simplexModel 1`, `Pr = simplexModel 2 ×ˢ simplexModel 1` and
`f₀ K = (extremePoints ℝ (K : Set E)).ncard`.

* `PolytopeSet.combEquiv_prism_of_le_typeA`: a ridge `R ≤ F` (rank `4`) with six vertices of a face
  `F` of type `A` has type `Pr`; the transfer of `CombEquiv.combEquiv_prism_of_typeA`.
* `PolytopeSet.eq_of_prism_of_capped_of_le`: a face `G` of rank `5` with `f₀ G ≤ 9` has at most one
  prism ridge `R` all of whose squares are capped inside `G`; the transfer of
  `PolytopeSet.eq_of_prism_of_capped` to the four-polytope `G`
  (`Face.finrank_vectorSpan_of_rank_eq_add_one`).
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- **Part (a), type of `P_i`**: a face `R` of rank `4` with six vertices inside
a face `F` of `X` of type `A = Δ₃ × Δ₁` has type `Pr = Δ₂ × Δ₁`. -/
theorem PolytopeSet.combEquiv_prism_of_le_typeA (hX : PolytopeSet X) {F R : Face X}
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) (hR : R.rank = 4)
    (hRF : R ≤ F) (hR6 : (extremePoints ℝ (R : Set E)).ncard = 6) :
    CombEquiv (R : Set E) (simplexModel 2 ×ˢ simplexModel 1) := by
  obtain ⟨R', rfl⟩ := Face.exists_ofFace_eq F R hRF
  exact CombEquiv.combEquiv_prism_of_typeA (F.isFaceOf.polytopeSet hX) hA R' hR hR6

/-- **Part (a), exclusivity of the prism**: let `G` be a face of rank `5` of `X`
with at most nine vertices and `R ≤ G` a prism ridge of rank `4` such that every square (rank `3`,
four vertices) of `R` lies in a ridge `Y ≤ G` other than `R` with five vertices. Then `R` is the
only prism ridge of `X` inside `G`. -/
theorem PolytopeSet.eq_of_prism_of_capped_of_le (hX : PolytopeSet X) {G R : Face X}
    (hG : G.rank = 5) (h9 : (extremePoints ℝ (G : Set E)).ncard ≤ 9) (hR : R.rank = 4)
    (hRG : R ≤ G) (hRP : CombEquiv (R : Set E) (simplexModel 2 ×ˢ simplexModel 1))
    (hpack : ∀ Q : Face X, Q.rank = 3 → (extremePoints ℝ (Q : Set E)).ncard = 4 → Q ≤ R →
      ∃ Y : Face X, Y.rank = 4 ∧ Q ≤ Y ∧ Y ≤ G ∧ Y ≠ R ∧
        (extremePoints ℝ (Y : Set E)).ncard = 5)
    {K : Face X} (hK : K.rank = 4) (hKG : K ≤ G)
    (hKP : CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)) : K = R := by
  have hGP : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  have h4 : finrank ℝ (vectorSpan ℝ (G : Set E)) = 4 :=
    G.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hG
  obtain ⟨R', rfl⟩ := Face.exists_ofFace_eq G R hRG
  obtain ⟨K', rfl⟩ := Face.exists_ofFace_eq G K hKG
  congr 1
  refine hGP.eq_of_prism_of_capped h4 h9 hR hRP (fun Q hQ hQ4 hQR ↦ ?_) hK hKP
  obtain ⟨Y, hY, hQY, hYG, hYR, hY5⟩ :=
    hpack (G.ofFace Q) hQ hQ4 (fun x hx ↦ hQR hx)
  obtain ⟨Y', rfl⟩ := Face.exists_ofFace_eq G Y hYG
  exact ⟨Y', hY, fun x hx ↦ hQY hx, fun h ↦ hYR (by rw [h]), hY5⟩

end KalaiD5
