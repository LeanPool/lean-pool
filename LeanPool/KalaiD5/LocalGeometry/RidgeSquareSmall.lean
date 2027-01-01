/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.DifferenceMoment
public import LeanPool.KalaiD5.Counting.SimplexFaces
public import LeanPool.KalaiD5.Counting.LowDimEuler
public import LeanPool.KalaiD5.LocalGeometry.FiveVertexSquare
public import LeanPool.KalaiD5.LocalGeometry.SmallFacetEdges
public import LeanPool.KalaiD5.LocalGeometry.SmallFullWeight
public import LeanPool.KalaiD5.LocalGeometry.SmallSignatures
public import LeanPool.KalaiD5.LocalGeometry.SquareIncidenceCap
public import LeanPool.KalaiD5.LocalGeometry.VertexCharge

/-!
# Small facets for the ridge-square price

`η[Y]` counts the triangular-bipyramid facets of `Y` (five vertices, six `2`-faces) and `Δ[Y]` is
the moment `∑_K (f₂(K) - f₀(K))` over the facets.
* `PolytopeSet.finsum_eq_natCard_bipyramids_of_le_five`: if all facets have at most five vertices,
  `θ(K) = f₂(K) - f₀(K)` is `1` at a bipyramid and `0` elsewhere, so `Δ = η`.
* `IsPyramid.natCard_bipyramids_eq_zero_of_seven`, `IsPyramid.squareCost_eq_of_seven`,
  `IsPyramid.charge_add_eight_eq_of_seven`: a four-dimensional pyramid with seven vertices has the
  base `R` of six vertices; every facet but `R` contains the apex and is a pyramid over a
  `2`-face of
  `R`, so a facet with five vertices has a square and is a square pyramid (`η = 0`); every square
  lies in `R`, so none is QQ; and `f₁(Y) = f₁(R) + f₀(R)`.
* `PolytopeSet.natCard_bipyramids_eq_zero_of_vertexSurplus_eq_zero` and
  `PolytopeSet.natCard_bipyramids_eq_zero_of_charge_eq_one`: the local parts of the simplex and
  unit nodes.

All counts are of geometric faces; comparisons are in `ℤ`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

-- `η[Y]`: the triangular-bipyramid facets of `Y` (five vertices, six `2`-faces), as in
-- `SquareIncidence.lean`; `Δ[Y]`: the moment `∑_K (f₂(K) - f₀(K))` over them.
local notation "η[" Y "]" => (Nat.card {K : Face Y // Face.rank K = 4 ∧
  Set.ncard (extremePoints ℝ (SetLike.coe K)) = 5 ∧
    Nat.card {C : Face (SetLike.coe K) // Face.rank C = 3} = 6} : ℤ)
local notation "Δ[" Y "]" => ∑ᶠ K : {K : Face Y // Face.rank K = 4},
  ((Nat.card {C : Face (SetLike.coe (Subtype.val K)) // Face.rank C = 3} : ℤ) -
    Set.ncard (extremePoints ℝ (SetLike.coe (Subtype.val K))))

namespace PolytopeSet

/-! ### The five-vertex cap on facets -/

/-- The moment `θ(K) = f₂(K) - f₀(K)` of a facet `K` with at most five vertices is `1` at a
triangular bipyramid and `0` at every other facet. A facet is a `3`-polytope, so it has at least
four vertices; four vertices give a tetrahedron (`natCard_rank_eq_choose`) and five give
`(f₁, f₂) = (8, 5)` or `(9, 6)` (`five_vertex_counts`). -/
private theorem natCard_rank_three_sub_eq_ite {Y : Set E} (hY : PolytopeSet Y) {K : Face Y}
    (hK : K.rank = 4) (hle : (extremePoints ℝ (K : Set E)).ncard ≤ 5) :
    ((Nat.card {C : Face (K : Set E) // C.rank = 3} : ℤ) - (extremePoints ℝ (K : Set E)).ncard) =
      if (extremePoints ℝ (K : Set E)).ncard = 5 ∧
        Nat.card {C : Face (K : Set E) // C.rank = 3} = 6 then 1 else 0 := by
  have hP : PolytopeSet (K : Set E) := K.isFaceOf.polytopeSet hY
  have h3 : finrank ℝ (vectorSpan ℝ (K : Set E)) = 3 :=
    K.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hK
  have hlow := hP.finrank_vectorSpan_add_one_le_ncard (K.nonempty_of_rank_eq_add_one (k := 3) hK)
  rw [h3] at hlow
  by_cases h4 : (extremePoints ℝ (K : Set E)).ncard = 4
  · have h := hP.natCard_rank_eq_choose (by rw [h3, h4]) 3
    rw [h3] at h
    norm_num [Nat.choose] at h
    simp [h4, h]
  · have h5 : (extremePoints ℝ (K : Set E)).ncard = 5 := by omega
    obtain ⟨hf, -, -⟩ := five_vertex_counts hP h3 h5
    rcases hf with ⟨-, h3'⟩ | ⟨-, h3'⟩ <;> simp [h5, h3']

/-- If the facets of a polytope `Y` have at most five vertices, then
`Δ = ∑_K (f₂(K) - f₀(K))` equals the number `η` of triangular-bipyramid facets. -/
theorem finsum_eq_natCard_bipyramids_of_le_five {Y : Set E} (hY : PolytopeSet Y)
    (h5 : ∀ K : Face Y, K.rank = 4 → (extremePoints ℝ (K : Set E)).ncard ≤ 5) :
    Δ[Y] = η[Y] := by
  classical
  have := hY.finite_face
  have := Fintype.ofFinite {K : Face Y // K.rank = 4}
  have h : (Nat.card {K : Face Y // K.rank = 4 ∧ (extremePoints ℝ (K : Set E)).ncard = 5 ∧
      Nat.card {C : Face (K : Set E) // C.rank = 3} = 6} : ℤ) =
      ∑ K : {K : Face Y // K.rank = 4},
        if (extremePoints ℝ (K.val : Set E)).ncard = 5 ∧
          Nat.card {C : Face (K.val : Set E) // C.rank = 3} = 6 then (1 : ℤ) else 0 := by
    rw [Finset.sum_boole, Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun K : Face Y ↦ K.rank = 4) fun K : Face Y ↦ (extremePoints ℝ (K : Set E)).ncard = 5 ∧
        Nat.card {C : Face (K : Set E) // C.rank = 3} = 6).symm, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  rw [finsum_eq_sum_of_fintype, h]
  exact Finset.sum_congr rfl fun K _ ↦ natCard_rank_three_sub_eq_ite hY K.property
      (h5 K.val K.property)

/-! ### Part (c), (d), local parts -/

/-- **Part (c), the local part**: a four-polytope with `v = 0` is a simplex, so
`e = 0`, and its facets have four vertices, so `η = 0`. -/
theorem natCard_bipyramids_eq_zero_of_vertexSurplus_eq_zero {Y : Set E}
    (hY : PolytopeSet Y) (h4 : finrank ℝ (vectorSpan ℝ Y) = 4) (hv : vertexSurplus Y = 0) :
    facetSurplus Y = 0 ∧ η[Y] = 0 := by
  have hn : (extremePoints ℝ Y).ncard = finrank ℝ (vectorSpan ℝ Y) + 1 := by
    have : vertexSurplus Y = ((extremePoints ℝ Y).ncard : ℤ) - 5 := rfl
    omega
  have hf := hY.natCard_rank_eq_choose hn 4
  rw [h4] at hf
  norm_num at hf
  refine ⟨?_, ?_⟩
  · have : facetSurplus Y = (Nat.card {G : Face Y // G.rank = 4} : ℤ) - 5 := rfl
    rw [this, hf]
    norm_num
  · have : IsEmpty {K : Face Y // K.rank = 4 ∧ (extremePoints ℝ (K : Set E)).ncard = 5 ∧
        Nat.card {C : Face (K : Set E) // C.rank = 3} = 6} :=
      ⟨fun K ↦ by
        have := hY.ncard_extremePoints_face_eq_rank hn K.val
        have := K.property.1
        have := K.property.2.1
        omega⟩
    rw [Nat.card_of_isEmpty]
    rfl

end PolytopeSet

/-! ### Seven-vertex pyramids -/

namespace IsPyramid

variable {Y R : Set E} {a : E}

/-- The apex of a pyramid is not in its base. -/
private theorem notMem_base (h : IsPyramid Y R a) : a ∉ R := fun haR ↦
  h.notMem_affineSpan (subset_affineSpan ℝ R haR)

/-- The base of a pyramid with seven vertices has six. -/
private theorem ncard_extremePoints_base (h : IsPyramid Y R a)
    (h7 : (extremePoints ℝ Y).ncard = 7) : (extremePoints ℝ R).ncard = 6 := by
  rw [h.extremePoints_eq, Set.ncard_insert_of_notMem
    (fun hx ↦ h.notMem_base (extremePoints_subset hx)) h.polytopeSet.extremePoints_finite] at h7
  omega

/-- A face of a pyramid through the apex has one more vertex than its intersection with the base:
`V(G) = {a} ⊔ V(G ∩ R)` (the pyramid faces lemma (a), (b)). -/
private theorem ncard_extremePoints_eq_inter_add_one (h : IsPyramid Y R a) (G : Face Y)
    (ha : a ∈ (G : Set E)) :
    (extremePoints ℝ (G : Set E)).ncard = (extremePoints ℝ ((G : Set E) ∩ R)).ncard + 1 := by
  have hGR : IsFaceOf ((G : Set E) ∩ R) Y := G.isFaceOf.inter h.isFaceOf
  have e2 := hGR.extremePoints_eq
  have hfin : (extremePoints ℝ ((G : Set E) ∩ R)).Finite :=
    h.polytopeSet_self.extremePoints_finite.subset (e2 ▸ inter_subset_right)
  have hset : extremePoints ℝ (G : Set E) = insert a (extremePoints ℝ ((G : Set E) ∩ R)) := by
    have e1 : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ Y :=
      G.isFaceOf.extremePoints_eq
    rw [e1, e2, h.extremePoints_eq]
    ext x
    simp only [mem_inter_iff, mem_insert_iff]
    constructor
    · rintro ⟨hxG, rfl | hx⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hxG, extremePoints_subset hx⟩, Or.inr hx⟩
    · rintro (rfl | ⟨⟨hxG, -⟩, hx⟩)
      · exact ⟨ha, Or.inl rfl⟩
      · exact ⟨hxG, hx⟩
  rw [hset, Set.ncard_insert_of_notMem _ hfin]
  intro hx
  have := (e2 ▸ hx : a ∈ ((G : Set E) ∩ R) ∩ extremePoints ℝ Y)
  exact h.notMem_base this.1.2

/-- The faces of rank `k + 1` of a pyramid are the faces of rank `k + 1` of the base and the
pyramids over its faces of rank `k` (the pyramid faces lemma (b), the rank formula). -/
private theorem natCard_rank_succ (h : IsPyramid Y R a) (k : ℕ) :
    Nat.card {G : Face Y // G.rank = k + 1} =
      Nat.card {K : Face R // K.rank = k + 1} + Nat.card {K : Face R // K.rank = k} := by
  classical
  have := h.polytopeSet.finite_face
  have := Fintype.ofFinite (Face R)
  obtain ⟨e, he⟩ := h.exists_orderIso
  have hX : Finite (Face Y) := h.polytopeSet_self.finite_face
  have := Fintype.ofFinite (Face Y)
  rw [Nat.card_congr (e.toEquiv.subtypeEquiv
    (q := fun p : Face R × Bool ↦ p.1.rank + (if p.2 then 1 else 0) = k + 1)
    fun G ↦ by rw [(he G).2.2]; rfl),
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, add_zero, add_left_inj]
  rw [Finset.sum_add_distrib, add_comm]

/-- **Part (b)**: a four-dimensional pyramid with seven vertices has no
triangular-bipyramid facet. The base `R` has six vertices. A facet `K ≠ R` contains the apex `a`;
if it has five vertices, `K ∩ R` is a `2`-face of `K` with four vertices, so `K` has a square and
is a square pyramid (`natCard_rank_three_eq_five_of_square`), with five `2`-faces. -/
theorem natCard_bipyramids_eq_zero_of_seven (h : IsPyramid Y R a)
    (h4 : finrank ℝ (vectorSpan ℝ Y) = 4) (h7 : (extremePoints ℝ Y).ncard = 7) : η[Y] = 0 := by
  obtain ⟨e, he⟩ := h.exists_orderIso
  have h6 := h.ncard_extremePoints_base h7
  have : IsEmpty {K : Face Y // K.rank = 4 ∧ (extremePoints ℝ (K : Set E)).ncard = 5 ∧
      Nat.card {C : Face (K : Set E) // C.rank = 3} = 6} := by
    refine ⟨fun ⟨K, hK, hK5, hK6⟩ ↦ ?_⟩
    by_cases ha : a ∈ (K : Set E)
    · have hr : (e K).1.rank = 3 := by
        have := (he K).2.2
        simp only [(he K).2.1.2 ha, ite_true] at this
        omega
      have hB : IsFaceOf ((K : Set E) ∩ R) (K : Set E) :=
        (K.isFaceOf.inter h.isFaceOf).of_subset K.isFaceOf inter_subset_left
      let B : Face (K : Set E) := ⟨(K : Set E) ∩ R, hB⟩
      have hBr : B.rank = 3 := (Face.rank_eq_of_coe_eq (L := (e K).1) (he K).1.symm).trans hr
      have hB4 : (extremePoints ℝ (B : Set E)).ncard = 4 := by
        have := h.ncard_extremePoints_eq_inter_add_one K ha
        change (extremePoints ℝ ((K : Set E) ∩ R)).ncard = 4
        omega
      have hKP : PolytopeSet (K : Set E) := K.isFaceOf.polytopeSet h.polytopeSet_self
      have := hKP.natCard_rank_three_eq_five_of_square
        (K.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hK) hK5 hBr hB4
      omega
    · have := h.eq_of_rank_eq_of_notMem K (by rw [hK, h4]) ha
      rw [this, h6] at hK5
      omega
  rw [Nat.card_of_isEmpty]
  rfl

/-- **Part (c)**: for a four-dimensional pyramid with seven vertices, no square is
QQ, and the square cost is `4u - 7 + s`. A square through the apex would meet `R` in a face of
rank `2`, with at most two vertices, and have at most three; so every square lies in `R`, which is
a facet with six vertices, not five. Then `v = 2` and `g = 0` (`toricG2_eq_zero`). -/
theorem squareCost_eq_of_seven (h : IsPyramid Y R a)
    (h4 : finrank ℝ (vectorSpan ℝ Y) = 4) (h7 : (extremePoints ℝ Y).ncard = 7) :
    qqSquareCount Y = 0 ∧ squareCost Y = 4 * charge Y - 7 + squareCount Y := by
  obtain ⟨e, he⟩ := h.exists_orderIso
  have h6 := h.ncard_extremePoints_base h7
  have hR : R.Nonempty := Set.nonempty_of_ncard_ne_zero (s := extremePoints ℝ R) (by omega) |>.mono
    extremePoints_subset
  have hqq : qqSquareCount Y = 0 := by
    have : IsEmpty {C : Face Y // C.IsQQSquare} := by
      refine ⟨fun ⟨C, hC3, hC4, hC⟩ ↦ ?_⟩
      by_cases ha : a ∈ (C : Set E)
      · have hr : (e C).1.rank = 2 := by
          have := (he C).2.2
          simp only [(he C).2.1.2 ha, ite_true] at this
          omega
        have h2 := Face.ncard_extremePoints_le_two h.polytopeSet (e C).1 hr.le
        rw [(he C).1] at h2
        have := h.ncard_extremePoints_eq_inter_add_one C ha
        omega
      · let T : Face Y := ⟨R, h.isFaceOf⟩
        have hT : T.rank = 4 := by
          have h1 := Face.rank_eq_finrank_vectorSpan_add_one T hR
          have h2 := h.finrank_vectorSpan hR
          have h3 : finrank ℝ (vectorSpan ℝ (T : Set E)) = finrank ℝ (vectorSpan ℝ R) := rfl
          omega
        have := (hC T hT (h.subset_of_notMem C.isFaceOf ha)).1
        change (extremePoints ℝ R).ncard = 5 at this
        omega
    rw [qqSquareCount, Nat.card_of_isEmpty]
    rfl
  refine ⟨hqq, ?_⟩
  have hv : vertexSurplus Y = 2 := by simp [vertexSurplus, h7]
  rw [squareCost, h.toricG2_eq_zero h4, squareWeight, hqq, hv]
  ring

/-- **Part (e)**: for a pyramid with seven vertices over the base `R`,
`u + 8 = f₁(R)`, that is `f₁(Y) = f₁(R) + 6`: the edges of `Y` are those of `R` and the segments
from the apex to the six vertices of `R`. -/
theorem charge_add_eight_eq_of_seven (h : IsPyramid Y R a) (h7 : (extremePoints ℝ Y).ncard = 7) :
    charge Y + 8 = Nat.card {K : Face R // K.rank = 2} := by
  have h6 := h.ncard_extremePoints_base h7
  have h1 := h.natCard_rank_succ 1
  rw [h.polytopeSet.natCard_rank_eq_one, h6] at h1
  have : charge Y = (Nat.card {G : Face Y // G.rank = 2} : ℤ) - 2 * (extremePoints ℝ Y).ncard := rfl
  rw [this, h7]
  have h1' : (Nat.card {G : Face Y // G.rank = 2} : ℤ) = Nat.card {K : Face R // K.rank = 2} + 6 :=
    by exact_mod_cast h1
  omega

end IsPyramid

/-! ### The unit node -/

namespace PolytopeSet

/-- **Part (d), the local part**: a four-polytope with `u = 1` and `v ≤ 3` has no
triangular-bipyramid facet. By `signature_of_charge_eq_one`, `e = 1`, `g = 0` and `v ∈ {1, 2}`. At
`v = 1` every facet has at most five vertices, so `η = Δ = 2u - v - e - g = 0`
(`finsum_eq_natCard_bipyramids_of_le_five`). At `v = 2` there are seven vertices and `Y` is a
pyramid, since otherwise `u ≥ 3` (`three_le_charge_of_seven`); then `η = 0` by
`IsPyramid.natCard_bipyramids_eq_zero_of_seven`. -/
theorem natCard_bipyramids_eq_zero_of_charge_eq_one {Y : Set E}
    (hY : PolytopeSet Y) (h4 : finrank ℝ (vectorSpan ℝ Y) = 4) (hu : charge Y = 1)
    (hv : vertexSurplus Y ≤ 3) : η[Y] = 0 := by
  obtain ⟨he, hg, hcases⟩ := signature_of_charge_eq_one hY h4 hu hv
  have hvs : vertexSurplus Y = ((extremePoints ℝ Y).ncard : ℤ) - 5 := rfl
  rcases hcases with ⟨hv1, -⟩ | ⟨hv2, -⟩
  · have h5 : ∀ K : Face Y, K.rank = 4 → (extremePoints ℝ (K : Set E)).ncard ≤ 5 := fun K hK ↦ by
      have := ncard_extremePoints_facet_lt hY h4 hK
      omega
    have h1 := hY.finsum_eq_natCard_bipyramids_of_le_five h5
    have h2 := hY.finsum_natCard_rank_three_sub_ncard_ridges h4
    rw [← h1, h2, hu, hv1, he, hg]
    norm_num
  · have h7 : (extremePoints ℝ Y).ncard = 7 := by omega
    by_cases hp : ∃ (R : Set E) (a : E), IsPyramid Y R a
    · obtain ⟨R, a, hpyr⟩ := hp
      exact hpyr.natCard_bipyramids_eq_zero_of_seven h4 h7
    · push Not at hp
      have := hY.three_le_charge_of_seven h4 h7 hp
      omega

end PolytopeSet

end KalaiD5
