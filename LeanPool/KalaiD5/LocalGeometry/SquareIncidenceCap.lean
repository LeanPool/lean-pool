/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.SquareIncidence
public import LeanPool.KalaiD5.LocalGeometry.EdgeDefect
public import LeanPool.KalaiD5.Counting.FaceDoubleCount
public import LeanPool.KalaiD5.Geometry.FaceCovers

/-!
# Square incidence under a six-vertex cap: `Δ ≥ η` and `Δ ≥ η + 2 - t`

Let `X` be a polytope of dimension `4` whose facets have at most six vertices, `Δ = ∑_K θ(K)` with
`θ(K) = f₂(K) - f₀(K)`, `η` the number of facets with five vertices and six `2`-faces, and
`t = s - b_QQ` the number of non-QQ squares.

* `natCard_bipyramids_le_finsum_of_squareCount_eq`: if `t = 0` then `η ≤ Δ`.
* `natCard_bipyramids_add_two_sub_le_finsum_of_qqSquareCount_lt`: if `t > 0` then
  `η + 2 - t ≤ Δ`.

Each facet is classified (`facet_kinds`, from the face counts of five-vertex facets)
as a tetrahedron, a square pyramid, a triangular bipyramid, a pentagonal pyramid, or a facet with
six vertices and no pentagon (kind (N) when it has a square). Only kind (N) contributes to
`Δ - η`, namely `2 - j(K)` with `j(K)` its number of squares. Double counting the pairs (square
of `𝒮`, facet of `𝒩`) gives `∑_{K ∈ 𝒩} j(K) = t + a`, where `a` counts the squares shared by
two facets of `𝒩`; `a ≤ C(n, 2)` since two facets share at most one `2`-face
(`Face.coe_inter_eq_of_rank_eq_add_one`), and `2a ≤ 3n`.

All counts are of geometric faces; a subtraction occurs only in `ℤ`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

/-! ### The six kinds of facet -/

/-- A `2`-face of a facet `K` has fewer vertices than `K`. -/
private theorem ncard_extremePoints_lt_of_rank_three {X : Set E} (hX : PolytopeSet X)
    {K : Face X} (hK : K.rank = 4) (G : Face (K : Set E)) (hG : G.rank = 3) :
    (extremePoints ℝ (G : Set E)).ncard < (extremePoints ℝ (K : Set E)).ncard := by
  have hlt : K.ofFace G < K := lt_of_le_of_ne G.isFaceOf.isExtreme.subset fun h ↦ by
    have := congrArg Face.rank h
    rw [Face.rank_ofFace] at this
    omega
  exact Set.ncard_lt_ncard (Face.extremePoints_ssubset_of_lt hX hlt)
    ((K.isFaceOf.polytopeSet hX).extremePoints_finite)

/-- **(d), the kinds**: a facet `K` of a polytope `X` whose facets have at most six
vertices is a tetrahedron, a square pyramid, a triangular bipyramid, a pentagonal pyramid
(`f₂ = 6`, no square), or has six vertices, no pentagon, `f₂ = 8 - j` and `j ≤ 3`, where `j` is
the number of squares of `K`. -/
private theorem facet_kinds {X : Set E} (hX : PolytopeSet X)
    (h6 : ∀ K : Face X, K.rank = 4 → (extremePoints ℝ (K : Set E)).ncard ≤ 6)
    {K : Face X} (hK : K.rank = 4) :
    ((extremePoints ℝ (K : Set E)).ncard = 4 ∧
        Nat.card {G : Face (K : Set E) // G.rank = 3} = 4 ∧ squareCount (K : Set E) = 0) ∨
      ((extremePoints ℝ (K : Set E)).ncard = 5 ∧
        Nat.card {G : Face (K : Set E) // G.rank = 3} = 5 ∧ squareCount (K : Set E) = 1) ∨
      ((extremePoints ℝ (K : Set E)).ncard = 5 ∧
        Nat.card {G : Face (K : Set E) // G.rank = 3} = 6 ∧ squareCount (K : Set E) = 0) ∨
      ((extremePoints ℝ (K : Set E)).ncard = 6 ∧
        (∃ G : Face (K : Set E), G.rank = 3 ∧ (extremePoints ℝ (G : Set E)).ncard = 5) ∧
        Nat.card {G : Face (K : Set E) // G.rank = 3} = 6 ∧ squareCount (K : Set E) = 0) ∨
      ((extremePoints ℝ (K : Set E)).ncard = 6 ∧
        (∀ G : Face (K : Set E), G.rank = 3 → (extremePoints ℝ (G : Set E)).ncard ≠ 5) ∧
        (Nat.card {G : Face (K : Set E) // G.rank = 3} : ℤ) = 8 - squareCount (K : Set E) ∧
        squareCount (K : Set E) ≤ 3) := by
  have hKP : PolytopeSet (K : Set E) := K.isFaceOf.polytopeSet hX
  have hd : finrank ℝ (vectorSpan ℝ (K : Set E)) = 3 :=
    K.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hK
  have hV4 : 4 ≤ (extremePoints ℝ (K : Set E)).ncard := by
    have := finrank_vectorSpan_add_one_le_ncard hKP (K.nonempty_of_rank_eq_add_one (k := 3) hK)
    omega
  have hV6 := h6 K hK
  have hlt := ncard_extremePoints_lt_of_rank_three hX hK
  have hb1 : (∀ G : Face (K : Set E), G.rank = 3 → (extremePoints ℝ (G : Set E)).ncard ≤ 4) →
      (Nat.card {G : Face (K : Set E) // G.rank = 3} : ℤ) =
        2 * (extremePoints ℝ (K : Set E)).ncard - 4 - squareCount (K : Set E) :=
    fun hcap ↦ (hKP.natCard_rank_three_eq_of_twoFace_le_four hd hcap).1
  have hj0 : 0 ≤ squareCount (K : Set E) := Int.natCast_nonneg _
  obtain h | h | h : (extremePoints ℝ (K : Set E)).ncard = 4 ∨
      (extremePoints ℝ (K : Set E)).ncard = 5 ∨ (extremePoints ℝ (K : Set E)).ncard = 6 := by
    omega
  · have hb := hb1 fun G hG ↦ by have := hlt G hG; omega
    have h4 := hKP.natCard_rank_eq_choose (k := 3) (by rw [hd, h])
    rw [hd] at h4
    have h4' : Nat.card {C : Face (K : Set E) // C.rank = 3} = 4 := by simpa using h4
    left
    refine ⟨h, h4', ?_⟩
    rw [h, h4'] at hb
    omega
  · have hb := hb1 fun G hG ↦ by have := hlt G hG; omega
    obtain ⟨h5, -⟩ := five_vertex_counts hKP hd h
    rw [h] at hb
    rcases h5 with ⟨-, h5⟩ | ⟨-, h5⟩
    · rw [h5] at hb
      right; left
      exact ⟨h, h5, by omega⟩
    · rw [h5] at hb
      right; right; left
      exact ⟨h, h5, by omega⟩
  · by_cases hpent : ∃ G : Face (K : Set E), G.rank = 3 ∧ (extremePoints ℝ (G : Set E)).ncard = 5
    · obtain ⟨G, hG, hG5⟩ := hpent
      obtain ⟨h1, h2⟩ := hKP.natCard_rank_three_eq_six_of_pentagon hd h hG hG5
      right; right; right; left
      exact ⟨h, ⟨G, hG, hG5⟩, h1, by exact_mod_cast h2⟩
    · have hcap : ∀ G : Face (K : Set E), G.rank = 3 →
          (extremePoints ℝ (G : Set E)).ncard ≤ 4 := fun G hG ↦ by
        have := hlt G hG
        have : (extremePoints ℝ (G : Set E)).ncard ≠ 5 := fun h5 ↦ hpent ⟨G, hG, h5⟩
        omega
      have hb := hb1 hcap
      have h3 := hKP.squareCount_le_three_of_ncard_eq_six hd h hcap
      rw [h] at hb
      right; right; right; right
      exact ⟨h, fun G hG h5 ↦ hpent ⟨G, hG, h5⟩, by omega, h3⟩

/-- The weight `w(K) = θ(K) - [K is a triangular bipyramid]` of a facet. At a facet of kind (N)
(six vertices, no pentagon, a square) it is `2 - j(K)` with `1 ≤ j(K) ≤ 3`; at every other facet
it is nonnegative. -/
private theorem weight_cases {X : Set E} (hX : PolytopeSet X)
    (h6 : ∀ K : Face X, K.rank = 4 → (extremePoints ℝ (K : Set E)).ncard ≤ 6)
    {K : Face X} (hK : K.rank = 4) :
    ((extremePoints ℝ (K : Set E)).ncard = 6 ∧
        (∀ G : Face (K : Set E), G.rank = 3 → (extremePoints ℝ (G : Set E)).ncard ≠ 5) ∧
        1 ≤ squareCount (K : Set E) →
      ((Nat.card {C : Face (K : Set E) // C.rank = 3} : ℤ) -
          (extremePoints ℝ (K : Set E)).ncard) -
        (if (extremePoints ℝ (K : Set E)).ncard = 5 ∧
          Nat.card {C : Face (K : Set E) // C.rank = 3} = 6 then 1 else 0) =
        2 - squareCount (K : Set E) ∧ squareCount (K : Set E) ≤ 3) ∧
      (¬ ((extremePoints ℝ (K : Set E)).ncard = 6 ∧
        (∀ G : Face (K : Set E), G.rank = 3 → (extremePoints ℝ (G : Set E)).ncard ≠ 5) ∧
        1 ≤ squareCount (K : Set E)) →
      0 ≤ ((Nat.card {C : Face (K : Set E) // C.rank = 3} : ℤ) -
          (extremePoints ℝ (K : Set E)).ncard) -
        (if (extremePoints ℝ (K : Set E)).ncard = 5 ∧
          Nat.card {C : Face (K : Set E) // C.rank = 3} = 6 then 1 else 0)) := by
  have hj0 : 0 ≤ squareCount (K : Set E) := Int.natCast_nonneg _
  rcases facet_kinds hX h6 hK with h | h | h | h | h
  · exact ⟨fun hP ↦ absurd hP.1 (by omega), fun _ ↦ by split_ifs <;> omega⟩
  · exact ⟨fun hP ↦ absurd hP.1 (by omega), fun _ ↦ by split_ifs <;> omega⟩
  · exact ⟨fun hP ↦ absurd hP.1 (by omega), fun _ ↦ by split_ifs <;> omega⟩
  · obtain ⟨G, hG, hG5⟩ := h.2.1
    exact ⟨fun hP ↦ absurd hG5 (hP.2.1 G hG), fun _ ↦ by split_ifs <;> omega⟩
  · refine ⟨fun hP ↦ ?_, fun hP ↦ ?_⟩
    · split_ifs <;> omega
    · have hj : squareCount (K : Set E) = 0 := by
        by_contra hne
        exact hP ⟨h.1, h.2.1, by omega⟩
      split_ifs <;> omega

/-! ### The double count -/

/-- `Δ = η + ∑_K w(K)`, where `w(K) = θ(K) - [K is a triangular bipyramid]`. -/
private theorem finsum_eq_natCard_bipyramids_add_weight {X : Set E}
    [Fintype {K : Face X // K.rank = 4}] :
    ∑ᶠ K : {K : Face X // K.rank = 4},
        ((Nat.card {C : Face (K : Set E) // C.rank = 3} : ℤ) -
          (extremePoints ℝ (K : Set E)).ncard) =
      (Nat.card {K : Face X // K.rank = 4 ∧ (extremePoints ℝ (K : Set E)).ncard = 5 ∧
        Nat.card {C : Face (K : Set E) // C.rank = 3} = 6} : ℤ) +
      ∑ K : {K : Face X // K.rank = 4},
        (((Nat.card {C : Face (K.val : Set E) // C.rank = 3} : ℤ) -
          (extremePoints ℝ (K.val : Set E)).ncard) -
          if (extremePoints ℝ (K.val : Set E)).ncard = 5 ∧
            Nat.card {C : Face (K.val : Set E) // C.rank = 3} = 6 then 1 else 0) := by
  have h : (Nat.card {K : Face X // K.rank = 4 ∧ (extremePoints ℝ (K : Set E)).ncard = 5 ∧
      Nat.card {C : Face (K : Set E) // C.rank = 3} = 6} : ℤ) =
      ∑ K : {K : Face X // K.rank = 4},
        if (extremePoints ℝ (K.val : Set E)).ncard = 5 ∧
          Nat.card {C : Face (K.val : Set E) // C.rank = 3} = 6 then (1 : ℤ) else 0 := by
    rw [Finset.sum_boole, Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun K : Face X ↦ K.rank = 4) fun K : Face X ↦ (extremePoints ℝ (K : Set E)).ncard = 5 ∧
        Nat.card {C : Face (K : Set E) // C.rank = 3} = 6).symm, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  rw [finsum_eq_sum_of_fintype, h]
  simp only [Finset.sum_sub_distrib]
  ring

open scoped Classical in
/-- The squares of a facet `K` of kind (N) (six vertices) are exactly the non-QQ squares of `X`
below `K`: a QQ square lies only in facets with five vertices. -/
private theorem squareCount_eq_card_filter {X : Set E} {K : Face X} (hK : K.rank = 4)
    (hK6 : (extremePoints ℝ (K : Set E)).ncard = 6) (𝒮 : Finset (Face X))
    (h𝒮 : ∀ C : Face X, C ∈ 𝒮 ↔ C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      ¬ C.IsQQSquare) :
    squareCount (K : Set E) = (𝒮.filter fun C ↦ C ≤ K).card := by
  have hnat : Nat.card {D : Face (K : Set E) // D.rank = 3 ∧
      (extremePoints ℝ (D : Set E)).ncard = 4} = (𝒮.filter fun C ↦ C ≤ K).card := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun D ↦ ⟨K.ofFace D.val, ?_⟩
        invFun := fun C ↦ ⟨⟨C.val, C.val.isFaceOf.of_subset K.isFaceOf
          (Finset.mem_filter.1 C.property).2⟩, ?_, ?_⟩
        left_inv := fun D ↦ rfl
        right_inv := fun C ↦ rfl }
    · refine Finset.mem_filter.2 ⟨(h𝒮 _).2 ⟨D.property.1, D.property.2, fun hq ↦ ?_⟩,
        D.val.isFaceOf.isExtreme.subset⟩
      have := (hq.2.2 K hK D.val.isFaceOf.isExtreme.subset).1
      omega
    · exact ((h𝒮 _).1 (Finset.mem_filter.1 C.property).1).1
    · exact ((h𝒮 _).1 (Finset.mem_filter.1 C.property).1).2.1
  rw [squareCount, hnat]

/-- **Counts for the QQ square analysis**: there are `n` facets of kind (N) and `a` squares shared
by two
of them, with `Δ - η ≥ 2 n - a - t`, `n = 0` if `t = 0`, `1 ≤ n` if `t > 0`, `2 a + n ≤ n²` and
`2 a ≤ 3 n`. -/
private theorem exists_counts {X : Set E} (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h6 : ∀ K : Face X, K.rank = 4 → (extremePoints ℝ (K : Set E)).ncard ≤ 6) :
    ∃ n a : ℕ, 2 * (n : ℤ) - a - (squareCount X - qqSquareCount X) ≤
        ∑ᶠ K : {K : Face X // K.rank = 4},
          ((Nat.card {C : Face (K : Set E) // C.rank = 3} : ℤ) -
            (extremePoints ℝ (K : Set E)).ncard) -
        (Nat.card {K : Face X // K.rank = 4 ∧ (extremePoints ℝ (K : Set E)).ncard = 5 ∧
          Nat.card {C : Face (K : Set E) // C.rank = 3} = 6} : ℤ) ∧
      (squareCount X - qqSquareCount X = 0 → n = 0) ∧
      (0 < squareCount X - qqSquareCount X → 1 ≤ n) ∧ 2 * a + n ≤ n * n ∧ 2 * a ≤ 3 * n := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite (Face X)
  have := Fintype.ofFinite {K : Face X // K.rank = 4}
  obtain ⟨P, hP⟩ : ∃ P : Face X → Prop, ∀ K : Face X, P K ↔
      ((extremePoints ℝ (K : Set E)).ncard = 6 ∧
        (∀ G : Face (K : Set E), G.rank = 3 → (extremePoints ℝ (G : Set E)).ncard ≠ 5) ∧
        1 ≤ squareCount (K : Set E)) := ⟨_, fun _ ↦ Iff.rfl⟩
  obtain ⟨F4, hF4⟩ : ∃ F4 : Finset (Face X), ∀ K, K ∈ F4 ↔ K.rank = 4 :=
    ⟨Finset.univ.filter fun K ↦ K.rank = 4, by simp⟩
  obtain ⟨𝒩, h𝒩⟩ : ∃ 𝒩 : Finset (Face X), ∀ K, K ∈ 𝒩 ↔ K.rank = 4 ∧ P K :=
    ⟨Finset.univ.filter fun K ↦ K.rank = 4 ∧ P K, by simp⟩
  obtain ⟨𝒮, h𝒮⟩ : ∃ 𝒮 : Finset (Face X), ∀ C, C ∈ 𝒮 ↔
      C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧ ¬ C.IsQQSquare :=
    ⟨Finset.univ.filter fun C ↦ C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      ¬ C.IsQQSquare, by simp⟩
  have ht : squareCount X - qqSquareCount X = 𝒮.card := by
    rw [hX.squareCount_sub_qqSquareCount]
    congr 1
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun C ↦ (h𝒮 C).symm)
  -- the weights
  have hw := fun K : Face X ↦ fun hK : K.rank = 4 ↦ weight_cases hX h6 hK
  have hN : ∀ K ∈ 𝒩, K.rank = 4 ∧ (extremePoints ℝ (K : Set E)).ncard = 6 ∧
      1 ≤ squareCount (K : Set E) ∧ squareCount (K : Set E) ≤ 3 := fun K hK ↦ by
    obtain ⟨hK4, hPK⟩ := (h𝒩 K).1 hK
    have hPK' := (hP K).1 hPK
    exact ⟨hK4, hPK'.1, hPK'.2.2, ((hw K hK4).1 hPK').2⟩
  have hΔ : ∑ᶠ K : {K : Face X // K.rank = 4},
        ((Nat.card {C : Face (K : Set E) // C.rank = 3} : ℤ) -
          (extremePoints ℝ (K : Set E)).ncard) -
        (Nat.card {K : Face X // K.rank = 4 ∧ (extremePoints ℝ (K : Set E)).ncard = 5 ∧
          Nat.card {C : Face (K : Set E) // C.rank = 3} = 6} : ℤ) ≥
      ∑ K ∈ 𝒩, (2 - squareCount (K : Set E)) := by
    rw [finsum_eq_natCard_bipyramids_add_weight, add_sub_cancel_left]
    set w : Face X → ℤ := fun K ↦
      ((Nat.card {C : Face (K : Set E) // C.rank = 3} : ℤ) -
          (extremePoints ℝ (K : Set E)).ncard) -
        (if (extremePoints ℝ (K : Set E)).ncard = 5 ∧
          Nat.card {C : Face (K : Set E) // C.rank = 3} = 6 then 1 else 0) with hwdef
    have hsub : ∑ K : {K : Face X // K.rank = 4}, w K.val = ∑ K ∈ F4, w K :=
      (Finset.sum_subtype F4 hF4 w).symm
    rw [show (∑ K : {K : Face X // K.rank = 4},
        (((Nat.card {C : Face (K.val : Set E) // C.rank = 3} : ℤ) -
          (extremePoints ℝ (K.val : Set E)).ncard) -
          if (extremePoints ℝ (K.val : Set E)).ncard = 5 ∧
            Nat.card {C : Face (K.val : Set E) // C.rank = 3} = 6 then 1 else 0)) =
        ∑ K : {K : Face X // K.rank = 4}, w K.val from rfl, hsub,
      ← Finset.sum_filter_add_sum_filter_not F4 P]
    have h1 : F4.filter P = 𝒩 := by
      ext K
      rw [Finset.mem_filter, hF4, h𝒩]
    rw [h1]
    have h2 : ∑ K ∈ 𝒩, (2 - squareCount (K : Set E)) = ∑ K ∈ 𝒩, w K :=
      Finset.sum_congr rfl fun K hK ↦
        ((hw K ((h𝒩 K).1 hK).1).1 ((hP K).1 ((h𝒩 K).1 hK).2)).1.symm
    have h3 : 0 ≤ ∑ K ∈ F4.filter fun K ↦ ¬ P K, w K :=
      Finset.sum_nonneg fun K hK ↦ by
        obtain ⟨hK4, hPK⟩ := Finset.mem_filter.1 hK
        exact (hw K ((hF4 K).1 hK4)).2 (fun h ↦ hPK ((hP K).2 h))
    rw [h2]
    linarith
  -- (α): the squares of a facet in `𝒩` are the squares in `𝒮` below it
  have hj : ∀ K ∈ 𝒩, squareCount (K : Set E) = (𝒮.filter fun C ↦ C ≤ K).card :=
    fun K hK ↦ squareCount_eq_card_filter (hN K hK).1 (hN K hK).2.1 𝒮 h𝒮
  -- (β): every square of `𝒮` lies in a facet of `𝒩`
  have hβ : ∀ C ∈ 𝒮, ∃ K ∈ 𝒩, C ≤ K := fun C hC ↦ by
    obtain ⟨hC3, hC4, hq⟩ := (h𝒮 C).1 hC
    obtain ⟨G, hG, hCG, hGs⟩ : ∃ G : Face X, G.rank = 4 ∧ C ≤ G ∧
        ¬ ((extremePoints ℝ (G : Set E)).ncard = 5 ∧
          Nat.card {K : Face (G : Set E) // K.rank = 3} = 5) := by
      by_contra h
      refine hq ⟨hC3, hC4, fun G hG hCG ↦ ?_⟩
      by_contra h'
      exact h ⟨G, hG, hCG, h'⟩
    have hj1 := one_le_squareCount_of_le hX hC3 hC4 hCG
    refine ⟨G, (h𝒩 G).2 ⟨hG, (hP G).2 ?_⟩, hCG⟩
    rcases facet_kinds hX h6 hG with h | h | h | h | h
    · omega
    · exact absurd ⟨h.1, h.2.1⟩ hGs
    · omega
    · omega
    · exact ⟨h.1, h.2.1, hj1⟩
  -- (two facets contain a square)
  have hm2 : ∀ C ∈ 𝒮, (𝒩.filter fun K ↦ C ≤ K).card ≤ 2 := fun C hC ↦ by
    have hC3 := ((h𝒮 C).1 hC).1
    have h2 := natCard_facets_ge_ridge hX (k := 2) (by omega) C (by omega)
    calc (𝒩.filter fun K ↦ C ≤ K).card
        = Nat.card {K : Face X // K ∈ 𝒩.filter fun K ↦ C ≤ K} := by
          rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ ≤ Nat.card {F : Face X // C ≤ F ∧ F.rank = 2 + 2} := by
          refine Nat.card_le_card_of_injective (fun K ↦ ⟨K.val, ?_⟩) fun K K' h ↦ ?_
          · obtain ⟨hK, hCK⟩ := Finset.mem_filter.1 K.property
            exact ⟨hCK, (hN K.val hK).1⟩
          · exact Subtype.ext (Subtype.mk.inj h)
      _ = 2 := h2
  -- the double count `∑_{K ∈ 𝒩} j(K) = ∑_{C ∈ 𝒮} m(C)`
  have hdc : ∑ K ∈ 𝒩, (𝒮.filter fun C ↦ C ≤ K).card =
      ∑ C ∈ 𝒮, (𝒩.filter fun K ↦ C ≤ K).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun K C ↦ C ≤ K)
  set a := (𝒮.filter fun C ↦ 2 ≤ (𝒩.filter fun K ↦ C ≤ K).card).card with ha
  set n := 𝒩.card with hn
  -- `∑ m ≤ t + a` and `2 a ≤ ∑ m`
  have hSa : ∑ C ∈ 𝒮, (𝒩.filter fun K ↦ C ≤ K).card ≤ 𝒮.card + a := by
    have : ∑ C ∈ 𝒮, (𝒩.filter fun K ↦ C ≤ K).card ≤
        ∑ C ∈ 𝒮, (1 + if 2 ≤ (𝒩.filter fun K ↦ C ≤ K).card then 1 else 0) :=
      Finset.sum_le_sum fun C hC ↦ by
        have := hm2 C hC
        split_ifs <;> omega
    rw [Finset.sum_add_distrib, Finset.sum_boole] at this
    simpa [ha, Finset.filter_congr_decidable] using this
  have h2a : 2 * a ≤ ∑ C ∈ 𝒮, (𝒩.filter fun K ↦ C ≤ K).card := by
    calc 2 * a = ∑ _C ∈ 𝒮.filter (fun C ↦ 2 ≤ (𝒩.filter fun K ↦ C ≤ K).card), 2 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ C ∈ 𝒮.filter (fun C ↦ 2 ≤ (𝒩.filter fun K ↦ C ≤ K).card),
          (𝒩.filter fun K ↦ C ≤ K).card :=
          Finset.sum_le_sum fun C hC ↦ (Finset.mem_filter.1 hC).2
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  -- `2 a ≤ n (n - 1)`: two facets share at most one `2`-face
  have hoff : 2 * a + n ≤ n * n := by
    have h1 : 2 * a ≤ ((𝒮.filter fun C ↦ 2 ≤ (𝒩.filter fun K ↦ C ≤ K).card).sigma
        fun C ↦ (𝒩.filter fun K ↦ C ≤ K).offDiag).card := by
      rw [Finset.card_sigma, ha]
      calc 2 * (𝒮.filter fun C ↦ 2 ≤ (𝒩.filter fun K ↦ C ≤ K).card).card
          = ∑ _C ∈ 𝒮.filter (fun C ↦ 2 ≤ (𝒩.filter fun K ↦ C ≤ K).card), 2 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun C hC ↦ by
            rw [Finset.offDiag_card]
            have := (Finset.mem_filter.1 hC).2
            have := Nat.mul_le_mul_right (𝒩.filter fun K ↦ C ≤ K).card this
            omega
    have h2 : ((𝒮.filter fun C ↦ 2 ≤ (𝒩.filter fun K ↦ C ≤ K).card).sigma
        fun C ↦ (𝒩.filter fun K ↦ C ≤ K).offDiag).card ≤ 𝒩.offDiag.card := by
      refine Finset.card_le_card_of_injOn (fun p ↦ p.2) (fun p hp ↦ ?_) ?_
      · obtain ⟨-, hp⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hp)
        obtain ⟨hx, hy, hxy⟩ := Finset.mem_offDiag.1 hp
        exact Finset.mem_coe.2 (Finset.mem_offDiag.2
          ⟨(Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hy).1, hxy⟩)
      · rintro ⟨C, K, K'⟩ hp ⟨C', L, L'⟩ hq hpq
        obtain ⟨hC, hp⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hp)
        obtain ⟨hC', hq⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hq)
        obtain ⟨hK, hK', hKK'⟩ := Finset.mem_offDiag.1 hp
        obtain ⟨hL, hL', -⟩ := Finset.mem_offDiag.1 hq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq
        obtain ⟨hKn, hCK⟩ := Finset.mem_filter.1 hK
        obtain ⟨hKn', hCK'⟩ := Finset.mem_filter.1 hK'
        obtain ⟨-, hC'K⟩ := Finset.mem_filter.1 hL
        obtain ⟨-, hC'K'⟩ := Finset.mem_filter.1 hL'
        have hC3 : C.rank = 3 := ((h𝒮 C).1 (Finset.mem_filter.1 hC).1).1
        have hC3' : C'.rank = 3 := ((h𝒮 C').1 (Finset.mem_filter.1 hC').1).1
        have hK4 : K.rank = 4 := (hN K hKn).1
        have hK4' : K'.rank = 4 := (hN K' hKn').1
        have e1 := Face.coe_inter_eq_of_rank_eq_add_one hX (A := C) (R₁ := K) (R₂ := K')
          hCK hCK' (by omega) (by omega) hKK'
        have e2 := Face.coe_inter_eq_of_rank_eq_add_one hX (A := C') (R₁ := K) (R₂ := K')
          hC'K hC'K' (by omega) (by omega) hKK'
        have hCC' : C = C' := SetLike.coe_injective (e1.symm.trans e2)
        subst hCC'
        rfl
    rw [Finset.offDiag_card, ← hn] at h2
    have := Nat.le_mul_self n
    omega
  -- `j ≤ 3`, `1 ≤ j`
  have hs3 : ∑ K ∈ 𝒩, squareCount (K : Set E) ≤ 3 * n := by
    calc ∑ K ∈ 𝒩, squareCount (K : Set E) ≤ ∑ _K ∈ 𝒩, (3 : ℤ) :=
          Finset.sum_le_sum fun K hK ↦ (hN K hK).2.2.2
      _ = 3 * n := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hs1 : (n : ℤ) ≤ ∑ K ∈ 𝒩, squareCount (K : Set E) := by
    calc (n : ℤ) = ∑ _K ∈ 𝒩, (1 : ℤ) := by simp [hn]
      _ ≤ _ := Finset.sum_le_sum fun K hK ↦ (hN K hK).2.2.1
  have hsN : ∑ K ∈ 𝒩, squareCount (K : Set E) =
      ∑ C ∈ 𝒮, (𝒩.filter fun K ↦ C ≤ K).card := by
    rw [Finset.sum_congr rfl hj]
    exact_mod_cast hdc
  have hsum2 : ∑ K ∈ 𝒩, (2 - squareCount (K : Set E)) = 2 * n - ∑ K ∈ 𝒩, squareCount (K : Set E) :=
  by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    simp [hn, mul_comm]
  refine ⟨n, a, ?_, fun h0 ↦ ?_, fun hpos ↦ ?_, hoff, ?_⟩
  · rw [ht]
    have := hΔ
    rw [hsum2] at this
    have hSa' : ((∑ C ∈ 𝒮, (𝒩.filter fun K ↦ C ≤ K).card : ℕ) : ℤ) ≤ (𝒮.card : ℤ) + a := by
      exact_mod_cast hSa
    linarith
  · rw [ht] at h0
    have h0' : 𝒮.card = 0 := by exact_mod_cast h0
    omega
  · rw [ht] at hpos
    have : 0 < 𝒮.card := by exact_mod_cast hpos
    obtain ⟨C, hC⟩ := Finset.card_pos.1 this
    obtain ⟨K, hK, -⟩ := hβ C hC
    exact Finset.card_pos.2 ⟨K, hK⟩
  · omega

/-! ### Part (d) -/

/-- **(d), `t = 0`**: let `X` be a `4`-polytope whose facets have at most six vertices
and which has no square that is not QQ. Then `η ≤ Δ`, where `η` is the number of triangular
bipyramid facets (five vertices and six `2`-faces) and `Δ = ∑_K θ(K)`, `θ(K) = f₂(K) - f₀(K)`,
over the facets `K`. -/
theorem natCard_bipyramids_le_finsum_of_squareCount_eq {X : Set E}
    (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h6 : ∀ K : Face X, K.rank = 4 → (extremePoints ℝ (K : Set E)).ncard ≤ 6)
    (ht : squareCount X = qqSquareCount X) :
    (Nat.card {K : Face X // K.rank = 4 ∧ (extremePoints ℝ (K : Set E)).ncard = 5 ∧
        Nat.card {C : Face (K : Set E) // C.rank = 3} = 6} : ℤ) ≤
      ∑ᶠ K : {K : Face X // K.rank = 4},
        ((Nat.card {C : Face (K : Set E) // C.rank = 3} : ℤ) -
          (extremePoints ℝ (K : Set E)).ncard) := by
  obtain ⟨n, a, h1, h2, -, -, h5⟩ := exists_counts hX h4 h6
  have hn := h2 (by omega)
  subst hn
  have : a = 0 := by omega
  subst this
  push_cast at h1
  omega

/-- **(d), `t > 0`**: let `X` be a `4`-polytope whose facets have at most six vertices
and which has `t = s - b_QQ > 0` squares that are not QQ. Then `η + 2 - t ≤ Δ`, with `η`, `Δ` as
in `natCard_bipyramids_le_finsum_of_squareCount_eq`. -/
theorem natCard_bipyramids_add_two_sub_le_finsum_of_qqSquareCount_lt {X : Set E}
    (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h6 : ∀ K : Face X, K.rank = 4 → (extremePoints ℝ (K : Set E)).ncard ≤ 6)
    (ht : qqSquareCount X < squareCount X) :
    (Nat.card {K : Face X // K.rank = 4 ∧ (extremePoints ℝ (K : Set E)).ncard = 5 ∧
        Nat.card {C : Face (K : Set E) // C.rank = 3} = 6} : ℤ) + 2 -
        (squareCount X - qqSquareCount X) ≤
      ∑ᶠ K : {K : Face X // K.rank = 4},
        ((Nat.card {C : Face (K : Set E) // C.rank = 3} : ℤ) -
          (extremePoints ℝ (K : Set E)).ncard) := by
  obtain ⟨n, a, h1, -, h3, h4', h5⟩ := exists_counts hX h4 h6
  have hn := h3 (by omega)
  have h2 : 2 ≤ 2 * (n : ℤ) - a := by
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n <;> omega
    · omega
  omega

end PolytopeSet

end KalaiD5
