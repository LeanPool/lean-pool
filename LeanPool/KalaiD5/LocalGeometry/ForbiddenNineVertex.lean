/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.ForbiddenNinePrisms

/-!
# The forbidden face vector `(9, 21, 21, 9)`: Step 8 (a)-(c), a simple vertex

Throughout, `X` is a polytope of dimension `4` with `9` vertices, `21` faces of rank `2` (edges) and
`9` faces of rank `4` (facets). Write `Pr = simplexModel 2 ×ˢ simplexModel 1` (shorthand of this
text only), `g = toricG2 X`, `f₀ G` for `(extremePoints ℝ (G : Set E)).ncard`,
`θ(K) = f₂(K) - f₀(K)` for a facet `K`, and `p` for the number of prism facets; Step 7
(`KalaiD5/LocalGeometry/ForbiddenNinePrisms.lean`) gives `p = 2`.
* The head of Step 8, `PolytopeSet.toricG2_eq_zero_of_nine`: `2 + g ≤ p = 2` and `g ≥ 0`.
* (8a) Step 6 gives a square `Q` in two prisms `P₁ ≠ P₂`, so `Q = P₁ ∩ P₂` and `P₁, P₂` are all the
  prisms. Their squares number `3 + 3 - 1 = 5 = Δ₂(X)`, so every other `2`-face is a triangle.
* (8b) `V(P₁) ∪ V(P₂)` has `6 + 6 - 4 = 8` vertices, so a vertex `w` lies off `P₁` and `P₂`. The
  `9 + 9 - 4 = 14` edges in `P₁` or `P₂` miss `w`, so `deg w ≤ 7`; every `2`-face at `w` is a
  triangle by (8a), and the nine triangle degree lemma gives `deg w = 4`.
* (8c) The moments `ι(K) + θ(K) ≥ 0` (`facet_moment_bounds`, with `ι` the prism indicator) sum to
  `p - 2 - g = 0`, so `θ(K) = 0` off the prisms; a facet through `w` is not a prism, so it has
  `f₂ = f₀`, hence not seven vertices (Step 4), hence at most six (Step 3).
The main result is `PolytopeSet.exists_simple_vertex_of_nine`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- The vertices of a face `G` of `X` are the vertices of `X` in `G`. -/
private theorem mem_extremePoints_face_iff' (G : Face X) {w : E} :
    w ∈ extremePoints ℝ (G : Set E) ↔ w ∈ (G : Set E) ∧ w ∈ extremePoints ℝ X := by
  have hG : IsFaceOf (G : Set E) X := G.isFaceOf
  rw [hG.extremePoints_eq]
  rfl

/-- **The forbidden nine theorem, the head of Step 8**: at `(f₀, f₁, f₃) = (9, 21, 9)` the toric
`g₂` vanishes, since `2 + g ≤ p = 2` (Steps 5 and 7) and `g ≥ 0` (`toricG2_nonneg`). -/
theorem toricG2_eq_zero_of_nine (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h0 : (extremePoints ℝ X).ncard = 9) (h1 : Nat.card {K : Face X // K.rank = 2} = 21)
    (h3 : Nat.card {K : Face X // K.rank = 4} = 9) :
    toricG2 X = 0 := by
  have hb := (prism_bounds_of_nine hX h4 h0 h1 h3).1
  rw [natCard_prisms_eq_two_of_nine hX h4 h0 h1 h3] at hb
  have hg := toricG2_nonneg hX (by omega)
  push_cast at hb
  omega

/-- **Step (8c)**: a facet `K` that is not a prism has `θ(K) = 0`, that is `f₂(K) = f₀(K)`. The
moments `ι(K) + θ(K) ≥ 0` (`facet_moment_bounds`) sum to `p + ∑ θ = 2 + (-2 - g) = 0`, using
`∑ θ = (3 u - z) - (2 v - 2 e + 2 u)` (`finsum_ridgeMoment_ridges`,
`finsum_natCard_rank_three_ridges`), so each vanishes, and `ι(K) = 0`. -/
private theorem natCard_twoFaces_facet_eq_of_nine (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h0 : (extremePoints ℝ X).ncard = 9)
    (h1 : Nat.card {K : Face X // K.rank = 2} = 21)
    (h3 : Nat.card {K : Face X // K.rank = 4} = 9) (K : Face X) (hK : K.rank = 4)
    (hKP : ¬ CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)) :
    Nat.card {G : Face (K : Set E) // G.rank = 3} = (extremePoints ℝ (K : Set E)).ncard := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {R : Face X // R.rank = 4}
  have hp := sum_ite_prism_eq (X := X)
  rw [natCard_prisms_eq_two_of_nine hX h4 h0 h1 h3] at hp
  have hA : ∑ R : {R : Face X // R.rank = 4},
      (2 * ((Nat.card {G : Face ((R : Face X) : Set E) // G.rank = 3} : ℤ) - 4) -
        (((extremePoints ℝ ((R : Face X) : Set E)).ncard : ℤ) - 4)) =
      3 * charge X - flagDefect X := by
    rw [← finsum_eq_sum_of_fintype]
    exact hX.finsum_ridgeMoment_ridges h4
  have hB : ∑ R : {R : Face X // R.rank = 4},
      ((Nat.card {G : Face ((R : Face X) : Set E) // G.rank = 3} : ℤ) - 4) =
      2 * vertexSurplus X - 2 * facetSurplus X + 2 * charge X := by
    rw [← finsum_eq_sum_of_fintype]
    exact hX.finsum_natCard_rank_three_ridges h4
  have hz := flagDefect_eq_of_nine hX h4 h0 h1 h3
  have hg := toricG2_eq_zero_of_nine hX h4 h0 h1 h3
  simp only [vertexSurplus, facetSurplus, charge, h0, h1, h3] at hA hB hz
  push_cast at hA hB
  have hθ : ∑ R : {R : Face X // R.rank = 4},
      ((Nat.card {G : Face ((R : Face X) : Set E) // G.rank = 3} : ℤ) -
        ((extremePoints ℝ ((R : Face X) : Set E)).ncard : ℤ)) = -2 := by
    have e : ∀ R : {R : Face X // R.rank = 4},
        ((Nat.card {G : Face ((R : Face X) : Set E) // G.rank = 3} : ℤ) -
          ((extremePoints ℝ ((R : Face X) : Set E)).ncard : ℤ)) =
        (2 * ((Nat.card {G : Face ((R : Face X) : Set E) // G.rank = 3} : ℤ) - 4) -
          (((extremePoints ℝ ((R : Face X) : Set E)).ncard : ℤ) - 4)) -
        ((Nat.card {G : Face ((R : Face X) : Set E) // G.rank = 3} : ℤ) - 4) := fun R ↦ by ring
    rw [Finset.sum_congr rfl fun R _ ↦ e R, Finset.sum_sub_distrib, hA, hB, hz, hg]
    norm_num
  have key := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    fun (R : {R : Face X // R.rank = 4}) _ ↦ (facet_moment_bounds hX h4 h0 h1 h3 R.val R.property).1
  have h := key.1 (by rw [Finset.sum_add_distrib, hp, hθ]; norm_num) ⟨K, hK⟩ (Finset.mem_univ _)
  rw [prismInd_of_neg hKP] at h
  dsimp only at h
  omega

/-- **Step (8a), the two prisms**: there are prisms `P₁ ≠ P₂` meeting in a square `Q = P₁ ∩ P₂`, and
they are the only prisms. Step 6 at `p = 2`, `g = 0` gives `3 · 2 ≤ 5 + b`, so a square `Q` lies in
two prisms, which meet exactly in `Q` (`Face.coe_inter_eq_of_rank_eq_add_one`); and `p = 2`. -/
private theorem exists_two_prisms_of_nine (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h0 : (extremePoints ℝ X).ncard = 9)
    (h1 : Nat.card {K : Face X // K.rank = 2} = 21)
    (h3 : Nat.card {K : Face X // K.rank = 4} = 9) :
    ∃ P₁ P₂ Q : Face X, P₁ ≠ P₂ ∧
      (P₁.rank = 4 ∧ CombEquiv (P₁ : Set E) (simplexModel 2 ×ˢ simplexModel 1)) ∧
      (P₂.rank = 4 ∧ CombEquiv (P₂ : Set E) (simplexModel 2 ×ˢ simplexModel 1)) ∧
      Q.rank = 3 ∧ (extremePoints ℝ (Q : Set E)).ncard = 4 ∧ (Q : Set E) = (P₁ : Set E) ∩ P₂ ∧
      ∀ L : Face X, L.rank = 4 → CombEquiv (L : Set E) (simplexModel 2 ×ˢ simplexModel 1) →
        L = P₁ ∨ L = P₂ := by
  have := hX.finite_face
  have hp2 := natCard_prisms_eq_two_of_nine hX h4 h0 h1 h3
  have h6 := three_mul_prisms_le_of_nine hX h4 h0 h1 h3
  rw [hp2, toricG2_eq_zero_of_nine hX h4 h0 h1 h3] at h6
  have hb : 0 < Nat.card {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      2 ≤ Nat.card {K : Face X // K.rank = 4 ∧ C ≤ K ∧
        CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)}} := by
    push_cast at h6
    omega
  obtain ⟨⟨Q, hQ3, hQ4, h2⟩⟩ := (Nat.card_pos_iff.1 hb).1
  have : Nontrivial {K : Face X // K.rank = 4 ∧ Q ≤ K ∧
      CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)} :=
    Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨⟨P₁, hP₁4, hQP₁, hP₁⟩, ⟨P₂, hP₂4, hQP₂, hP₂⟩, hne⟩ := exists_pair_ne
    {K : Face X // K.rank = 4 ∧ Q ≤ K ∧ CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)}
  have hne' : P₁ ≠ P₂ := fun h ↦ hne (Subtype.ext h)
  refine ⟨P₁, P₂, Q, hne', ⟨hP₁4, hP₁⟩, ⟨hP₂4, hP₂⟩, hQ3, hQ4,
    (Face.coe_inter_eq_of_rank_eq_add_one hX hQP₁ hQP₂ (by omega) (by omega) hne').symm,
    fun L hL hLP ↦ ?_⟩
  by_contra! hL'
  obtain ⟨y, -, huniq⟩ := (Nat.card_eq_two_iff' (⟨P₁, hP₁4, hP₁⟩ : {K : Face X // K.rank = 4 ∧
    CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)})).1 hp2
  have e₂ := huniq ⟨P₂, hP₂4, hP₂⟩ fun h ↦ hne' (congrArg Subtype.val h).symm
  have eL := huniq ⟨L, hL, hLP⟩ fun h ↦ hL'.1 (congrArg Subtype.val h)
  exact hL'.2 (congrArg Subtype.val (eL.trans e₂.symm))

section TwoPrisms

variable {P₁ P₂ Q : Face X} (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
  (hP₁ : P₁.rank = 4 ∧ CombEquiv (P₁ : Set E) (simplexModel 2 ×ˢ simplexModel 1))
  (hP₂ : P₂.rank = 4 ∧ CombEquiv (P₂ : Set E) (simplexModel 2 ×ˢ simplexModel 1))
  (hQ3 : Q.rank = 3) (hQ4 : (extremePoints ℝ (Q : Set E)).ncard = 4)
  (hQ : (Q : Set E) = (P₁ : Set E) ∩ P₂)

include hX h4 hP₁ hP₂ hQ3 hQ in
/-- **Step (8a)**: at `(f₀, f₁, f₃) = (9, 21, 9)`, every `2`-face `C` contained in neither prism is
a triangle. The squares of `P₁` and of `P₂` are three each (`natCard_squares_below`) and share only
`Q`, so there are at least five of them; they contribute `5 = Δ₂(X)` to
`Δ₂(X) = ∑_C (f₀(C) - 3)`, whose terms are nonnegative. -/
private theorem ncard_twoFace_eq_three_of_two_prisms (h0 : (extremePoints ℝ X).ncard = 9)
    (h1 : Nat.card {K : Face X // K.rank = 2} = 21)
    (h3 : Nat.card {K : Face X // K.rank = 4} = 9) (C : Face X) (hC : C.rank = 3)
    (hC₁ : ¬ C ≤ P₁) (hC₂ : ¬ C ≤ P₂) : (extremePoints ℝ (C : Set E)).ncard = 3 := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite (Face X)
  have := Fintype.ofFinite {C : Face X // C.rank = 3}
  set A₁ := Finset.univ.filter fun D : Face X ↦
    D.rank = 3 ∧ (extremePoints ℝ (D : Set E)).ncard = 4 ∧ D ≤ P₁ with hA₁
  set A₂ := Finset.univ.filter fun D : Face X ↦
    D.rank = 3 ∧ (extremePoints ℝ (D : Set E)).ncard = 4 ∧ D ≤ P₂ with hA₂
  have hc₁ : A₁.card = 3 := by
    rw [← natCard_squares_below hX P₁ hP₁.2, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hc₂ : A₂.card = 3 := by
    rw [← natCard_squares_below hX P₂ hP₂.2, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hQeq : ∀ D ∈ A₁ ∩ A₂, D = Q := by
    intro D hD
    obtain ⟨hD₁, hD₂⟩ := Finset.mem_inter.1 hD
    obtain ⟨hD3, -, hDP₁⟩ := (Finset.mem_filter.1 hD₁).2
    have hDP₂ := (Finset.mem_filter.1 hD₂).2.2.2
    have hle : D ≤ Q := by
      change (D : Set E) ⊆ Q
      rw [hQ]
      exact fun x hx ↦ ⟨hDP₁ hx, hDP₂ hx⟩
    exact eq_of_le_of_not_lt hle fun hlt ↦ (Face.rank_strictMono hX hlt).ne (hD3.trans hQ3.symm)
  have hc₁₂ : (A₁ ∩ A₂).card ≤ 1 :=
    Finset.card_le_one.2 fun D hD D' hD' ↦ (hQeq D hD).trans (hQeq D' hD').symm
  have hU := Finset.card_union_add_card_inter A₁ A₂
  -- `Δ₂(X)` as a sum over the faces of rank `3`
  have hfs : twoFaceExcess X = ∑ D ∈ Finset.univ.filter fun D : Face X ↦ D.rank = 3,
      (((extremePoints ℝ (D : Set E)).ncard : ℤ) - 3) := by
    rw [twoFaceExcess, finsum_eq_sum_of_fintype]
    exact (Finset.sum_subtype _ (by simp) fun D : Face X ↦
      (((extremePoints ℝ (D : Set E)).ncard : ℤ) - 3)).symm
  have hΔ := hX.twoFaceExcess_eq_of_nine h4 h0 h1 h3
  rw [toricG2_eq_zero_of_nine hX h4 h0 h1 h3, hfs] at hΔ
  have hCA : C ∉ A₁ ∪ A₂ := by
    simp only [hA₁, hA₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hsub : insert C (A₁ ∪ A₂) ⊆ Finset.univ.filter fun D : Face X ↦ D.rank = 3 := by
    intro D hD
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_insert.1 hD with rfl | hD
    · exact hC
    · rcases Finset.mem_union.1 hD with hD | hD
      · exact (Finset.mem_filter.1 hD).2.1
      · exact (Finset.mem_filter.1 hD).2.1
  have hle : ∑ D ∈ insert C (A₁ ∪ A₂), (((extremePoints ℝ (D : Set E)).ncard : ℤ) - 3) ≤
      ∑ D ∈ Finset.univ.filter fun D : Face X ↦ D.rank = 3,
        (((extremePoints ℝ (D : Set E)).ncard : ℤ) - 3) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun D hD _ ↦ by
      have := three_le_ncard_extremePoints_twoFace hX D (Finset.mem_filter.1 hD).2
      omega
  rw [Finset.sum_insert hCA, hΔ] at hle
  have hA : ∑ D ∈ A₁ ∪ A₂, (((extremePoints ℝ (D : Set E)).ncard : ℤ) - 3) = (A₁ ∪ A₂).card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun D hD ↦ ?_
    have h4D : (extremePoints ℝ (D : Set E)).ncard = 4 := by
      rcases Finset.mem_union.1 hD with hD | hD
      · exact (Finset.mem_filter.1 hD).2.2.1
      · exact (Finset.mem_filter.1 hD).2.2.1
    rw [h4D]
    norm_num
  rw [hA] at hle
  have h3C := three_le_ncard_extremePoints_twoFace hX C hC
  omega

include hX hP₁ hP₂ hQ3 hQ4 hQ in
/-- **Step (8b), the vertex**: some vertex `w` of `X` lies in neither prism and in at most `7`
edges. `V(P₁) ∩ V(P₂) = V(Q)`, so `|V(P₁) ∪ V(P₂)| = 6 + 6 - 4 = 8 < 9`. The edges in `P₁` or `P₂`
number `9 + 9 - 4 = 14` (the common ones lie in the polygon `Q`,
`ncard_extremePoints_eq_natCard_edges`) and none contains `w`. -/
private theorem exists_vertex_notMem_prisms (h0 : (extremePoints ℝ X).ncard = 9)
    (h1 : Nat.card {K : Face X // K.rank = 2} = 21) :
    ∃ w ∈ extremePoints ℝ X, w ∉ (P₁ : Set E) ∧ w ∉ (P₂ : Set E) ∧
      Nat.card {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)} ≤ 7 := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite (Face X)
  have hpoly₁ : PolytopeSet (P₁ : Set E) := P₁.isFaceOf.polytopeSet hX
  have hpoly₂ : PolytopeSet (P₂ : Set E) := P₂.isFaceOf.polytopeSet hX
  have hF₁ := CombEquiv.prism_faces hpoly₁ hP₁.2
  have hF₂ := CombEquiv.prism_faces hpoly₂ hP₂.2
  -- the vertex
  have hI : extremePoints ℝ (P₁ : Set E) ∩ extremePoints ℝ (P₂ : Set E) =
      extremePoints ℝ (Q : Set E) := by
    have hf₁ : IsFaceOf (P₁ : Set E) X := P₁.isFaceOf
    have hf₂ : IsFaceOf (P₂ : Set E) X := P₂.isFaceOf
    rw [← hf₁.extremePoints_inter hf₂, ← hQ]
  have hU := Set.ncard_union_add_ncard_inter (extremePoints ℝ (P₁ : Set E))
    (extremePoints ℝ (P₂ : Set E)) hpoly₁.extremePoints_finite hpoly₂.extremePoints_finite
  rw [hI, hQ4, hF₁.2.1, hF₂.2.1] at hU
  have hsub : extremePoints ℝ (P₁ : Set E) ∪ extremePoints ℝ (P₂ : Set E) ⊆ extremePoints ℝ X :=
    union_subset (fun v hv ↦ ((mem_extremePoints_face_iff' P₁).1 hv).2)
      fun v hv ↦ ((mem_extremePoints_face_iff' P₂).1 hv).2
  have hd := Set.ncard_sdiff hsub (hX.extremePoints_finite.subset hsub)
  rw [h0] at hd
  obtain ⟨w, hwX, hw⟩ := (Set.ncard_pos (hX.extremePoints_finite.subset sdiff_subset)).1
    (show 0 < (extremePoints ℝ X \
      (extremePoints ℝ (P₁ : Set E) ∪ extremePoints ℝ (P₂ : Set E))).ncard by omega)
  have hw₁ : w ∉ (P₁ : Set E) := fun h ↦ hw (Or.inl ((mem_extremePoints_face_iff' P₁).2 ⟨h, hwX⟩))
  have hw₂ : w ∉ (P₂ : Set E) := fun h ↦ hw (Or.inr ((mem_extremePoints_face_iff' P₂).2 ⟨h, hwX⟩))
  refine ⟨w, hwX, hw₁, hw₂, ?_⟩
  -- the edges
  set Ew := Finset.univ.filter fun K : Face X ↦ K.rank = 2 ∧ w ∈ (K : Set E) with hEw
  set E₁ := Finset.univ.filter fun K : Face X ↦ (K : Set E) ⊆ P₁ ∧ K.rank = 2 with hE₁
  set E₂ := Finset.univ.filter fun K : Face X ↦ (K : Set E) ⊆ P₂ ∧ K.rank = 2 with hE₂
  have hc₁ : E₁.card = 9 := by
    rw [← hF₁.2.2.1, Face.natCard_rank_eq P₁ 2, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hc₂ : E₂.card = 9 := by
    rw [← hF₂.2.2.1, Face.natCard_rank_eq P₂ 2, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hc₁₂ : (E₁ ∩ E₂).card = 4 := by
    rw [← hQ4, hX.ncard_extremePoints_eq_natCard_edges hQ3, Nat.card_eq_fintype_card,
      Fintype.card_subtype, ← Finset.filter_and]
    congr 1
    ext K
    simp only [hQ, subset_inter_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hdisj : Disjoint Ew (E₁ ∪ E₂) := by
    rw [Finset.disjoint_left]
    intro K hK hK'
    have hwK := (Finset.mem_filter.1 hK).2.2
    rcases Finset.mem_union.1 hK' with h | h
    · exact hw₁ ((Finset.mem_filter.1 h).2.1 hwK)
    · exact hw₂ ((Finset.mem_filter.1 h).2.1 hwK)
  have hsub' : Ew ∪ (E₁ ∪ E₂) ⊆ Finset.univ.filter fun K : Face X ↦ K.rank = 2 := by
    intro K hK
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_union.1 hK with h | h
    · exact (Finset.mem_filter.1 h).2.1
    · rcases Finset.mem_union.1 h with h | h
      · exact (Finset.mem_filter.1 h).2.2
      · exact (Finset.mem_filter.1 h).2.2
  have hle := Finset.card_le_card hsub'
  rw [Finset.card_union_of_disjoint hdisj] at hle
  have hU' := Finset.card_union_add_card_inter E₁ E₂
  have hEwc : Nat.card {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)} = Ew.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h1' : (Finset.univ.filter fun K : Face X ↦ K.rank = 2).card = 21 := by
    rw [← h1, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hEwc]
  omega

end TwoPrisms

/-- **The forbidden nine theorem, Steps 8(a)-(c)**: at `(f₀, f₁, f₃) = (9, 21, 9)` there is a simple
vertex `w` (in exactly `4` edges) such that every `2`-face through `w` is a triangle and every
facet `G` through `w` has at most six vertices and `f₂(G) = f₀(G)`. The vertex `w` lies off the two
prisms `P₁, P₂` (8b); a `2`-face through `w` lies in neither prism, so it is a triangle (8a); hence
`deg w ∈ {4, 8}` (`natCard_edges_mem_eq_four_or_eight`) and `deg w ≤ 7`. A facet through
`w` is not a prism, so `θ = 0` (8c); it does not have seven vertices, as those have `θ = 1`
(`natCard_twoFaces_facet_of_seven`), so it has at most six
(`ncard_extremePoints_facet_le_seven_of_nine`). -/
theorem exists_simple_vertex_of_nine (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h0 : (extremePoints ℝ X).ncard = 9) (h1 : Nat.card {K : Face X // K.rank = 2} = 21)
    (h3 : Nat.card {K : Face X // K.rank = 4} = 9) :
    ∃ w ∈ extremePoints ℝ X, Nat.card {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)} = 4 ∧
      (∀ C : Face X, C.rank = 3 → w ∈ (C : Set E) → (extremePoints ℝ (C : Set E)).ncard = 3) ∧
      ∀ G : Face X, G.rank = 4 → w ∈ (G : Set E) →
        (extremePoints ℝ (G : Set E)).ncard ≤ 6 ∧
          Nat.card {K : Face (G : Set E) // K.rank = 3} = (extremePoints ℝ (G : Set E)).ncard := by
  obtain ⟨P₁, P₂, Q, -, hP₁, hP₂, hQ3, hQ4, hQ, hall⟩ := exists_two_prisms_of_nine hX h4 h0 h1 h3
  obtain ⟨w, hw, hw₁, hw₂, h7⟩ := exists_vertex_notMem_prisms hX hP₁ hP₂ hQ3 hQ4 hQ h0 h1
  have htri : ∀ C : Face X, C.rank = 3 → w ∈ (C : Set E) →
      (extremePoints ℝ (C : Set E)).ncard = 3 := fun C hC hwC ↦
    ncard_twoFace_eq_three_of_two_prisms hX h4 hP₁ hP₂ hQ3 hQ h0 h1 h3 C hC
      (fun h ↦ hw₁ (h hwC)) fun h ↦ hw₂ (h hwC)
  have hdeg := natCard_edges_mem_eq_four_or_eight hX h4 h0 h1 hw htri
  refine ⟨w, hw, by omega, htri, fun G hG hwG ↦ ?_⟩
  have hGP : ¬ CombEquiv (G : Set E) (simplexModel 2 ×ˢ simplexModel 1) := fun h ↦
    (hall G hG h).elim (fun e ↦ hw₁ (e ▸ hwG)) fun e ↦ hw₂ (e ▸ hwG)
  have hθ := natCard_twoFaces_facet_eq_of_nine hX h4 h0 h1 h3 G hG hGP
  have h7' := ncard_extremePoints_facet_le_seven_of_nine hX h4 h0 h1 h3 G hG
  refine ⟨?_, hθ⟩
  by_contra h
  have h8 := natCard_twoFaces_facet_of_seven hX h4 h0 h1 h3 G hG (by omega)
  omega

end PolytopeSet

end KalaiD5
