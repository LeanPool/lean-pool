/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.ComplementaryTetrahedra
public import LeanPool.KalaiD5.LocalGeometry.CostThreePrism
public import LeanPool.KalaiD5.LocalGeometry.SquareIncidence
public import LeanPool.KalaiD5.LocalGeometry.UnitFacetPolar

/-!
# Cost three: charge four, and the combined lemma

* `CentralAt.facetSurplus_le_three_of_charge_eq_four`: a nonpyramidal facet with eight vertices,
  charge `4` and square cost `3` of a centrally symmetric five-polytope with at most sixteen facets
  has facet surplus `e ≤ 3`.
* `CentralAt.facetSurplus_le_three_of_squareCost_eq_three`: the same for every charge `u ≥ 2`.

Charge four:
`κ = ρ = 3`, so every `2`-face is a triangle or a square and exactly one square `B` is not QQ, and
`s = g + 2`. A facet `K` has `θ(K) = f₂(K) - f₀(K) = f₀(K) - 4 - j(K)`, and a facet that is not a
square pyramid contains no QQ square, so `j(K) ≤ 1`; hence
`θ(K) ≥ 0` everywhere, and the facet `J` through `B` that is not a square pyramid has six vertices
and `θ(J) = 1`. So `5 - e - g = ∑_K θ(K) ≥ 1` and `e ≤ 4`. At `e = 4`, `g = 0` and `θ(K) = 0` for
`K ≠ J`: every other facet is a tetrahedron or a square pyramid, with `f₀(K) = 4 + j(K)`, and as
`∑_K j(K) = 2 s = 4` there are `9 - 4 = 5` tetrahedra. The two pairs of complementary tetrahedra
with no common member (`CentralAt.exists_complementary_tetrahedra`) give `T(w) = 2 + [w ∈ T₅]` for
the fifth tetrahedron `T₅`; local triangle parity at a vertex `w ∉ J` makes `T(w)` even, so
`V(T₅) ⊆ J`, and `T₅ = J` (`PolytopeSet.eq_of_extremePoints_subset`), against `f₀ = 4 ≠ 6`.
The combination: `κ = 3 + 6u - 27 + ρ` with `ρ ≥ 0` gives `u ≤ 4`, and the cases `u = 2, 3, 4`
are the three charge lemmas.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

/-- A pair `(A, A')` of complementary tetrahedra of `Y`: faces of rank `4` with four vertices
each, whose vertex sets partition `V(Y)` (the conjuncts of
`CentralAt.exists_complementary_tetrahedra` other than the neighbour). -/
private def IsComplementaryPair (Y : Set E) (A A' : Face Y) : Prop :=
  A.rank = 4 ∧ A'.rank = 4 ∧ (extremePoints ℝ (A : Set E)).ncard = 4 ∧
    (extremePoints ℝ (A' : Set E)).ncard = 4 ∧
    Disjoint (extremePoints ℝ (A : Set E)) (extremePoints ℝ (A' : Set E)) ∧
    extremePoints ℝ (A : Set E) ∪ extremePoints ℝ (A' : Set E) = extremePoints ℝ Y

/-- A vertex `z` of `Y` lies in exactly one member of a pair `(A, A')` of complementary
tetrahedra. -/
private theorem mem_or_mem_of_isComplementaryPair {Y : Set E} {A A' : Face Y}
    (h : IsComplementaryPair Y A A') {z : E} (hz : z ∈ extremePoints ℝ Y) :
    (z ∈ (A : Set E) ∧ z ∉ (A' : Set E)) ∨ (z ∈ (A' : Set E) ∧ z ∉ (A : Set E)) := by
  obtain ⟨-, -, -, -, hd, hu⟩ := h
  have hA : extremePoints ℝ (A : Set E) = (A : Set E) ∩ extremePoints ℝ Y :=
    A.isFaceOf.extremePoints_eq
  have hA' : extremePoints ℝ (A' : Set E) = (A' : Set E) ∩ extremePoints ℝ Y :=
    A'.isFaceOf.extremePoints_eq
  rw [← hu] at hz
  rcases hz with h | h
  · refine Or.inl ⟨extremePoints_subset h, fun h' ↦ Set.disjoint_left.1 hd h ?_⟩
    rw [hA']
    exact ⟨h', (hu ▸ Or.inl h : z ∈ extremePoints ℝ Y)⟩
  · refine Or.inr ⟨extremePoints_subset h, fun h' ↦ Set.disjoint_left.1 hd ?_ h⟩
    rw [hA]
    exact ⟨h', (hu ▸ Or.inr h : z ∈ extremePoints ℝ Y)⟩

/-- In a set `s` of five elements, if `x₁, x₂, x₃` are distinct and satisfy `p` and `y₁ ≠ y₂`
do not, exactly three elements of `s` satisfy `p`. -/
private theorem card_filter_eq_three {α : Type*} {s : Finset α} {p : α → Prop}
    [DecidablePred p] {x₁ x₂ x₃ y₁ y₂ : α} (hs : s.card = 5) (hx₁ : x₁ ∈ s) (hx₂ : x₂ ∈ s)
    (hx₃ : x₃ ∈ s) (hy₁ : y₁ ∈ s) (hy₂ : y₂ ∈ s) (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃)
    (h₂₃ : x₂ ≠ x₃) (hy : y₁ ≠ y₂) (px₁ : p x₁) (px₂ : p x₂) (px₃ : p x₃) (py₁ : ¬ p y₁)
    (py₂ : ¬ p y₂) : (s.filter p).card = 3 := by
  classical
  have hle : ({x₁, x₂, x₃} : Finset α) ⊆ s.filter p := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    exacts [Finset.mem_filter.2 ⟨hx₁, px₁⟩, Finset.mem_filter.2 ⟨hx₂, px₂⟩,
      Finset.mem_filter.2 ⟨hx₃, px₃⟩]
  have hge : s.filter p ⊆ (s.erase y₁).erase y₂ := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact Finset.mem_erase.2 ⟨fun h ↦ py₂ (h ▸ hx.2), Finset.mem_erase.2
      ⟨fun h ↦ py₁ (h ▸ hx.2), hx.1⟩⟩
  have h3 : ({x₁, x₂, x₃} : Finset α).card = 3 :=
    Finset.card_eq_three.2 ⟨x₁, x₂, x₃, h₁₂, h₁₃, h₂₃, rfl⟩
  have h1 := Finset.card_le_card hle
  have h2 := Finset.card_le_card hge
  rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hy.symm, hy₂⟩),
    Finset.card_erase_of_mem hy₁, hs] at h2
  omega

/-- `T(w) = 2 + [w ∈ T₅]`, at `w ∈ T₅`: in a set `s` of five elements containing two pairs
`(a₁, a₁')`, `(a₂, a₂')` with no common member and a fifth element `t`, if `p` holds at exactly one
member of each pair and at `t`, it holds at exactly three elements of `s`. -/
private theorem card_filter_eq_three_of_pairs {α : Type*} {s : Finset α}
    {p : α → Prop} [DecidablePred p] {a₁ a₁' a₂ a₂' t : α} (hs : s.card = 5) (h₁ : a₁ ∈ s)
    (h₁' : a₁' ∈ s) (h₂ : a₂ ∈ s) (h₂' : a₂' ∈ s) (ht : t ∈ s) (d₁ : a₁ ≠ a₂) (d₂ : a₁ ≠ a₂')
    (d₃ : a₁' ≠ a₂) (d₄ : a₁' ≠ a₂') (t₁ : t ≠ a₁) (t₁' : t ≠ a₁') (t₂ : t ≠ a₂) (t₂' : t ≠ a₂')
    (p₁ : (p a₁ ∧ ¬ p a₁') ∨ (p a₁' ∧ ¬ p a₁)) (p₂ : (p a₂ ∧ ¬ p a₂') ∨ (p a₂' ∧ ¬ p a₂))
    (pt : p t) : (s.filter p).card = 3 := by
  classical
  rcases p₁ with ⟨q₁, q₁'⟩ | ⟨q₁, q₁'⟩ <;> rcases p₂ with ⟨q₂, q₂'⟩ | ⟨q₂, q₂'⟩
  · exact card_filter_eq_three hs h₁ h₂ ht h₁' h₂' d₁ t₁.symm t₂.symm d₄ q₁ q₂ pt q₁' q₂'
  · exact card_filter_eq_three hs h₁ h₂' ht h₁' h₂ d₂ t₁.symm t₂'.symm d₃ q₁ q₂ pt q₁' q₂'
  · exact card_filter_eq_three hs h₁' h₂ ht h₁ h₂' d₃ t₁'.symm t₂.symm d₂ q₁ q₂ pt q₁' q₂'
  · exact card_filter_eq_three hs h₁' h₂' ht h₁ h₂ d₄ t₁'.symm t₂'.symm d₁ q₁ q₂ pt q₁' q₂'

/-- The squares of the facets of a four-polytope `Y` number `∑_K j(K) = 2 s(Y)`: every square lies
in exactly two facets (`finsum_squareCount_faces`, `Face.ncard_covers_eq_two_of_rank_add_two`). -/
private theorem finsum_squareCount_facets {Y : Set E} (hY : PolytopeSet Y)
    (h4 : finrank ℝ (vectorSpan ℝ Y) = 4) :
    ∑ᶠ K : {K : Face Y // K.rank = 4}, squareCount (K : Set E) = 2 * squareCount Y := by
  have := hY.finite_face
  have htop : (⟨Y, IsFaceOf.self hY.convex⟩ : Face Y).rank = 5 := by
    rcases Y.eq_empty_or_nonempty with rfl | hne
    · rw [vectorSpan_empty, finrank_bot] at h4
      omega
    · rw [Face.rank_eq_finrank_vectorSpan_add_one _ hne]
      exact congrArg (· + 1) h4
  have h2 : ∀ C : {C : Face Y // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4},
      Nat.card {F : Face Y // C.val ≤ F ∧ F.rank = 4} = 2 := by
    intro C
    have h2 := Face.ncard_covers_eq_two_of_rank_add_two hY C.val (by rw [C.property.1, htop])
    rw [← h2, ← Nat.card_coe_set_eq]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun F ↦ ?_)
    rw [C.property.1]
    refine ⟨fun ⟨h, hr⟩ ↦ ⟨lt_of_le_of_ne h fun e ↦ ?_, hr⟩, fun ⟨h, hr⟩ ↦ ⟨h.le, hr⟩⟩
    have := C.property.1
    rw [e] at this
    omega
  rw [hY.finsum_squareCount_faces 4, finsum_congr fun C ↦ by rw [h2 C]]
  have := Fintype.ofFinite {C : Face Y // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4}
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    squareCount]
  simp [mul_comm]

/-- **The cost three lemma, charge four**, for the facet itself: a nonpyramidal four-polytope `Y`
with
eight vertices, charge `4` and square cost `3` has `e(Y) ≤ 3`, provided that at `e(Y) = 4` it has
two pairs of complementary tetrahedra with no common member. -/
private theorem facetSurplus_le_three_of_charge_eq_four_aux {Y : Set E} (hY : PolytopeSet Y)
    (h4 : finrank ℝ (vectorSpan ℝ Y) = 4) (h8 : (extremePoints ℝ Y).ncard = 8)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid Y R a) (hu : charge Y = 4)
    (hκ : squareCost Y = 3)
    (hpairs : facetSurplus Y = 4 → ∃ A₁ A₁' A₂ A₂' : Face Y, IsComplementaryPair Y A₁ A₁' ∧
      IsComplementaryPair Y A₂ A₂' ∧ A₁ ≠ A₂ ∧ A₁ ≠ A₂' ∧ A₁' ≠ A₂ ∧ A₁' ≠ A₂') :
    facetSurplus Y ≤ 3 := by
  classical
  have := hY.finite_face
  have hv : vertexSurplus Y = 3 := by simp [vertexSurplus, h8]
  -- `ρ = κ = 3`: every `2`-face is a triangle or a square, and one square `B` is not QQ
  have hρ : squareRemainder Y = 3 := by
    have := hY.squareCost_eq_of_finrank_eq_four h4
    omega
  obtain ⟨hcap, h1⟩ := hY.squareRemainder_eq_three_iff.1 hρ
  -- `s = Δ₂ = g + 2`, and `g ≥ 0`
  have hs : squareCount Y = toricG2 Y + 2 := by
    have h1 := hY.twoFaceExcess_eq_squareCount_add_polygonExcess
    have h2 := hY.twoFaceExcess_eq_toricG2_add_of_finrank_eq_four h4
    rw [polygonExcess_eq_zero hcap] at h1
    omega
  have hg : 0 ≤ toricG2 Y := hY.toricG2_nonneg (by omega)
  obtain ⟨⟨B, hB3, hB4, hBq⟩⟩ := (Nat.card_pos_iff.1 (by omega : 0 < Nat.card
    {C : Face Y // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧ ¬ C.IsQQSquare})).1
  -- (ii) a facet `J` through `B` that is not a square pyramid
  obtain ⟨J, hJ, hBJ, hJs⟩ : ∃ J : Face Y, J.rank = 4 ∧ B ≤ J ∧
      ¬ ((extremePoints ℝ (J : Set E)).ncard = 5 ∧
        Nat.card {G : Face (J : Set E) // G.rank = 3} = 5) := by
    by_contra h
    refine hBq ⟨hB3, hB4, fun G hG hBG ↦ ?_⟩
    by_contra h'
    exact h ⟨G, hG, hBG, h'⟩
  -- the facets, with `θ(K) = f₀(K) - 4 - j(K)` and `2 f₂(K) ≥ f₀(K) + 4`
  have := Fintype.ofFinite {K : Face Y // K.rank = 4}
  have hθK := fun K : {K : Face Y // K.rank = 4} ↦
    natCard_rank_three_sub_ncard_eq_of_twoFace_le_four hY hcap K.property
  have hmom : ∀ K : {K : Face Y // K.rank = 4},
      0 ≤ 2 * ((Nat.card {G : Face (K.val : Set E) // G.rank = 3} : ℤ) - 4) -
        (((extremePoints ℝ (K.val : Set E)).ncard : ℤ) - 4) := fun K ↦
    (K.val.isFaceOf.polytopeSet hY).ridgeMoment_nonneg_of_finrank_eq_three
      (K.val.finrank_vectorSpan_of_rank_eq_add_one (k := 3) K.property)
  have h6 := fun K : {K : Face Y // K.rank = 4} ↦
    hY.ncard_extremePoints_facet_le_six h4 h8 hnp K.property
  have hj0 : ∀ K : {K : Face Y // K.rank = 4}, 0 ≤ squareCount (K.val : Set E) := fun _ ↦
    Int.natCast_nonneg _
  -- (i) `θ(K) ≥ 0` at every facet
  have hθ0 : ∀ K : {K : Face Y // K.rank = 4},
      0 ≤ (Nat.card {G : Face (K.val : Set E) // G.rank = 3} : ℤ) -
        (extremePoints ℝ (K.val : Set E)).ncard := by
    intro K
    have := hθK K
    have := hmom K
    have := h6 K
    have := hj0 K
    by_cases hK : (extremePoints ℝ (K.val : Set E)).ncard = 5 ∧
        Nat.card {G : Face (K.val : Set E) // G.rank = 3} = 5
    · obtain ⟨h5, h5'⟩ := hK
      omega
    · have := squareCount_le_one_of_natCard_not_isQQSquare_eq_one hY h1 K.property hK
      omega
  -- (ii) `f₀(J) = 6` and `θ(J) = 1`
  have hJ1 := one_le_squareCount_of_le hY hB3 hB4 hBJ
  have hJle := squareCount_le_one_of_natCard_not_isQQSquare_eq_one hY h1 hJ hJs
  have hθJ : (Nat.card {G : Face (J : Set E) // G.rank = 3} : ℤ) -
      (extremePoints ℝ (J : Set E)).ncard = 1 ∧ (extremePoints ℝ (J : Set E)).ncard = 6 := by
    have hθ := hθK ⟨J, hJ⟩
    have hm := hmom ⟨J, hJ⟩
    have h6J := h6 ⟨J, hJ⟩
    simp only at hθ hm h6J
    by_cases h5 : (extremePoints ℝ (J : Set E)).ncard = 5
    · exact absurd ⟨h5, by omega⟩ hJs
    · omega
  -- (iii) `5 - e - g = ∑_K θ(K) ≥ θ(J) = 1`
  have hsum := hY.finsum_natCard_rank_three_sub_ncard_ridges h4
  rw [finsum_eq_sum_of_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨J, hJ⟩)] at hsum
  simp only at hsum
  have hrest := Finset.sum_nonneg fun (K : {K : Face Y // K.rank = 4})
    (_ : K ∈ Finset.univ.erase ⟨J, hJ⟩) ↦ hθ0 K
  by_contra he
  have he4 : facetSurplus Y = 4 := by omega
  have hg0 : toricG2 Y = 0 := by omega
  -- at `e = 4`: `θ(K) = 0` for `K ≠ J`
  have hθ0' : ∀ K : {K : Face Y // K.rank = 4}, K ≠ ⟨J, hJ⟩ →
      (Nat.card {G : Face (K.val : Set E) // G.rank = 3} : ℤ) -
        (extremePoints ℝ (K.val : Set E)).ncard = 0 := by
    intro K hK
    have h0 : ∑ K ∈ (Finset.univ.erase ⟨J, hJ⟩ : Finset {K : Face Y // K.rank = 4}),
        ((Nat.card {G : Face (K.val : Set E) // G.rank = 3} : ℤ) -
          (extremePoints ℝ (K.val : Set E)).ncard) = 0 := by omega
    exact (Finset.sum_eq_zero_iff_of_nonneg fun K _ ↦ hθ0 K).1 h0 K
      (Finset.mem_erase.2 ⟨hK, Finset.mem_univ K⟩)
  -- (iv) every facet `K ≠ J` is a tetrahedron or a square pyramid: `f₂(K) = f₀(K) = 4 + j(K)`
  have hKJ : ∀ K : {K : Face Y // K.rank = 4}, K ≠ ⟨J, hJ⟩ →
      (Nat.card {G : Face (K.val : Set E) // G.rank = 3} : ℤ) =
        (extremePoints ℝ (K.val : Set E)).ncard ∧
      ((extremePoints ℝ (K.val : Set E)).ncard : ℤ) = 4 + squareCount (K.val : Set E) ∧
      squareCount (K.val : Set E) ≤ 1 := by
    intro K hK
    have := hθ0' K hK
    have := hθK K
    have := hj0 K
    by_cases hK : (extremePoints ℝ (K.val : Set E)).ncard = 5 ∧
        Nat.card {G : Face (K.val : Set E) // G.rank = 3} = 5
    · obtain ⟨h5, h5'⟩ := hK
      omega
    · have := squareCount_le_one_of_natCard_not_isQQSquare_eq_one hY h1 K.property hK
      omega
  -- (v) five tetrahedra: `[f₀(K) = 4] = 1 - j(K)` at every facet, and `∑_K j(K) = 2 s = 4`
  have htet : (Finset.univ.filter fun K : {K : Face Y // K.rank = 4} ↦
      (extremePoints ℝ (K.val : Set E)).ncard = 4).card = 5 := by
    have hcard : ((Finset.univ.filter fun K : {K : Face Y // K.rank = 4} ↦
        (extremePoints ℝ (K.val : Set E)).ncard = 4).card : ℤ) =
        ∑ K : {K : Face Y // K.rank = 4}, (1 - squareCount (K.val : Set E)) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      by_cases hK : K = ⟨J, hJ⟩
      · subst hK
        simp only at hJ1 hJle ⊢
        split_ifs <;> push_cast <;> omega
      · obtain ⟨-, hK4, hK1⟩ := hKJ K hK
        have := hj0 K
        split_ifs <;> push_cast <;> omega
    have hj := finsum_squareCount_facets hY h4
    rw [finsum_eq_sum_of_fintype] at hj
    rw [Finset.sum_sub_distrib, hj, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card] at hcard
    simp only [facetSurplus] at he4
    simp only [nsmul_eq_mul, mul_one] at hcard
    omega
  -- (vi) the two pairs and the fifth tetrahedron `T₅`
  obtain ⟨A₁, A₁', A₂, A₂', hp₁, hp₂, d₁, d₂, d₃, d₄⟩ := hpairs he4
  set tet := Finset.univ.filter fun K : {K : Face Y // K.rank = 4} ↦
      (extremePoints ℝ (K.val : Set E)).ncard = 4 with htet_def
  have hmem : ∀ (A : Face Y) (hA : A.rank = 4), (extremePoints ℝ (A : Set E)).ncard = 4 →
      (⟨A, hA⟩ : {K : Face Y // K.rank = 4}) ∈ tet := fun A hA h ↦
    Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
  have hsub : ({⟨A₁, hp₁.1⟩, ⟨A₁', hp₁.2.1⟩, ⟨A₂, hp₂.1⟩, ⟨A₂', hp₂.2.1⟩} :
      Finset {K : Face Y // K.rank = 4}).card < tet.card := by
    rw [htet]
    exact Finset.card_le_four.trans_lt (by norm_num)
  obtain ⟨T₅, hT₅, hT₅'⟩ := Finset.exists_mem_notMem_of_card_lt_card hsub
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hT₅'
  obtain ⟨t₁, t₁', t₂, t₂'⟩ := hT₅'
  have hT₅4 : (extremePoints ℝ (T₅.val : Set E)).ncard = 4 := (Finset.mem_filter.1 hT₅).2
  -- every vertex `z` of `T₅` lies in `J`: otherwise `T(z) = 3` is odd, against local parity
  have hT₅J : extremePoints ℝ (T₅.val : Set E) ⊆ (J : Set E) := by
    intro z hz
    by_contra hzJ
    have hzY : z ∈ extremePoints ℝ Y :=
      ((Set.ext_iff.1 T₅.val.isFaceOf.extremePoints_eq z).1 hz).2
    have hne : ∀ G : Face Y, (hG : G.rank = 4) → z ∈ (G : Set E) →
        (⟨G, hG⟩ : {K : Face Y // K.rank = 4}) ≠ ⟨J, hJ⟩ := fun G hG hzG h ↦
      hzJ (by rw [← Subtype.mk.inj h]; exact hzG)
    have hcapz : ∀ G : Face Y, G.rank = 4 → z ∈ (G : Set E) →
        (extremePoints ℝ (G : Set E)).ncard ≤ 5 := fun G hG hzG ↦ by
      have := hKJ ⟨G, hG⟩ (hne G hG hzG)
      simp only at this
      omega
    have hpar := hY.even_natCard_tetrahedra_add_apices_of_mem h4 hcapz hzY
    -- no bipyramid through `z`: a five-vertex facet `G ≠ J` has `f₂ = 5`, so `f₁ = 8`
    have hZ : Nat.card {G : Face Y // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
        Nat.card {K : Face (G : Set E) // K.rank = 2} = 9 ∧ z ∈ (G : Set E) ∧
        Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ z ∈ (K : Set E)} = 3} = 0 := by
      rw [Nat.card_eq_zero]
      refine Or.inl ⟨fun ⟨G, hG, h5, h9, hzG, _⟩ ↦ ?_⟩
      have := hKJ ⟨G, hG⟩ (hne G hG hzG)
      have hGP : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hY
      have he := hGP.euler_three (G.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hG)
      have hv1 : (Nat.card {K : Face (G : Set E) // K.rank = 1} : ℤ) =
          (extremePoints ℝ (G : Set E)).ncard := by exact_mod_cast hGP.natCard_rank_eq_one
      simp only at this
      omega
    -- `T(z) = 3`
    have hT : Nat.card {G : Face Y // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 4 ∧
        z ∈ (G : Set E)} = (tet.filter fun K ↦ z ∈ (K.val : Set E)).card := by
      rw [htet_def, Finset.filter_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr
        { toFun := fun G ↦ ⟨⟨G.val, G.property.1⟩, G.property.2⟩
          invFun := fun K ↦ ⟨K.val.val, K.val.property, K.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have h3 : (tet.filter fun K ↦ z ∈ (K.val : Set E)).card = 3 := by
      have hne' : ∀ {A A' : Face Y} {hA : A.rank = 4} {hA' : A'.rank = 4}, A ≠ A' →
          (⟨A, hA⟩ : {K : Face Y // K.rank = 4}) ≠ ⟨A', hA'⟩ := fun h h' ↦
        h (congrArg Subtype.val h')
      exact card_filter_eq_three_of_pairs htet (hmem A₁ hp₁.1 hp₁.2.2.1)
        (hmem A₁' hp₁.2.1 hp₁.2.2.2.1) (hmem A₂ hp₂.1 hp₂.2.2.1) (hmem A₂' hp₂.2.1 hp₂.2.2.2.1)
        hT₅ (hne' d₁) (hne' d₂) (hne' d₃) (hne' d₄) t₁ t₁' t₂ t₂'
        (mem_or_mem_of_isComplementaryPair hp₁ hzY) (mem_or_mem_of_isComplementaryPair hp₂ hzY)
        (extremePoints_subset hz)
    rw [hT, h3, hZ] at hpar
    exact absurd hpar (by decide)
  -- so `T₅ = J`, against `f₀(T₅) = 4 ≠ 6 = f₀(J)`
  have := hY.eq_of_extremePoints_subset T₅.property hJ hT₅J
  rw [this] at hT₅4
  omega

end PolytopeSet

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- **The cost three lemma, charge four**: let `X` be a centrally symmetric five-polytope with
centre
`0` and at most sixteen facets. A facet `F` of `X` with eight vertices that is not a pyramid, with
charge `u(F) = 4` and square cost `κ(F) = 3`, has facet surplus `e(F) ≤ 3`. -/
theorem CentralAt.facetSurplus_le_three_of_charge_eq_four {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (hm : fv X 5 ≤ 16)
    {F : Face X} (hF : F.rank = 5) (h8 : (extremePoints ℝ (F : Set E)).ncard = 8)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    (hu : charge (F : Set E) = 4) (hκ : squareCost (F : Set E) = 3) :
    facetSurplus (F : Set E) ≤ 3 := by
  have hY : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF
  refine PolytopeSet.facetSurplus_le_three_of_charge_eq_four_aux hY h4 h8 hnp hu hκ fun he ↦ ?_
  -- `r = 9` facets, so `2 (9 - |M|) + 2 ≤ 16` gives two pairs with no common member
  obtain ⟨M, hMc, hMp, hMd⟩ := CentralAt.exists_complementary_tetrahedra hX hfull hc h5 hF h8
  have hr : Nat.card {K : Face (F : Set E) // K.rank = 4} = 9 := by
    simp only [facetSurplus] at he
    omega
  rw [hr] at hMc
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (show 1 < M.card by omega)
  obtain ⟨a₁, a₂, -, a₃, a₄, a₅, a₆⟩ := hMp p hp
  obtain ⟨b₁, b₂, -, b₃, b₄, b₅, b₆⟩ := hMp q hq
  obtain ⟨d₁, d₂, d₃, d₄⟩ := hMd p hp q hq hpq
  exact ⟨p.1, p.2, q.1, q.2, ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩, ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩, d₁, d₂, d₃, d₄⟩

omit [FiniteDimensional ℝ E] in
/-- **The cost three lemma**: let `X` be a centrally symmetric five-polytope with centre `0` and at
most sixteen facets. A facet `F` of `X` with eight vertices that is not a pyramid, with charge
`u(F) ≥ 2` and square cost `κ(F) = 3`, has facet surplus `e(F) ≤ 3`. -/
theorem CentralAt.facetSurplus_le_three_of_squareCost_eq_three {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (hm : fv X 5 ≤ 16)
    {F : Face X} (hF : F.rank = 5) (h8 : (extremePoints ℝ (F : Set E)).ncard = 8)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    (hu : 2 ≤ charge (F : Set E)) (hκ : squareCost (F : Set E) = 3) :
    facetSurplus (F : Set E) ≤ 3 := by
  have hY : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF
  -- `κ = 3 + 6u - 9v + ρ` with `v = 3` and `ρ ≥ 0`, so `u ≤ 4`
  have hv : vertexSurplus (F : Set E) = 3 := by simp [vertexSurplus, h8]
  have h1 := hY.squareCost_eq_of_finrank_eq_four h4
  have h2 := hY.squareRemainder_nonneg
  obtain h | h | h : charge (F : Set E) = 2 ∨ charge (F : Set E) = 3 ∨
      charge (F : Set E) = 4 := by omega
  · exact hY.facetSurplus_le_three_of_charge_eq_two h4 h8 hnp h hκ
  · exact CentralAt.facetSurplus_le_three_of_charge_eq_three hX hfull hc h5 hm hF h8 hnp h hκ
  · exact CentralAt.facetSurplus_le_three_of_charge_eq_four hX hfull hc h5 hm hF h8 hnp h hκ

end KalaiD5
