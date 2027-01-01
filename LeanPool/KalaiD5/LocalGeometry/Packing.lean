/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.PairCountPolar
public import LeanPool.KalaiD5.LocalGeometry.IncidenceLabels

/-!
# The exact disjoint-pair formula and the packing remainders

For a four-polytope `X` write `α_w`, `β_w` (`degreeExcess`, `facetExcess`) at a vertex `w`, `δ_K`
(`edgeDefect`) on an edge `K`, and `e, v, u, z, g` for `facetSurplus`, `vertexSurplus`, `charge`,
`flagDefect`, `toricG2`. Pairs of facets are counted ordered, by `disjointFacetPairs X = 2 d(X)`
(`disjointFacetPairs_eq_two_mul`), so every identity is the usual one multiplied by `2` and has no
division. All arithmetic is in `ℤ`.

* `disjointFacetPairs_eq`:
  `D = e (e + 7) - 2 v - 4 u - 2 z + ∑_K δ_K (δ_K - 1) - ∑_w β_w (β_w - 1)`, from the dual
  alternating formula `natCard_disjoint_facets_eq_of_finrank_eq_four`: the vertex `w` contributes
  `(β_w + 4)(β_w + 3) - 2 (α_w + β_w + 6)` (`natCard_twoFaces_mem_eq`), the edge `K` contributes
  `(δ_K + 3)(δ_K + 2) - 2 (δ_K + 3)` (`natCard_facets_supset_edge_eq`), and `f₂ = u + v + e + 10`
  by Euler's relation.
* (a) `packing_exact`: `e (e + 1) - 2 g - 2 u - D = ∑_w β_w (β_w - 1) - ∑_K δ_K (δ_K - 1)`, by
  `g = v - 3 e + z + u`.
* (b), (c) `packing_remainder_charge`, `packing_remainder_defect`: the remainders as vertex terms
  `c(α, β) = (α - β)(α - β - 1) + β (β - 1)`, resp. `(α - β)² + β² + 3 α - 4 β`, plus the edge terms
  `T_K = δ_K (∑_{x ∈ K} α_x - 2 δ_K)`, by the incidence identities lemma (d), (e).
* (d) `chargeTerm_nonneg`, `chargeTerm_eq_zero_iff`, `defectTerm_nonneg`, `defectTerm_eq_zero_iff`
  (pure integer lemmas) and `edgeTerm_nonneg` (`0 ≤ δ_K ≤ α_w` at both ends `w` of `K`).
* (e) `disjointFacetPairs_add_le_charge`, `disjointFacetPairs_add_le_flagDefect`,
  `disjointFacetPairs_add_le_max`: `D + 2 g + 2 max(u, z) ≤ e (e + 1)`, using the corner identity
  (`α_w ≤ 2 β_w`, and `α_w = 0 → β_w = 0`) for the defect form.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- **The ordered pairs of disjoint facets** `(K, K')` of `X`: pairs of faces of rank `4` with
`K ∩ K' = ∅`. For a four-polytope these are the ordered pairs of disjoint facets, so this is
`2 d(X)`, twice the number `d(X)` of unordered pairs of disjoint facets
(`PolytopeSet.disjointFacetPairs_eq_two_mul`). -/
noncomputable def disjointFacetPairs (X : Set E) : ℕ :=
  Nat.card {p : Face X × Face X //
    p.1.rank = 4 ∧ p.2.rank = 4 ∧ Disjoint (p.1 : Set E) (p.2 : Set E)}

/-! ### (d) The integer lemmas -/

/-- `n (n - 1) ≥ 0` for every integer `n`. -/
private theorem mul_sub_one_nonneg (n : ℤ) : 0 ≤ n * (n - 1) := by
  rcases le_or_gt n 0 with h | h <;> nlinarith

private theorem mul_sub_one_eq_zero_iff {n : ℤ} : n * (n - 1) = 0 ↔ n = 0 ∨ n = 1 := by
  rw [mul_eq_zero, sub_eq_zero]

/-- **Part (d)**: the vertex term `c(α, β) = (α - β)(α - β - 1) + β (β - 1)` of the
charge remainder is nonnegative for all integers. -/
theorem chargeTerm_nonneg (a b : ℤ) : 0 ≤ (a - b) * (a - b - 1) + b * (b - 1) :=
  add_nonneg (mul_sub_one_nonneg _) (mul_sub_one_nonneg _)

/-- **Part (d)**: under `α ≤ 2 β`, the vertex term of the charge remainder vanishes iff
`(α, β)` is `(0, 0)`, `(1, 1)` or `(2, 1)`. -/
theorem chargeTerm_eq_zero_iff {a b : ℤ} (h : a ≤ 2 * b) :
    (a - b) * (a - b - 1) + b * (b - 1) = 0 ↔
      (a, b) = (0, 0) ∨ (a, b) = (1, 1) ∨ (a, b) = (2, 1) := by
  simp only [Prod.mk.injEq]
  constructor
  · intro h0
    have h1 := mul_sub_one_nonneg (a - b)
    have h2 := mul_sub_one_nonneg b
    have e1 : (a - b) * (a - b - 1) = 0 := by linarith
    have e2 : b * (b - 1) = 0 := by linarith
    rw [mul_sub_one_eq_zero_iff] at e1 e2
    omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- **Part (d)**: the vertex term `(α - β)² + β² + 3 α - 4 β` of the defect remainder is
nonnegative when `α ≥ 0` and `α = 0 → β = 0`. -/
theorem defectTerm_nonneg {a b : ℤ} (ha : 0 ≤ a) (h0 : a = 0 → b = 0) :
    0 ≤ (a - b) ^ 2 + b ^ 2 + 3 * a - 4 * b := by
  rcases (show a = 0 ∨ a = 1 ∨ 2 ≤ a by omega) with rfl | rfl | h2
  · rw [h0 rfl]
    norm_num
  · nlinarith [mul_sub_one_nonneg (b - 1)]
  · nlinarith [sq_nonneg (2 * b - a - 2)]

/-- **Part (d)**: when `α ≥ 0` and `α = 0 → β = 0`, the vertex term of the defect
remainder vanishes iff `(α, β)` is `(0, 0)`, `(1, 1)` or `(1, 2)`. -/
theorem defectTerm_eq_zero_iff {a b : ℤ} (ha : 0 ≤ a) (h0 : a = 0 → b = 0) :
    (a - b) ^ 2 + b ^ 2 + 3 * a - 4 * b = 0 ↔
      (a, b) = (0, 0) ∨ (a, b) = (1, 1) ∨ (a, b) = (1, 2) := by
  simp only [Prod.mk.injEq]
  constructor
  · intro ht
    rcases (show a = 0 ∨ a = 1 ∨ 2 ≤ a by omega) with rfl | rfl | h2
    · exact Or.inl ⟨rfl, h0 rfl⟩
    · have e : (b - 1) * (b - 1 - 1) = 0 := by nlinarith
      rw [mul_sub_one_eq_zero_iff] at e
      omega
    · nlinarith [sq_nonneg (2 * b - a - 2)]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-! ### Ordered and unordered pairs -/

open Classical in
/-- For a symmetric irreflexive relation on a finite type, the ordered related pairs number twice
the two-element sets whose elements are related. -/
private theorem natCard_rel_eq_two_mul {α : Type*} [Finite α] {r : α → α → Prop}
    (hr : ∀ a b, r a b → r b a) (hirr : ∀ a, ¬ r a a) :
    Nat.card {p : α × α // r p.1 p.2} =
      2 * Nat.card {s : Finset α // s.card = 2 ∧ (s : Set α).Pairwise r} := by
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  set A := (Finset.univ : Finset (α × α)).filter fun p ↦ r p.1 p.2
  set T := (Finset.univ : Finset (Finset α)).filter
    fun s : Finset α ↦ s.card = 2 ∧ (s : Set α).Pairwise r
  have hmaps : ∀ p ∈ A, ({p.1, p.2} : Finset α) ∈ T := by
    intro p hp
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hne : p.1 ≠ p.2 := fun h ↦ hirr p.1 (by rw [h] at hp ⊢; exact hp)
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_pair]
    exact ⟨Finset.card_pair hne, Set.pairwise_pair.2 fun _ ↦ ⟨hp, hr _ _ hp⟩⟩
  have hfib : ∀ s ∈ T, (A.filter fun p ↦ ({p.1, p.2} : Finset α) = s).card = 2 := by
    intro s hs
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hs.1
    have hrxy : r x y := hs.2 (by simp) (by simp) hxy
    have hA : (A.filter fun p ↦ ({p.1, p.2} : Finset α) = {x, y}) = {(x, y), (y, x)} := by
      ext ⟨a, b⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      rw [← Finset.coe_inj, Finset.coe_pair, Finset.coe_pair, Set.pair_eq_pair_iff]
      constructor
      · exact fun h ↦ h.2
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hrxy, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hr _ _ hrxy, Or.inr ⟨rfl, rfl⟩⟩
    rw [hA, Finset.card_pair]
    simp [hxy]
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib, Finset.sum_const,
    smul_eq_mul, mul_comm]

namespace PolytopeSet

/-- **`disjointFacetPairs` counts ordered pairs**: it is twice the number of two-element sets of
pairwise disjoint faces of rank `4`. Two disjoint faces of rank `4` are distinct, being nonempty. -/
theorem disjointFacetPairs_eq_two_mul (hX : PolytopeSet X) :
    disjointFacetPairs X = 2 * Nat.card {s : Finset (Face X) // s.card = 2 ∧
      (∀ K ∈ s, K.rank = 4) ∧
        (s : Set (Face X)).Pairwise fun K K' => Disjoint (K : Set E) (K' : Set E)} := by
  have := hX.finite_face
  have hne : ∀ K : Face X, K.rank = 4 → (K : Set E).Nonempty := fun K hK ↦
    ne_empty_iff_nonempty.1 fun h ↦ by simp [(Face.rank_eq_zero_iff K).2 h] at hK
  rw [disjointFacetPairs, natCard_rel_eq_two_mul
    (r := fun K K' : Face X ↦ K.rank = 4 ∧ K'.rank = 4 ∧ Disjoint (K : Set E) (K' : Set E))
    (fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩)
    (fun K h ↦ (hne K h.1).ne_empty (disjoint_self.1 h.2.2))]
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight fun s ↦ ?_)
  constructor
  · rintro ⟨h2, hp⟩
    refine ⟨h2, fun K hK ↦ ?_, hp.mono' fun K K' h ↦ h.2.2⟩
    obtain ⟨K', hK', hKK'⟩ := Finset.exists_mem_ne (s := s) (by omega) K
    exact (hp hK hK' hKK'.symm).1
  · rintro ⟨h2, h4, hp⟩
    exact ⟨h2, fun K hK K' hK' hKK' ↦ ⟨h4 K hK, h4 K' hK', hp hK hK' hKK'⟩⟩

/-! ### The exact disjoint-pair formula -/

/-- The vertex terms of the dual alternating formula, as a sum over the vertices. -/
private theorem finsum_vertex_terms (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    ∑ᶠ Y : {Y : Face X // Y.rank = 1},
        ((Nat.card {K : Face X // K.rank = 4 ∧ Y.val ≤ K} : ℤ) *
            ((Nat.card {K : Face X // K.rank = 4 ∧ Y.val ≤ K} : ℤ) - 1) -
          2 * (Nat.card {K : Face X // K.rank = 3 ∧ Y.val ≤ K} : ℤ)) =
      ∑ w ∈ hX.extremePoints_finite.toFinset, facetExcess X w * (facetExcess X w - 1) +
        2 * charge X + 6 * flagDefect X := by
  rw [← finsum_comp_equiv hX.extremePointsEquivRankOne]
  simp only [PolytopeSet.extremePointsEquivRankOne_apply_coe, Face.ofExtremePoint_le_iff]
  rw [finsum_set_coe_eq_finsum_mem (f := fun w ↦
      (Nat.card {K : Face X // K.rank = 4 ∧ w ∈ (K : Set E)} : ℤ) *
          ((Nat.card {K : Face X // K.rank = 4 ∧ w ∈ (K : Set E)} : ℤ) - 1) -
        2 * (Nat.card {K : Face X // K.rank = 3 ∧ w ∈ (K : Set E)} : ℤ)),
    finsum_mem_eq_finite_toFinset_sum _ hX.extremePoints_finite]
  have hterm : ∀ w ∈ hX.extremePoints_finite.toFinset,
      (Nat.card {K : Face X // K.rank = 4 ∧ w ∈ (K : Set E)} : ℤ) *
          ((Nat.card {K : Face X // K.rank = 4 ∧ w ∈ (K : Set E)} : ℤ) - 1) -
        2 * (Nat.card {K : Face X // K.rank = 3 ∧ w ∈ (K : Set E)} : ℤ) =
      facetExcess X w * (facetExcess X w - 1) + 6 * facetExcess X w - 2 * degreeExcess X w := by
    intro w hw
    rw [hX.natCard_twoFaces_mem_eq h4 (hX.extremePoints_finite.mem_toFinset.1 hw), facetExcess]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hX.sum_facetExcess h4, hX.sum_degreeExcess h4]
  ring

/-- The edge terms of the dual alternating formula: the edge `K` contributes
`δ_K (δ_K - 1) + 4 δ_K`. -/
private theorem finsum_edge_terms (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    ∑ᶠ Y : {Y : Face X // Y.rank = 2},
        ((Nat.card {K : Face X // K.rank = 4 ∧ Y.val ≤ K} : ℤ) *
            ((Nat.card {K : Face X // K.rank = 4 ∧ Y.val ≤ K} : ℤ) - 1) -
          2 * (Nat.card {K : Face X // K.rank = 3 ∧ Y.val ≤ K} : ℤ)) =
      ∑ᶠ K : {K : Face X // K.rank = 2},
          edgeDefect X (K.val : Set E) * (edgeDefect X (K.val : Set E) - 1) +
        4 * flagDefect X := by
  have := hX.finite_face
  have := Fintype.ofFinite {K : Face X // K.rank = 2}
  have hterm : ∀ Y : {Y : Face X // Y.rank = 2},
      (Nat.card {K : Face X // K.rank = 4 ∧ Y.val ≤ K} : ℤ) *
          ((Nat.card {K : Face X // K.rank = 4 ∧ Y.val ≤ K} : ℤ) - 1) -
        2 * (Nat.card {K : Face X // K.rank = 3 ∧ Y.val ≤ K} : ℤ) =
      edgeDefect X (Y.val : Set E) * (edgeDefect X (Y.val : Set E) - 1) +
        4 * edgeDefect X (Y.val : Set E) := by
    intro Y
    obtain ⟨a, -, b, -, -, hG⟩ := (Face.rank_eq_two_iff hX Y.val).1 Y.property
    have hc : ∀ j, Nat.card {K : Face X // K.rank = j ∧ Y.val ≤ K} =
        Nat.card {K : Face X // K.rank = j ∧ segment ℝ a b ⊆ (K : Set E)} := fun j ↦
      Nat.card_congr (Equiv.subtypeEquivRight fun K ↦ and_congr_right fun _ ↦ by
        rw [← hG]
        exact Iff.rfl)
    rw [hc 4, hc 3, ← hX.natCard_facets_supset_edge_eq h4 ⟨Y.val, Y.property, hG⟩, edgeDefect, hG]
    ring
  rw [finsum_congr hterm, ← hX.finsum_edgeDefect h4]
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.sum_add_distrib, Finset.mul_sum]

/-- **The disjoint pair formula lemma**, with ordered pairs: for a four-polytope,
`D = e (e + 7) - 2 v - 4 u - 2 z + ∑_K δ_K (δ_K - 1) - ∑_w β_w (β_w - 1)`, where `D` counts the
ordered pairs of disjoint facets, `K` runs over the edges and `w` over the vertices. -/
theorem disjointFacetPairs_eq (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    (disjointFacetPairs X : ℤ) = facetSurplus X * (facetSurplus X + 7) - 2 * vertexSurplus X -
      4 * charge X - 2 * flagDefect X +
      ∑ᶠ K : {K : Face X // K.rank = 2},
        edgeDefect X (K.val : Set E) * (edgeDefect X (K.val : Set E) - 1) -
      ∑ w ∈ hX.extremePoints_finite.toFinset, facetExcess X w * (facetExcess X w - 1) := by
  have heul := hX.euler_four h4
  rw [hX.natCard_rank_eq_one] at heul
  rw [disjointFacetPairs, hX.natCard_disjoint_facets_eq_of_finrank_eq_four h4,
    hX.finsum_vertex_terms h4, hX.finsum_edge_terms h4, facetSurplus, vertexSurplus]
  rw [charge]
  linear_combination (-2) * heul

/-- **Part (a)**, the exact pair identity, doubled:
`e (e + 1) - 2 g - 2 u - D = ∑_w β_w (β_w - 1) - ∑_K δ_K (δ_K - 1)`. -/
theorem packing_exact (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    facetSurplus X * (facetSurplus X + 1) - 2 * toricG2 X - 2 * charge X -
        (disjointFacetPairs X : ℤ) =
      ∑ w ∈ hX.extremePoints_finite.toFinset, facetExcess X w * (facetExcess X w - 1) -
        ∑ᶠ K : {K : Face X // K.rank = 2},
          edgeDefect X (K.val : Set E) * (edgeDefect X (K.val : Set E) - 1) := by
  rw [hX.toricG2_eq_of_finrank_eq_four h4, hX.disjointFacetPairs_eq h4]
  ring

/-! ### The remainders -/

/-- The sum of the edge terms `T_K = δ_K (∑_{x ∈ K} α_x - 2 δ_K)`:
`∑_K T_K = ∑_w α_w (2 β_w - α_w) - 2 ∑_K δ_K (δ_K - 1) - 2 z`. -/
private theorem finsum_edgeTerm (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    ∑ᶠ K : {K : Face X // K.rank = 2}, edgeDefect X (K.val : Set E) *
        ((∑ᶠ x ∈ extremePoints ℝ (K.val : Set E), degreeExcess X x) -
          2 * edgeDefect X (K.val : Set E)) =
      ∑ w ∈ hX.extremePoints_finite.toFinset,
          degreeExcess X w * (2 * facetExcess X w - degreeExcess X w) -
        2 * ∑ᶠ K : {K : Face X // K.rank = 2},
          edgeDefect X (K.val : Set E) * (edgeDefect X (K.val : Set E) - 1) -
        2 * flagDefect X := by
  have := hX.finite_face
  have := Fintype.ofFinite {K : Face X // K.rank = 2}
  rw [← hX.finsum_edgeDefect_mul_sum_degreeExcess h4, ← hX.finsum_edgeDefect h4]
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  ring

/-- **Part (b)**, the charge remainder, doubled: `2 (e (e + 1) - 2 g - 2 u - D)` is the sum
of the vertex terms `c(α_w, β_w) = (α_w - β_w)(α_w - β_w - 1) + β_w (β_w - 1)` and the edge terms
`T_K = δ_K (∑_{x ∈ K} α_x - 2 δ_K)`. -/
theorem packing_remainder_charge (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    2 * (facetSurplus X * (facetSurplus X + 1) - 2 * toricG2 X - 2 * charge X -
        (disjointFacetPairs X : ℤ)) =
      ∑ w ∈ hX.extremePoints_finite.toFinset,
          ((degreeExcess X w - facetExcess X w) * (degreeExcess X w - facetExcess X w - 1) +
            facetExcess X w * (facetExcess X w - 1)) +
        ∑ᶠ K : {K : Face X // K.rank = 2}, edgeDefect X (K.val : Set E) *
          ((∑ᶠ x ∈ extremePoints ℝ (K.val : Set E), degreeExcess X x) -
            2 * edgeDefect X (K.val : Set E)) := by
  have hv : ∑ w ∈ hX.extremePoints_finite.toFinset,
        ((degreeExcess X w - facetExcess X w) * (degreeExcess X w - facetExcess X w - 1) +
          facetExcess X w * (facetExcess X w - 1)) +
      ∑ w ∈ hX.extremePoints_finite.toFinset,
        degreeExcess X w * (2 * facetExcess X w - degreeExcess X w) =
      2 * ∑ w ∈ hX.extremePoints_finite.toFinset, facetExcess X w * (facetExcess X w - 1) +
        2 * ∑ w ∈ hX.extremePoints_finite.toFinset, facetExcess X w -
        ∑ w ∈ hX.extremePoints_finite.toFinset, degreeExcess X w := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    ring
  rw [hX.sum_facetExcess h4, hX.sum_degreeExcess h4] at hv
  rw [hX.packing_exact h4, hX.finsum_edgeTerm h4]
  linarith

/-- **Part (c)**, the defect remainder, doubled: `2 (e (e + 1) - 2 g - 2 z - D)` is the sum
of the vertex terms `(α_w - β_w)² + β_w² + 3 α_w - 4 β_w` and the edge terms
`T_K = δ_K (∑_{x ∈ K} α_x - 2 δ_K)`. -/
theorem packing_remainder_defect (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    2 * (facetSurplus X * (facetSurplus X + 1) - 2 * toricG2 X - 2 * flagDefect X -
        (disjointFacetPairs X : ℤ)) =
      ∑ w ∈ hX.extremePoints_finite.toFinset,
          ((degreeExcess X w - facetExcess X w) ^ 2 + facetExcess X w ^ 2 +
            3 * degreeExcess X w - 4 * facetExcess X w) +
        ∑ᶠ K : {K : Face X // K.rank = 2}, edgeDefect X (K.val : Set E) *
          ((∑ᶠ x ∈ extremePoints ℝ (K.val : Set E), degreeExcess X x) -
            2 * edgeDefect X (K.val : Set E)) := by
  have hv : ∑ w ∈ hX.extremePoints_finite.toFinset,
        ((degreeExcess X w - facetExcess X w) ^ 2 + facetExcess X w ^ 2 +
          3 * degreeExcess X w - 4 * facetExcess X w) =
      ∑ w ∈ hX.extremePoints_finite.toFinset,
          ((degreeExcess X w - facetExcess X w) * (degreeExcess X w - facetExcess X w - 1) +
            facetExcess X w * (facetExcess X w - 1)) +
        4 * ∑ w ∈ hX.extremePoints_finite.toFinset, degreeExcess X w -
        4 * ∑ w ∈ hX.extremePoints_finite.toFinset, facetExcess X w := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    ring
  rw [hX.sum_facetExcess h4, hX.sum_degreeExcess h4] at hv
  rw [hv]
  linarith [hX.packing_remainder_charge h4]

/-! ### (d) The edge terms -/

/-- **Part (d)**, edge terms: `T_K = δ_K (∑_{x ∈ K} α_x - 2 δ_K) ≥ 0` on every edge `K`
of a four-polytope, since `0 ≤ δ_K ≤ α_w` at both ends `w` of `K`. -/
theorem edgeTerm_nonneg (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (K : {K : Face X // K.rank = 2}) :
    0 ≤ edgeDefect X (K.val : Set E) *
      ((∑ᶠ x ∈ extremePoints ℝ (K.val : Set E), degreeExcess X x) -
        2 * edgeDefect X (K.val : Set E)) := by
  obtain ⟨a, ha, b, hb, hab, hG⟩ := (Face.rank_eq_two_iff hX K.val).1 K.property
  have hE : IsEdge X a b := ⟨K.val, K.property, hG⟩
  have h0 := hX.edgeDefect_nonneg h4 ha hE
  have hla := hX.edgeDefect_le_degreeExcess h4 ha hE
  have hlb := hX.edgeDefect_le_degreeExcess h4 hb hE.symm
  rw [segment_symm] at hlb
  rw [hG, extremePoints_segment, finsum_mem_pair hab]
  exact mul_nonneg h0 (by linarith)

/-- The sum of the edge terms is nonnegative. -/
private theorem finsum_edgeTerm_nonneg (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    0 ≤ ∑ᶠ K : {K : Face X // K.rank = 2}, edgeDefect X (K.val : Set E) *
      ((∑ᶠ x ∈ extremePoints ℝ (K.val : Set E), degreeExcess X x) -
        2 * edgeDefect X (K.val : Set E)) :=
  finsum_nonneg (hX.edgeTerm_nonneg h4)

/-! ### (e) Packing -/

/-- **Part (e)**, charge form, doubled: `D + 2 g + 2 u ≤ e (e + 1)`, by (b) and (d). -/
theorem disjointFacetPairs_add_le_charge (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    (disjointFacetPairs X : ℤ) + 2 * toricG2 X + 2 * charge X ≤
      facetSurplus X * (facetSurplus X + 1) := by
  have hv : 0 ≤ ∑ w ∈ hX.extremePoints_finite.toFinset,
      ((degreeExcess X w - facetExcess X w) * (degreeExcess X w - facetExcess X w - 1) +
        facetExcess X w * (facetExcess X w - 1)) :=
    Finset.sum_nonneg fun w _ ↦ chargeTerm_nonneg _ _
  linarith [hX.packing_remainder_charge h4, hX.finsum_edgeTerm_nonneg h4]

/-- **Part (e)**, defect form, doubled: `D + 2 g + 2 z ≤ e (e + 1)`, by (c) and (d), with
the corner identity (`α_w = 0 → β_w = 0`) at every vertex. -/
theorem disjointFacetPairs_add_le_flagDefect (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    (disjointFacetPairs X : ℤ) + 2 * toricG2 X + 2 * flagDefect X ≤
      facetSurplus X * (facetSurplus X + 1) := by
  have hv : 0 ≤ ∑ w ∈ hX.extremePoints_finite.toFinset,
      ((degreeExcess X w - facetExcess X w) ^ 2 + facetExcess X w ^ 2 +
        3 * degreeExcess X w - 4 * facetExcess X w) :=
    Finset.sum_nonneg fun w hw ↦ by
      have hw' := hX.extremePoints_finite.mem_toFinset.1 hw
      exact defectTerm_nonneg (hX.degreeExcess_nonneg h4 hw')
        (hX.facetExcess_eq_zero_of_degreeExcess_eq_zero h4 hw')
  linarith [hX.packing_remainder_defect h4, hX.finsum_edgeTerm_nonneg h4]

/-- **Part (e)**, doubled: `D + 2 g + 2 max(u, z) ≤ e (e + 1)`, i.e.
`d(X) + g + max(u, z) ≤ C(e + 1, 2)`. -/
theorem disjointFacetPairs_add_le_max (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    (disjointFacetPairs X : ℤ) + 2 * toricG2 X + 2 * max (charge X) (flagDefect X) ≤
      facetSurplus X * (facetSurplus X + 1) := by
  rcases le_total (charge X) (flagDefect X) with h | h
  · rw [max_eq_right h]
    exact hX.disjointFacetPairs_add_le_flagDefect h4
  · rw [max_eq_left h]
    exact hX.disjointFacetPairs_add_le_charge h4

end PolytopeSet

end KalaiD5
