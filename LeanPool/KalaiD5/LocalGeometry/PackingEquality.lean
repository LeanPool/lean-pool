/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.FiveVertex
public import LeanPool.KalaiD5.LocalGeometry.Packing

/-!
# Equality in the packing bound, and support-sensitive packing

Write `α_w`, `β_w` for `degreeExcess`, `facetExcess` and `D = disjointFacetPairs X = 2 d(X)`.
* Tier 1, on labels. `packing_charge_eq_iff` and `packing_defect_eq_iff`: equality in the charge,
  resp. defect, form of the packing bound holds iff every vertex label `(α_w, β_w)` lies in
  `{(0,0), (1,1), (2,1)}`, resp. `{(0,0), (1,1), (1,2)}`. Equality forces every term of the
  remainder identities (b), (c) to vanish (`chargeTerm_eq_zero_iff`, `defectTerm_eq_zero_iff`,
  `edgeTerm_nonneg`); conversely, the exact pair identity `packing_exact` (charge) and the
  remainder `packing_remainder_defect` (defect) give equality. The counts
  `ncard_label_of_packing_charge_eq` and `ncard_label_of_packing_defect_eq` come from
  `∑ α = 2 u` and `∑ β = u + z` (`sum_degreeExcess`, `sum_facetExcess`).
* Tier 2, on types. `label_mem_iff_combEquiv_charge` and `label_mem_iff_combEquiv_defect`: for a
  vertex figure `Y` of `w`, given as a polytope with a rank-lowering order isomorphism
  `Set.Icc {w} X ≃o Face Y`, the label lies in the palette iff `Y` has the type of a tetrahedron,
  a square pyramid and a prism (resp. a triangular bipyramid). The types come only through the
  recognition theorems `combEquiv_simplexModel_of_natCard_facets`, `five_vertex_types` and
  `exists_combEquiv_pyrModel_of_natCard_facets`, and the converse through the face numbers of the
  models.
* `disjointFacetPairs_add_le_of_nonsimple`: `D + 2 g + 2 z + 2 u ≤
  e (e + 1) + h`, with `h` the number of nonsimple vertices, from the pointwise bound
  `c(α, β) ≥ 4 β - 2 α - 2 · 1_{α ≠ 0}`, which needs `α = 0 → β = 0` (corner identity).
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-! ### Edge defects at a vertex -/

/-- The defect of an edge `[a, b]` is at most `2 β_a - α_a` (the corner identity, all the other
edge defects at `a` being nonnegative). -/
private theorem edgeDefect_le_two_mul_facetExcess_sub (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {a b : E} (ha : a ∈ extremePoints ℝ X)
    (hab : IsEdge X a b) :
    edgeDefect X (segment ℝ a b) ≤ 2 * facetExcess X a - degreeExcess X a := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {K : Face X // K.rank = 2 ∧ a ∈ (K : Set E)}
  obtain ⟨K, hK, hG⟩ := hab
  rw [hX.two_mul_facetExcess_sub_degreeExcess h4 ha, finsum_eq_sum_of_fintype]
  have hKa : a ∈ (K : Set E) := by
    rw [hG]
    exact left_mem_segment ℝ a b
  have hnn : ∀ K' : {K : Face X // K.rank = 2 ∧ a ∈ (K : Set E)},
      0 ≤ edgeDefect X (K'.val : Set E) := fun K' ↦ by
    obtain ⟨c, hc, d, -, -, hG'⟩ := (Face.rank_eq_two_iff hX K'.val).1 K'.property.1
    rw [hG']
    exact hX.edgeDefect_nonneg h4 hc ⟨K'.val, K'.property.1, hG'⟩
  have := Finset.single_le_sum (fun K' _ ↦ hnn K') (Finset.mem_univ (⟨K, hK, hKa⟩ :
    {K : Face X // K.rank = 2 ∧ a ∈ (K : Set E)}))
  rwa [hG] at this

/-- The edge defect `δ_K` of a face `K` of rank `2` is nonnegative. -/
private theorem edgeDefect_face_nonneg (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (K : {K : Face X // K.rank = 2}) : 0 ≤ edgeDefect X (K.val : Set E) := by
  obtain ⟨c, hc, d, -, -, hG⟩ := (Face.rank_eq_two_iff hX K.val).1 K.property
  rw [hG]
  exact hX.edgeDefect_nonneg h4 hc ⟨K.val, K.property, hG⟩

/-- The sum of the edge terms of the remainder identities is nonnegative. -/
private theorem finsum_edgeTerm_nonneg' (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    0 ≤ ∑ᶠ K : {K : Face X // K.rank = 2}, edgeDefect X (K.val : Set E) *
      ((∑ᶠ x ∈ extremePoints ℝ (K.val : Set E), degreeExcess X x) -
        2 * edgeDefect X (K.val : Set E)) :=
  finsum_nonneg (hX.edgeTerm_nonneg h4)

/-! ### Tier 1: equality, on labels -/

/-- **Part (f), (i) ⇔ (ii)**: equality in the charge form of the packing bound holds iff
every vertex has label `(α_w, β_w)` equal to `(0,0)`, `(1,1)` or `(2,1)`. Proved from the charge
remainder identity (forward) and the exact pair identity (converse). -/
theorem packing_charge_eq_iff (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    (disjointFacetPairs X : ℤ) + 2 * toricG2 X + 2 * charge X =
        facetSurplus X * (facetSurplus X + 1) ↔
      ∀ w ∈ extremePoints ℝ X,
        (degreeExcess X w, facetExcess X w) ∈ ({(0, 0), (1, 1), (2, 1)} : Set (ℤ × ℤ)) := by
  constructor
  · intro heq w hw
    have hR := hX.packing_remainder_charge h4
    have hT := hX.finsum_edgeTerm_nonneg' h4
    have hV : 0 ≤ ∑ w ∈ hX.extremePoints_finite.toFinset,
        ((degreeExcess X w - facetExcess X w) * (degreeExcess X w - facetExcess X w - 1) +
          facetExcess X w * (facetExcess X w - 1)) :=
      Finset.sum_nonneg fun w _ ↦ chargeTerm_nonneg _ _
    have h0 : ∑ w ∈ hX.extremePoints_finite.toFinset,
        ((degreeExcess X w - facetExcess X w) * (degreeExcess X w - facetExcess X w - 1) +
          facetExcess X w * (facetExcess X w - 1)) = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ chargeTerm_nonneg _ _] at h0
    have := (chargeTerm_eq_zero_iff (hX.degreeExcess_le_two_mul_facetExcess h4 hw)).1
      (h0 w (hX.extremePoints_finite.mem_toFinset.2 hw))
    simpa using this
  · intro hall
    have hβ : ∑ w ∈ hX.extremePoints_finite.toFinset, facetExcess X w * (facetExcess X w - 1) =
        0 := by
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      have := hall w (hX.extremePoints_finite.mem_toFinset.1 hw)
      simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at this
      rcases this with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num
    have hδ : ∑ᶠ K : {K : Face X // K.rank = 2},
        edgeDefect X (K.val : Set E) * (edgeDefect X (K.val : Set E) - 1) = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun K ↦ ?_
      obtain ⟨a, ha, b, -, -, hG⟩ := (Face.rank_eq_two_iff hX K.val).1 K.property
      have hE : IsEdge X a b := ⟨K.val, K.property, hG⟩
      have h1 := hX.edgeDefect_le_two_mul_facetExcess_sub h4 ha hE
      have h2 := hX.edgeDefect_le_degreeExcess h4 ha hE
      have h3 := hX.edgeDefect_face_nonneg h4 K
      rw [hG] at h3 ⊢
      have := hall a ha
      simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at this
      have hd : edgeDefect X (segment ℝ a b) = 0 ∨ edgeDefect X (segment ℝ a b) = 1 := by
        rcases this with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> omega
      rcases hd with h | h <;> rw [h] <;> norm_num
    have := hX.packing_exact h4
    rw [hβ, hδ] at this
    linarith

/-- **Part (g), (i) ⇔ (ii)**: equality in the defect form of the packing bound holds iff
every vertex has label `(α_w, β_w)` equal to `(0,0)`, `(1,1)` or `(1,2)`. Proved from the defect
remainder identity, with `α_w = 0 → β_w = 0` (corner identity) at every vertex. -/
theorem packing_defect_eq_iff (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    (disjointFacetPairs X : ℤ) + 2 * toricG2 X + 2 * flagDefect X =
        facetSurplus X * (facetSurplus X + 1) ↔
      ∀ w ∈ extremePoints ℝ X,
        (degreeExcess X w, facetExcess X w) ∈ ({(0, 0), (1, 1), (1, 2)} : Set (ℤ × ℤ)) := by
  have hnn : ∀ w ∈ hX.extremePoints_finite.toFinset,
      0 ≤ (degreeExcess X w - facetExcess X w) ^ 2 + facetExcess X w ^ 2 +
        3 * degreeExcess X w - 4 * facetExcess X w := fun w hw ↦ by
    have hw' := hX.extremePoints_finite.mem_toFinset.1 hw
    exact defectTerm_nonneg (hX.degreeExcess_nonneg h4 hw')
      (hX.facetExcess_eq_zero_of_degreeExcess_eq_zero h4 hw')
  constructor
  · intro heq w hw
    have hR := hX.packing_remainder_defect h4
    have hT := hX.finsum_edgeTerm_nonneg' h4
    have hV := Finset.sum_nonneg hnn
    have h0 : ∑ w ∈ hX.extremePoints_finite.toFinset,
        ((degreeExcess X w - facetExcess X w) ^ 2 + facetExcess X w ^ 2 +
          3 * degreeExcess X w - 4 * facetExcess X w) = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg hnn] at h0
    have := (defectTerm_eq_zero_iff (hX.degreeExcess_nonneg h4 hw)
      (hX.facetExcess_eq_zero_of_degreeExcess_eq_zero h4 hw)).1
      (h0 w (hX.extremePoints_finite.mem_toFinset.2 hw))
    simpa using this
  · intro hall
    have hV : ∑ w ∈ hX.extremePoints_finite.toFinset,
        ((degreeExcess X w - facetExcess X w) ^ 2 + facetExcess X w ^ 2 +
          3 * degreeExcess X w - 4 * facetExcess X w) = 0 := by
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      have hw' := hX.extremePoints_finite.mem_toFinset.1 hw
      exact (defectTerm_eq_zero_iff (hX.degreeExcess_nonneg h4 hw')
        (hX.facetExcess_eq_zero_of_degreeExcess_eq_zero h4 hw')).2 (by simpa using hall w hw')
    have hT : ∑ᶠ K : {K : Face X // K.rank = 2}, edgeDefect X (K.val : Set E) *
        ((∑ᶠ x ∈ extremePoints ℝ (K.val : Set E), degreeExcess X x) -
          2 * edgeDefect X (K.val : Set E)) = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun K ↦ ?_
      obtain ⟨a, ha, b, hb, hab, hG⟩ := (Face.rank_eq_two_iff hX K.val).1 K.property
      have hE : IsEdge X a b := ⟨K.val, K.property, hG⟩
      have h1 := hX.edgeDefect_le_degreeExcess h4 ha hE
      have h2 := hX.edgeDefect_le_degreeExcess h4 hb hE.symm
      have h3 := hX.edgeDefect_face_nonneg h4 K
      rw [segment_symm] at h2
      rw [hG] at h3 ⊢
      rw [extremePoints_segment, finsum_mem_pair hab]
      have ha' := hall a ha
      have hb' := hall b hb
      simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at ha' hb'
      have : edgeDefect X (segment ℝ a b) = 0 ∨ (edgeDefect X (segment ℝ a b) = 1 ∧
          degreeExcess X a = 1 ∧ degreeExcess X b = 1) := by omega
      rcases this with h | ⟨h, h5, h6⟩ <;> rw [h]
      · simp
      · rw [h5, h6]
        norm_num
    have := hX.packing_remainder_defect h4
    rw [hV, hT] at this
    linarith

/-! ### The label counts -/

/-- The number of vertices with a given label, as a finite sum of indicators. -/
private theorem ncard_label_eq_sum (hX : PolytopeSet X) (p : ℤ × ℤ) :
    (({w ∈ extremePoints ℝ X | (degreeExcess X w, facetExcess X w) = p}.ncard : ℕ) : ℤ) =
      ∑ w ∈ hX.extremePoints_finite.toFinset,
        if (degreeExcess X w, facetExcess X w) = p then (1 : ℤ) else 0 := by
  classical
  have : {w ∈ extremePoints ℝ X | (degreeExcess X w, facetExcess X w) = p} =
      ↑(hX.extremePoints_finite.toFinset.filter fun w ↦ (degreeExcess X w, facetExcess X w) = p)
        := by
    ext w
    simp
  rw [this, Set.ncard_coe_finset, Finset.card_filter]
  push_cast
  rfl

/-- **Part (f), counts**: under equality in the charge form of the packing bound, exactly
`2 z` vertices have label `(1, 1)` and exactly `u - z` have label `(2, 1)`; in particular
`z ≤ u`. -/
theorem ncard_label_of_packing_charge_eq (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (heq : (disjointFacetPairs X : ℤ) + 2 * toricG2 X + 2 * charge X =
      facetSurplus X * (facetSurplus X + 1)) :
    ({w ∈ extremePoints ℝ X | (degreeExcess X w, facetExcess X w) = (1, 1)}.ncard : ℤ) =
        2 * flagDefect X ∧
      ({w ∈ extremePoints ℝ X | (degreeExcess X w, facetExcess X w) = (2, 1)}.ncard : ℤ) =
        charge X - flagDefect X := by
  have hall := (hX.packing_charge_eq_iff h4).1 heq
  rw [hX.ncard_label_eq_sum, hX.ncard_label_eq_sum]
  have hα : ∑ w ∈ hX.extremePoints_finite.toFinset, degreeExcess X w =
      ∑ w ∈ hX.extremePoints_finite.toFinset,
        ((if (degreeExcess X w, facetExcess X w) = (1, 1) then (1 : ℤ) else 0) +
          2 * if (degreeExcess X w, facetExcess X w) = (2, 1) then (1 : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have := hall w (hX.extremePoints_finite.mem_toFinset.1 hw)
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at this
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have hβ : ∑ w ∈ hX.extremePoints_finite.toFinset, facetExcess X w =
      ∑ w ∈ hX.extremePoints_finite.toFinset,
        ((if (degreeExcess X w, facetExcess X w) = (1, 1) then (1 : ℤ) else 0) +
          if (degreeExcess X w, facetExcess X w) = (2, 1) then (1 : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have := hall w (hX.extremePoints_finite.mem_toFinset.1 hw)
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at this
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  rw [hX.sum_degreeExcess h4, Finset.sum_add_distrib, ← Finset.mul_sum] at hα
  rw [hX.sum_facetExcess h4, Finset.sum_add_distrib] at hβ
  constructor <;> linarith

/-- **Part (g), counts**: under equality in the defect form of the packing bound, exactly
`3 u - z` vertices have label `(1, 1)` and exactly `z - u` have label `(1, 2)`; in particular
`u ≤ z ≤ 3 u`. -/
theorem ncard_label_of_packing_defect_eq (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (heq : (disjointFacetPairs X : ℤ) + 2 * toricG2 X + 2 * flagDefect X =
      facetSurplus X * (facetSurplus X + 1)) :
    ({w ∈ extremePoints ℝ X | (degreeExcess X w, facetExcess X w) = (1, 1)}.ncard : ℤ) =
        3 * charge X - flagDefect X ∧
      ({w ∈ extremePoints ℝ X | (degreeExcess X w, facetExcess X w) = (1, 2)}.ncard : ℤ) =
        flagDefect X - charge X := by
  have hall := (hX.packing_defect_eq_iff h4).1 heq
  rw [hX.ncard_label_eq_sum, hX.ncard_label_eq_sum]
  have hα : ∑ w ∈ hX.extremePoints_finite.toFinset, degreeExcess X w =
      ∑ w ∈ hX.extremePoints_finite.toFinset,
        ((if (degreeExcess X w, facetExcess X w) = (1, 1) then (1 : ℤ) else 0) +
          if (degreeExcess X w, facetExcess X w) = (1, 2) then (1 : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have := hall w (hX.extremePoints_finite.mem_toFinset.1 hw)
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at this
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have hβ : ∑ w ∈ hX.extremePoints_finite.toFinset, facetExcess X w =
      ∑ w ∈ hX.extremePoints_finite.toFinset,
        ((if (degreeExcess X w, facetExcess X w) = (1, 1) then (1 : ℤ) else 0) +
          2 * if (degreeExcess X w, facetExcess X w) = (1, 2) then (1 : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have := hall w (hX.extremePoints_finite.mem_toFinset.1 hw)
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at this
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  rw [hX.sum_degreeExcess h4, Finset.sum_add_distrib] at hα
  rw [hX.sum_facetExcess h4, Finset.sum_add_distrib, ← Finset.mul_sum] at hβ
  constructor <;> linarith

/-! ### The support packing corollary -/

/-- The vertex term of the charge remainder is at least `4 β - 2 α - 2 · 1_{α ≠ 0}`, for
`α ≥ 0` with `α = 0 → β = 0`. The case `α = 0` needs `β = 0`: for arbitrary integers `c(0, 1) = 0`
while the right side is `4`. -/
private theorem chargeTerm_ge {a b : ℤ} (ha : 0 ≤ a) (h0 : a = 0 → b = 0) :
    4 * b - 2 * a - 2 * (if a = 0 then (0 : ℤ) else 1) ≤
      (a - b) * (a - b - 1) + b * (b - 1) := by
  rcases (show a = 0 ∨ a = 1 ∨ 2 ≤ a by omega) with rfl | rfl | h2
  · rw [h0 rfl]
    norm_num
  · have : 0 ≤ (b - 1) * (b - 2) := by
      rcases le_or_gt b 1 with h | h <;> nlinarith
    norm_num
    nlinarith
  · have hne : ¬ a = 0 := by omega
    simp only [hne, ↓reduceIte]
    nlinarith [sq_nonneg (2 * b - a - 2)]

/-- The number of nonsimple vertices, as a finite sum of indicators. -/
private theorem ncard_nonsimple_eq_sum (hX : PolytopeSet X) :
    (({w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}.ncard : ℕ) : ℤ) =
      ∑ w ∈ hX.extremePoints_finite.toFinset,
        if degreeExcess X w = 0 then (0 : ℤ) else 1 := by
  classical
  have : {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0} =
      ↑(hX.extremePoints_finite.toFinset.filter fun w ↦ degreeExcess X w ≠ 0) := by
    ext w
    simp
  rw [this, Set.ncard_coe_finset, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases h : degreeExcess X w = 0 <;> simp [h]

/-- **The support packing corollary**, doubled: if `h` is the number of nonsimple vertices (those
with
`α_w ≠ 0`), then `D + 2 g + 2 z + 2 u ≤ e (e + 1) + h`, i.e.
`2 (d(X) + g + z + u) ≤ e (e + 1) + h`. By the charge remainder (b), the vertex terms satisfy
`c(α_w, β_w) ≥ 4 β_w - 2 α_w - 2 · 1_{α_w ≠ 0}` (which uses `α_w = 0 → β_w = 0`), and the edge terms
are nonnegative. -/
theorem disjointFacetPairs_add_le_of_nonsimple (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    (disjointFacetPairs X : ℤ) + 2 * toricG2 X + 2 * flagDefect X + 2 * charge X ≤
      facetSurplus X * (facetSurplus X + 1) +
        ({w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}.ncard : ℤ) := by
  have hR := hX.packing_remainder_charge h4
  have hT := hX.finsum_edgeTerm_nonneg' h4
  have hV : ∑ w ∈ hX.extremePoints_finite.toFinset,
        (4 * facetExcess X w - 2 * degreeExcess X w -
          2 * (if degreeExcess X w = 0 then (0 : ℤ) else 1)) ≤
      ∑ w ∈ hX.extremePoints_finite.toFinset,
        ((degreeExcess X w - facetExcess X w) * (degreeExcess X w - facetExcess X w - 1) +
          facetExcess X w * (facetExcess X w - 1)) :=
    Finset.sum_le_sum fun w hw ↦ by
      have hw' := hX.extremePoints_finite.mem_toFinset.1 hw
      exact chargeTerm_ge (hX.degreeExcess_nonneg h4 hw')
        (hX.facetExcess_eq_zero_of_degreeExcess_eq_zero h4 hw')
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, hX.sum_facetExcess h4, hX.sum_degreeExcess h4] at hV
  rw [hX.ncard_nonsimple_eq_sum]
  linarith

/-! ### Tier 2: the vertex figure -/

section Figure

variable {E' : Type*} [AddCommGroup E'] [Module ℝ E'] {Y : Set E'} {w : E} {W T : Face X}

/-- **The face numbers of the vertex figure**: if `Ψ : [{w}, X] ≃o Face Y` lowers ranks by one,
then `Y` is a nonempty three-polytope with `α_w + 4` vertices and `β_w + 4` facets. -/
private theorem figure_counts (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hw : w ∈ extremePoints ℝ X) (hW : (W : Set E) = {w}) (hT : (T : Set E) = X)
    (hY : PolytopeSet Y) (Ψ : Set.Icc W T ≃o Face Y)
    (hΨ : ∀ H : Set.Icc W T, (Ψ H).rank + W.rank = (H : Face X).rank) :
    Y.Nonempty ∧ finrank ℝ (vectorSpan ℝ Y) = 3 ∧
      ((extremePoints ℝ Y).ncard : ℤ) = degreeExcess X w + 4 ∧
      (Nat.card {G : Face Y // G.rank = 3} : ℤ) = facetExcess X w + 4 := by
  have hwX : w ∈ X := extremePoints_subset hw
  have hWle : W ≤ T := by
    change (W : Set E) ⊆ T
    rw [hW, hT]
    exact singleton_subset_iff.2 hwX
  have hWr : W.rank = 1 := (Face.rank_eq_one_iff hX W).2 ⟨w, hw, hW⟩
  set bot : Set.Icc W T := ⟨W, le_rfl, hWle⟩ with hbot_def
  set top : Set.Icc W T := ⟨T, hWle, le_rfl⟩ with htop_def
  have hbot : (Ψ bot : Set E') = ∅ := by
    rw [← Face.rank_eq_zero_iff]
    have := hΨ bot
    change (Ψ bot).rank + W.rank = W.rank at this
    omega
  have hle : ∀ K : Face Y, Ψ bot ≤ K := fun K ↦ by
    change (Ψ bot : Set E') ⊆ K
    rw [hbot]
    exact empty_subset _
  have hcount : ∀ k, Nat.card {K : Face Y // K.rank = k} =
      Nat.card {K : Face X // K.rank = k + 1 ∧ w ∈ (K : Set E)} := fun k ↦ by
    have h := natCard_rank_ge_orderIso_Icc Ψ hΨ bot k
    rw [hWr] at h
    refine (Nat.card_congr (Equiv.subtypeEquivRight fun K ↦
      ⟨fun h ↦ ⟨h, hle K⟩, fun h ↦ h.1⟩)).trans (h.trans (Nat.card_congr
        (Equiv.subtypeEquivRight fun K ↦ and_congr_right fun _ ↦ ?_)))
    constructor
    · rintro ⟨h1, -⟩
      have : (W : Set E) ⊆ K := h1
      rw [hW] at this
      exact this rfl
    · intro h1
      refine ⟨?_, ?_⟩
      · change (W : Set E) ⊆ K
        rw [hW]
        exact singleton_subset_iff.2 h1
      · change (K : Set E) ⊆ T
        rw [hT]
        exact K.isFaceOf.isExtreme.subset
  -- the top face of `Y` is `Ψ top`, of rank `5 - 1`
  have hTne : (T : Set E).Nonempty := ⟨w, by rw [hT]; exact hwX⟩
  have hTr : T.rank = 5 := by
    rw [Face.rank_eq_finrank_vectorSpan_add_one T hTne, hT, h4]
  have hr : (Ψ top).rank = 4 := by
    have := hΨ top
    change (Ψ top).rank + W.rank = T.rank at this
    omega
  have hYtop : (Ψ top : Set E') = Y := by
    refine Subset.antisymm (Ψ top).isFaceOf.isExtreme.subset ?_
    have : (⟨Y, IsFaceOf.self hY.convex⟩ : Face Y) ≤ Ψ top := by
      have h1 := Ψ.monotone (show (Ψ.symm ⟨Y, IsFaceOf.self hY.convex⟩) ≤ top from
        (Ψ.symm _).property.2)
      rwa [Ψ.apply_symm_apply] at h1
    exact this
  have hne : Y.Nonempty := by
    rw [← hYtop]
    refine ne_empty_iff_nonempty.1 fun h ↦ ?_
    have := (Face.rank_eq_zero_iff (Ψ top)).2 h
    omega
  refine ⟨hne, ?_, ?_, ?_⟩
  · have := Face.rank_eq_finrank_vectorSpan_add_one (Ψ top) (by rwa [hYtop])
    rw [hYtop] at this
    omega
  · rw [← hY.natCard_rank_eq_one, hcount 1, degreeExcess]
    push_cast
    ring
  · rw [hcount 3, facetExcess]
    push_cast
    ring

/-- The face numbers of a polytope combinatorially equivalent to a model `M`. -/
private theorem counts_of_combEquiv {F : Type*} [AddCommGroup F] [Module ℝ F] {M : Set F}
    (hY : PolytopeSet Y) (hM : PolytopeSet M)
    (h : CombEquiv Y M) :
    (extremePoints ℝ Y).ncard = (extremePoints ℝ M).ncard ∧
      Nat.card {G : Face Y // G.rank = 3} = Nat.card {G : Face M // G.rank = 3} := by
  refine ⟨?_, h.natCard_rank_eq hY hM 3⟩
  rw [← hY.natCard_rank_eq_one, ← hM.natCard_rank_eq_one]
  exact h.natCard_rank_eq hY hM 1

/-- Under an order anti-isomorphism of face posets, the ranks of `G` and of its image add up to the
rank of the top face: the empty face goes to the top, and covers go to reversed covers. -/
private theorem rank_add_rank_antiIso {F : Type*} [AddCommGroup F] [Module ℝ F] {A : Set E}
    {B : Set F} (hA : PolytopeSet A) (hB : PolytopeSet B) (Θ : Face A ≃o (Face B)ᵒᵈ)
    (G : Face A) :
    G.rank + (OrderDual.ofDual (Θ G)).rank = (⟨B, IsFaceOf.self hB.convex⟩ : Face B).rank := by
  induction hn : G.rank generalizing G with
  | zero =>
    rw [Face.rank_eq_zero_iff] at hn
    have hle : G ≤ Θ.symm (OrderDual.toDual ⟨B, IsFaceOf.self hB.convex⟩) :=
      show (G : Set E) ⊆ _ by
        rw [hn]
        exact empty_subset _
    have h1 := Θ.monotone hle
    rw [Θ.apply_symm_apply] at h1
    have h2 : (⟨B, IsFaceOf.self hB.convex⟩ : Face B) ≤ OrderDual.ofDual (Θ G) := h1
    have h3 : ((⟨B, IsFaceOf.self hB.convex⟩ : Face B) : Set F) =
        (OrderDual.ofDual (Θ G) : Face B) :=
      Subset.antisymm h2 (OrderDual.ofDual (Θ G)).isFaceOf.isExtreme.subset
    rw [Face.rank_eq_of_coe_eq h3]
    omega
  | succ n ih =>
    obtain ⟨K, hKG, hK⟩ := Face.exists_covBy_rank_add_one hA hn
    have hc := (apply_covBy_apply_iff Θ).2 hKG
    have hc' : OrderDual.ofDual (Θ G) ⋖ OrderDual.ofDual (Θ K) := hc.ofDual
    have h1 := (Face.covBy_iff_rank_eq_add_one hB).1 hc'
    have h2 := ih K hK
    omega

/-! ### Face numbers of the models -/

private theorem polytopeSet_prodModel (p q : ℕ) : PolytopeSet (simplexModel p ×ˢ simplexModel q) :=
  (polytopeSet_simplexModel p).prod (polytopeSet_simplexModel q)

private theorem polytopeSet_pyrModel_prodModel (p q h : ℕ) :
    PolytopeSet (pyrModel h (simplexModel p ×ˢ simplexModel q)) :=
  polytopeSet_pyrModel (polytopeSet_prodModel p q) h

/-- The triangle `Δ_3` has `4` vertices and `4` facets. -/
private theorem simplexModel_three_counts :
    (extremePoints ℝ (simplexModel 3)).ncard = 4 ∧
      Nat.card {G : Face (simplexModel 3) // G.rank = 3} = 4 := by
  have hP := polytopeSet_simplexModel 3
  have hk : ∀ k, Nat.card {G : Face (simplexModel 3) // G.rank = k} =
      (Finset.univ.filter fun S : Finset (Fin 4) ↦ S.card = k).card := by
    intro k
    obtain ⟨s, hs⟩ := simplexModel_eq_closedInterior 3
    obtain ⟨e, he, -⟩ := exists_orderIso_finset_closedInterior s
    rw [← Nat.card_eq_finsetCard]
    rw [hs]
    exact Nat.card_congr (e.toEquiv.subtypeEquiv fun G ↦ by
      rw [(he G).1]
      simp)
  refine ⟨?_, ?_⟩
  · rw [← hP.natCard_rank_eq_one, hk]
    decide
  · rw [hk]
    decide

/-- The square pyramid `pyr¹ (Δ_1 × Δ_1)` has `5` vertices and `5` facets. -/
private theorem pyrModel_one_counts :
    (extremePoints ℝ (pyrModel 1 (simplexModel 1 ×ˢ simplexModel 1))).ncard = 5 ∧
      Nat.card {G : Face (pyrModel 1 (simplexModel 1 ×ˢ simplexModel 1)) // G.rank = 3} = 5 := by
  refine ⟨by simp [ncard_extremePoints_pyrModel_simplexModel_prod], ?_⟩
  have := natCard_facets_pyrModel_simplexModel_prod (p := 1) (q := 1) le_rfl le_rfl 1
  simpa using this

/-- The prism `Δ_2 × Δ_1` has `6` vertices and `5` facets,
through `pyr⁰ (Δ_2 × Δ_1)`. -/
theorem prismModel_counts :
    (extremePoints ℝ (simplexModel 2 ×ˢ simplexModel 1)).ncard = 6 ∧
      Nat.card {G : Face (simplexModel 2 ×ˢ simplexModel 1) // G.rank = 3} = 5 := by
  have hc := combEquiv_pyrModel_zero (polytopeSet_prodModel 2 1)
  have hP0 := polytopeSet_pyrModel_prodModel 2 1 0
  refine ⟨?_, ?_⟩
  · rw [← (polytopeSet_prodModel 2 1).natCard_rank_eq_one,
      ← hc.natCard_rank_eq hP0 (polytopeSet_prodModel 2 1) 1, hP0.natCard_rank_eq_one,
      ncard_extremePoints_pyrModel_simplexModel_prod]
  · have := natCard_facets_pyrModel_simplexModel_prod (p := 2) (q := 1) (by norm_num) le_rfl 0
    rw [← hc.natCard_rank_eq hP0 (polytopeSet_prodModel 2 1) 3]
    simpa using this

/-- The centred triangle is a polytope. -/
private theorem polytopeSet_triangleModel' : PolytopeSet triangleModel := by
  classical
  exact ⟨{![1, 0], ![0, 1], ![-1, -1]}, by simp [triangleModel]⟩

/-- `[-1, 1]` is a polytope. -/
private theorem polytopeSet_Icc' : PolytopeSet (Icc (-1 : ℝ) 1) := by
  classical
  refine ⟨{-1, 1}, ?_⟩
  rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, segment_eq_Icc (by norm_num)]

/-- The triangular bipyramid is a polytope. -/
private theorem polytopeSet_bipyrModel : PolytopeSet bipyrModel :=
  polytopeSet_triangleModel'.freeSum polytopeSet_Icc'

/-- The triangular bipyramid has `5` vertices and `6` facets: its face poset is anti-isomorphic to
that of the prism `Δ_2 × Δ_1` (`exists_orderIso_bipyrModel`), with ranks adding up to `4`, so its
vertices and facets are the facets and vertices of the prism. -/
private theorem bipyrModel_counts :
    (extremePoints ℝ bipyrModel).ncard = 5 ∧ Nat.card {G : Face bipyrModel // G.rank = 3} = 6 := by
  obtain ⟨Θ⟩ := exists_orderIso_bipyrModel
  have hZ := polytopeSet_bipyrModel
  have hP := polytopeSet_prodModel 2 1
  have hsum := rank_add_rank_antiIso hZ hP Θ
  have hne : (simplexModel 2 ×ˢ simplexModel 1).Nonempty := by
    have h2 : (simplexModel 2).Nonempty := Set.Nonempty.convexHull (𝕜 := ℝ) (Set.range_nonempty _)
    have h1 : (simplexModel 1).Nonempty := Set.Nonempty.convexHull (𝕜 := ℝ) (Set.range_nonempty _)
    exact h2.prod h1
  have htop : (⟨simplexModel 2 ×ˢ simplexModel 1, IsFaceOf.self hP.convex⟩ :
      Face (simplexModel 2 ×ˢ simplexModel 1)).rank = 4 := by
    rw [Face.rank_eq_finrank_vectorSpan_add_one _ hne]
    change finrank ℝ (vectorSpan ℝ (simplexModel 2 ×ˢ simplexModel 1)) + 1 = 4
    rw [finrank_vectorSpan_simplexModel_prod]
  have hbij : ∀ k l : ℕ, k + l = 4 → Nat.card {G : Face bipyrModel // G.rank = k} =
      Nat.card {H : Face (simplexModel 2 ×ˢ simplexModel 1) // H.rank = l} := fun k l hkl ↦
    Nat.card_congr ((Θ.toEquiv.trans OrderDual.ofDual).subtypeEquiv fun G ↦ by
      change G.rank = k ↔ (OrderDual.ofDual (Θ G)).rank = l
      have := hsum G
      omega)
  refine ⟨?_, ?_⟩
  · rw [← hZ.natCard_rank_eq_one, hbij 1 3 rfl]
    exact prismModel_counts.2
  · rw [hbij 3 1 rfl, hP.natCard_rank_eq_one]
    exact prismModel_counts.1

/-- The first two palette cases of the type of the vertex figure, from its face numbers: label
`(0, 0)` gives `Δ_3` and label `(1, 1)` gives the square pyramid. -/
private theorem combEquiv_of_label_small (hY : PolytopeSet Y) (hne : Y.Nonempty)
    (hd : finrank ℝ (vectorSpan ℝ Y) = 3) {a b : ℤ}
    (h0 : ((extremePoints ℝ Y).ncard : ℤ) = a + 4)
    (h2 : (Nat.card {G : Face Y // G.rank = 3} : ℤ) = b + 4) :
    ((a, b) = (0, 0) → CombEquiv Y (simplexModel 3)) ∧
      ((a, b) = (1, 1) →
        CombEquiv Y (pyrModel 1 (simplexModel 1 ×ˢ simplexModel 1))) := by
  simp only [Prod.mk.injEq]
  refine ⟨fun ⟨_, hb⟩ ↦ (hY.combEquiv_simplexModel_of_natCard_facets hne hd ?_).1, fun ⟨ha,
    hb⟩ ↦ ?_⟩
  · omega
  · have h5 : (extremePoints ℝ Y).ncard = 5 := by omega
    rcases hY.five_vertex_types hd h5 with ⟨-, hc⟩ | ⟨h6, -⟩
    · exact hc
    · omega

/-- Label `(2, 1)` forces the type of the prism `Δ_2 × Δ_1`: six facets-minus-one, i.e. five
facets, give `pyr^h (Δ_p × Δ_q)`, and six vertices single out `h = 0` and
`{p, q} = {1, 2}` (the pyramid product models lemma (e), (b)). -/
theorem combEquiv_prism_of_counts (hY : PolytopeSet Y) (hd : finrank ℝ (vectorSpan ℝ Y) = 3)
    (h0 : (extremePoints ℝ Y).ncard = 6) (h2 : Nat.card {G : Face Y // G.rank = 3} = 5) :
    CombEquiv Y (simplexModel 2 ×ˢ simplexModel 1) := by
  obtain ⟨p, q, h, hp, hq, hs, hc⟩ :=
    hY.exists_combEquiv_pyrModel_of_natCard_facets hd (by omega : _ = 3 + 2)
  have hn : (p + 1) * (q + 1) + h = 6 := by
    rw [← ncard_extremePoints_pyrModel_simplexModel_prod, ← h0]
    exact (counts_of_combEquiv hY (polytopeSet_pyrModel_prodModel p q h) hc).1.symm
  have hp2 : p ≤ 2 := by omega
  have hq2 : q ≤ 2 := by omega
  have hpqh : h = 0 ∧ ((p = 2 ∧ q = 1) ∨ (p = 1 ∧ q = 2)) := by
    interval_cases p <;> interval_cases q <;> omega
  obtain ⟨rfl, hpq⟩ := hpqh
  have hc' := hc.trans (combEquiv_pyrModel_zero (polytopeSet_prodModel p q))
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hc'
  · exact hc'.trans (combEquiv_prod_comm _ _)

/-- **Part (f), (ii) ⇔ (iii)**: the label `(α_w, β_w)` of a vertex `w` of a four-polytope
`X` lies in `{(0,0), (1,1), (2,1)}` iff its vertex figure `Y` is combinatorially a tetrahedron, a
square pyramid or a triangular prism. Here `Y` is any polytope with an order isomorphism
`Ψ : [{w}, X] ≃o Face Y` lowering ranks by one (the hypothesis of
`natCard_rank_ge_orderIso_Icc`). The types come from the recognition theorems
(`combEquiv_simplexModel_of_natCard_facets`, `five_vertex_types`,
`exists_combEquiv_pyrModel_of_natCard_facets`), not from the inequality (e); the converse reads the
face numbers off the models. -/
theorem label_mem_iff_combEquiv_charge (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hw : w ∈ extremePoints ℝ X)
    (hW : (W : Set E) = {w}) (hT : (T : Set E) = X) (hY : PolytopeSet Y)
    (Ψ : Set.Icc W T ≃o Face Y)
    (hΨ : ∀ H : Set.Icc W T, (Ψ H).rank + W.rank = (H : Face X).rank) :
    (degreeExcess X w, facetExcess X w) ∈ ({(0, 0), (1, 1), (2, 1)} : Set (ℤ × ℤ)) ↔
      CombEquiv Y (simplexModel 3) ∨
        CombEquiv Y (pyrModel 1 (simplexModel 1 ×ˢ simplexModel 1)) ∨
          CombEquiv Y (simplexModel 2 ×ˢ simplexModel 1) := by
  obtain ⟨hne, hd, h0, h2⟩ := figure_counts hX h4 hw hW hT hY Ψ hΨ
  obtain ⟨hs0, hs1⟩ := combEquiv_of_label_small hY hne hd h0 h2
  constructor
  · intro h
    simp only [mem_insert_iff, mem_singleton_iff] at h
    rcases h with h | h | h
    · exact Or.inl (hs0 h)
    · exact Or.inr (Or.inl (hs1 h))
    · refine Or.inr (Or.inr (combEquiv_prism_of_counts hY hd ?_ ?_))
      · simp only [Prod.mk.injEq] at h
        omega
      · simp only [Prod.mk.injEq] at h
        omega
  · rintro (hc | hc | hc)
    · obtain ⟨c0, c2⟩ := counts_of_combEquiv hY (polytopeSet_simplexModel 3) hc
      rw [simplexModel_three_counts.1] at c0
      rw [simplexModel_three_counts.2] at c2
      have : degreeExcess X w = 0 := by omega
      have : facetExcess X w = 0 := by omega
      simp [*]
    · obtain ⟨c0, c2⟩ := counts_of_combEquiv hY (polytopeSet_pyrModel_prodModel 1 1 1) hc
      rw [pyrModel_one_counts.1] at c0
      rw [pyrModel_one_counts.2] at c2
      have : degreeExcess X w = 1 := by omega
      have : facetExcess X w = 1 := by omega
      simp [*]
    · obtain ⟨c0, c2⟩ := counts_of_combEquiv hY (polytopeSet_prodModel 2 1) hc
      rw [prismModel_counts.1] at c0
      rw [prismModel_counts.2] at c2
      have : degreeExcess X w = 2 := by omega
      have : facetExcess X w = 1 := by omega
      simp [*]

/-- **Part (g), (ii) ⇔ (iii)**: the label `(α_w, β_w)` of a vertex `w` lies in
`{(0,0), (1,1), (1,2)}` iff its vertex figure `Y` is combinatorially a tetrahedron, a square pyramid
or a triangular bipyramid. Same hypotheses as `label_mem_iff_combEquiv_charge`; the bipyramid comes
from `five_vertex_types` (six facets) and its face numbers from `exists_orderIso_bipyrModel`. -/
theorem label_mem_iff_combEquiv_defect (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hw : w ∈ extremePoints ℝ X)
    (hW : (W : Set E) = {w}) (hT : (T : Set E) = X) (hY : PolytopeSet Y)
    (Ψ : Set.Icc W T ≃o Face Y)
    (hΨ : ∀ H : Set.Icc W T, (Ψ H).rank + W.rank = (H : Face X).rank) :
    (degreeExcess X w, facetExcess X w) ∈ ({(0, 0), (1, 1), (1, 2)} : Set (ℤ × ℤ)) ↔
      CombEquiv Y (simplexModel 3) ∨
        CombEquiv Y (pyrModel 1 (simplexModel 1 ×ˢ simplexModel 1)) ∨ CombEquiv Y bipyrModel := by
  obtain ⟨hne, hd, h0, h2⟩ := figure_counts hX h4 hw hW hT hY Ψ hΨ
  obtain ⟨hs0, hs1⟩ := combEquiv_of_label_small hY hne hd h0 h2
  constructor
  · intro h
    simp only [mem_insert_iff, mem_singleton_iff] at h
    rcases h with h | h | h
    · exact Or.inl (hs0 h)
    · exact Or.inr (Or.inl (hs1 h))
    · refine Or.inr (Or.inr ?_)
      simp only [Prod.mk.injEq] at h
      have h5 : (extremePoints ℝ Y).ncard = 5 := by omega
      rcases hY.five_vertex_types hd h5 with ⟨h5f, -⟩ | ⟨-, hc, -⟩
      · omega
      · exact hc
  · rintro (hc | hc | hc)
    · obtain ⟨c0, c2⟩ := counts_of_combEquiv hY (polytopeSet_simplexModel 3) hc
      rw [simplexModel_three_counts.1] at c0
      rw [simplexModel_three_counts.2] at c2
      have : degreeExcess X w = 0 := by omega
      have : facetExcess X w = 0 := by omega
      simp [*]
    · obtain ⟨c0, c2⟩ := counts_of_combEquiv hY (polytopeSet_pyrModel_prodModel 1 1 1) hc
      rw [pyrModel_one_counts.1] at c0
      rw [pyrModel_one_counts.2] at c2
      have : degreeExcess X w = 1 := by omega
      have : facetExcess X w = 1 := by omega
      simp [*]
    · obtain ⟨c0, c2⟩ := counts_of_combEquiv hY polytopeSet_bipyrModel hc
      rw [bipyrModel_counts.1] at c0
      rw [bipyrModel_counts.2] at c2
      have : degreeExcess X w = 1 := by omega
      have : facetExcess X w = 2 := by omega
      simp [*]

end Figure

end PolytopeSet

end KalaiD5
