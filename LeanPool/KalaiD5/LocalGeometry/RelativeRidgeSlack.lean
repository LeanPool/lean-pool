/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Algebra.Order.Group.Indicator
public import LeanPool.KalaiD5.Counting.LocalBounds
public import LeanPool.KalaiD5.Counting.RidgeMoments
public import LeanPool.KalaiD5.LocalGeometry.RelativeRidgeBound

/-!
# The exact relative slack of a ridge and the relative ridge bound

For a facet `R` (a face of rank `4`) of a four-polytope `X`, put
`ε_R = 2 (f₂(R) - 4) - (f₀(R) - 4)`, written inline.
* `PolytopeSet.facetExcess_le_two_mul_degreeExcess`: `β_w ≤ 2 α_w` (clause (e)).
* `PolytopeSet.relative_ridge_slack_eq`: the exact relative slack
  `3 u + z - 3 ε_R = 4 z_in + 2 z_out + ∑_{w ∉ R} (2 α_w - β_w) + 3 ∑_{w ∈ R} η_{wR}` (clause (d)).
* `PolytopeSet.three_mul_ridgeMoment_le`: `3 ε_R ≤ 3 u + z` (clause (f)).
* `PolytopeSet.max_le_finsum_max_ridgeMoment` and `PolytopeSet.max_ridgeMoment_le_min_capacity`:
  the ridge-moment capacities of the selected ridge price theorem (b), (d).

Route. Every vertex `w` of `X` satisfies `α_w + β_w = (2 α_w - β_w) +
∑_{K ∋ w} δ_K` (corner identity); for `w ∈ R` the corner balance
`facetExcess_eq_add_exteriorCycleRank`
of `RelativeRidgeBound.lean` replaces `β_w`. Summing `α_w + β_w` over the vertices
(`sum_degreeExcess`,
`sum_facetExcess`) gives `3 u + z`. The sum of the degrees `deg_R w - 3` of the three-polytope `R`
is `ε_R` (`sum_natCard_edges_mem`, `ridgeMoment_eq_of_finrank_eq_three`). What is left is a double
count of the edge defects: an edge `K` with endpoints `a`, `b` lies in `R` iff both endpoints do and
is disjoint from `R` iff neither does (`R` is extreme), and the weights `3 [K ⊆ R] - 1` at the
endpoints in `R` and `1` at those outside add up to `4`, `2` and `0` on the three classes of edges.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

variable {w : E}

/-- **Part (e)**: `2 α_w - β_w = Δ₂(X/w) ≥ 0`, the vertex figure `X/w` being a
three-polytope. -/
theorem facetExcess_le_two_mul_degreeExcess (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {w : E} (hw : w ∈ extremePoints ℝ X) :
    facetExcess X w ≤ 2 * degreeExcess X w := by
  obtain ⟨Y, hY, hY3, hα, -, hβ⟩ := hX.exists_vertexFigure_labels h4 hw
  have h := hY.twoFaceExcess_eq_of_finrank_eq_three hY3
  have h0 := hY.twoFaceExcess_nonneg
  linarith

/-! ### Edges against a facet -/

/-- An edge `K` of `X` has two distinct vertex endpoints `a`, `b`. It lies in a face `R` iff both
endpoints do, and it is disjoint from `R` iff neither does, as `R` is an extreme subset. -/
private theorem exists_endpoints_edge (hX : PolytopeSet X) (R : Face X) {K : Face X}
    (hK : K.rank = 2) :
    ∃ a b : E, a ≠ b ∧ (K : Set E) = segment ℝ a b ∧
      ((K : Set E) ⊆ R ↔ a ∈ (R : Set E) ∧ b ∈ (R : Set E)) ∧
      (Disjoint (K : Set E) R ↔ a ∉ (R : Set E) ∧ b ∉ (R : Set E)) := by
  obtain ⟨a, ha, b, hb, hab, hKab⟩ := (Face.rank_eq_two_iff hX K).1 hK
  refine ⟨a, b, hab, hKab, ?_, ?_⟩
  · rw [hKab]
    exact ⟨fun h ↦ ⟨h (left_mem_segment ℝ a b), h (right_mem_segment ℝ a b)⟩,
      fun h ↦ R.isFaceOf.convex.segment_subset h.1 h.2⟩
  · rw [hKab]
    refine ⟨fun h ↦ ⟨fun haR ↦ ?_, fun hbR ↦ ?_⟩, fun h ↦ ?_⟩
    · exact Set.disjoint_left.1 h (left_mem_segment ℝ a b) haR
    · exact Set.disjoint_left.1 h (right_mem_segment ℝ a b) hbR
    · rw [Set.disjoint_left]
      intro p hp hpR
      rw [← insert_endpoints_openSegment] at hp
      rcases hp with rfl | rfl | hp
      · exact h.1 hpR
      · exact h.2 hpR
      · exact h.1 (R.isFaceOf.isExtreme.left_mem_of_mem_openSegment ha.1 hb.1 hpR hp)

/-- A finite sum over a subtype as a sum with an indicator. -/
private theorem finsum_subtype_eq_sum_ite {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] (f : α → ℤ) :
    ∑ᶠ a : Subtype p, f a = ∑ a, if p a then f a else 0 := by
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter,
    Finset.subtype_univ]

open scoped Classical in
/-- The extreme points of a face `K`, summed, as a sum over the vertices of `X` lying in `K`. -/
private theorem finsum_extremePoints_face (hX : PolytopeSet X) (K : Face X) (g : E → ℤ) :
    ∑ᶠ x ∈ extremePoints ℝ (K : Set E), g x =
      ∑ x ∈ hX.extremePoints_finite.toFinset, if x ∈ (K : Set E) then g x else 0 := by
  have hK : extremePoints ℝ (K : Set E) =
      ↑(hX.extremePoints_finite.toFinset.filter fun x ↦ x ∈ (K : Set E)) := by
    have h : extremePoints ℝ (K : Set E) = (K : Set E) ∩ extremePoints ℝ X :=
      K.isFaceOf.extremePoints_eq
    rw [h]
    ext x
    simp [and_comm]
  rw [hK, finsum_mem_coe_finset, Finset.sum_filter]

/-- The weight of the edge `K` at its endpoint `w` in the double count: `2` or `-1` at an endpoint
in `R`, according as `K ⊆ R` or not, and `1` at an endpoint outside `R`. -/
private noncomputable def edgeWeight (R : Set E) (w : E) (K : Set E) : ℤ :=
  open scoped Classical in if w ∈ R then (if K ⊆ R then 2 else -1) else 1

/-- The double count of the weighted edge defects: the weights add up to `4`, `2`, `0` on the edges
in `R`, disjoint from `R`, and crossing `R`. -/
private theorem sum_vertices_edgeDefect_mul_edgeWeight (hX : PolytopeSet X) (R : Face X) :
    ∑ w ∈ hX.extremePoints_finite.toFinset,
        ∑ᶠ K : {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)},
          edgeDefect X (K.val : Set E) * edgeWeight R w K.val =
      4 * ∑ᶠ K : {K : Face X // K.rank = 2 ∧ (K : Set E) ⊆ R}, edgeDefect X (K.val : Set E) +
        2 * ∑ᶠ K : {K : Face X // K.rank = 2 ∧ Disjoint (K : Set E) R},
          edgeDefect X (K.val : Set E) := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite (Face X)
  set V := hX.extremePoints_finite.toFinset with hV
  rw [Finset.sum_congr rfl fun w _ ↦
    finsum_subtype_eq_sum_ite (fun K : Face X ↦ K.rank = 2 ∧ w ∈ (K : Set E))
      fun K ↦ edgeDefect X (K : Set E) * edgeWeight R w K,
    finsum_subtype_eq_sum_ite (fun K : Face X ↦ K.rank = 2 ∧ (K : Set E) ⊆ R)
      fun K ↦ edgeDefect X (K : Set E),
    finsum_subtype_eq_sum_ite (fun K : Face X ↦ K.rank = 2 ∧ Disjoint (K : Set E) R)
      fun K ↦ edgeDefect X (K : Set E),
    Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  by_cases hK : K.rank = 2
  · obtain ⟨a, b, hab, hKab, hKR, hKD⟩ := exists_endpoints_edge hX R hK
    have hsum : ∑ x ∈ V, (if x ∈ (K : Set E) then edgeDefect X (K : Set E) *
        edgeWeight R x K else 0) =
          edgeDefect X (K : Set E) * edgeWeight R a K + edgeDefect X (K : Set E) * edgeWeight R
            b K := by
      rw [← hX.finsum_extremePoints_face K (fun x ↦ edgeDefect X (K : Set E) * edgeWeight R x K),
        hKab, extremePoints_segment, finsum_mem_pair hab]
    simp only [hK, true_and]
    rw [hsum, hKR, hKD]
    by_cases ha : a ∈ (R : Set E) <;> by_cases hb : b ∈ (R : Set E) <;>
      simp [edgeWeight, ha, hb, hKR] <;> ring
  · simp [hK]

/-! ### The degrees in a facet -/

/-- The edges of a face `R` of `P` through `w` are the edges of `P` through `w` inside `R`. -/
private theorem natCard_edges_mem_face {P : Set E} (R : Face P) (w : E) :
    Nat.card {K : Face (R : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} =
      Nat.card {K : Face P // K.rank = 2 ∧ w ∈ (K : Set E) ∧ (K : Set E) ⊆ R} := by
  refine Nat.card_congr (Equiv.ofBijective
    (fun K ↦ ⟨R.ofFace K.val, by simpa using K.property.1, by simpa using K.property.2,
      K.val.isFaceOf.isExtreme.subset⟩) ⟨?_, ?_⟩)
  · exact fun K L h ↦ Subtype.ext (Face.ofFace_injective R (congrArg Subtype.val h))
  · rintro ⟨K, hK, hwK, hKR⟩
    obtain ⟨K', hK'⟩ := Face.exists_ofFace_eq R K hKR
    exact ⟨⟨K', by simpa [← hK'] using hK, by simpa [← hK'] using hwK⟩, Subtype.ext hK'⟩

open scoped Classical in
/-- `∑_{w ∈ V(R)} (deg_R w - 3) = ε_R` for a facet `R` of a four-polytope: the degrees in the
three-polytope `R` sum to `2 f₁(R)` and `2 (f₂(R) - 4) - (f₀(R) - 4) = 2 f₁(R) - 3 f₀(R)`. -/
private theorem sum_degree_sub_three_face (hX : PolytopeSet X) {R : Face X} (hR : R.rank = 4) :
    ∑ w ∈ hX.extremePoints_finite.toFinset, (if w ∈ (R : Set E) then
        ((Nat.card {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E) ∧ (K : Set E) ⊆ R} : ℤ) - 3)
        else 0) =
      2 * ((Nat.card {G : Face (R : Set E) // G.rank = 3} : ℤ) - 4) -
        (((extremePoints ℝ (R : Set E)).ncard : ℤ) - 4) := by
  classical
  have hRP : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have h3 : finrank ℝ (vectorSpan ℝ (R : Set E)) = 3 :=
    R.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hR
  have e := hRP.ridgeMoment_eq_of_finrank_eq_three h3
  have hs := hRP.sum_natCard_edges_mem
  rw [e, ← hX.finsum_extremePoints_face R, finsum_mem_eq_finite_toFinset_sum _
    hRP.extremePoints_finite]
  have h : ∀ x : E, ((Nat.card {K : Face X // K.rank = 2 ∧ x ∈ (K : Set E) ∧ (K : Set E) ⊆ R} : ℤ)
      - 3) = (Nat.card {K : Face (R : Set E) // K.rank = 2 ∧ x ∈ (K : Set E)} : ℤ) - 3 :=
    fun x ↦ by rw [natCard_edges_mem_face]
  rw [Finset.sum_congr rfl fun x _ ↦ h x, Finset.sum_sub_distrib, Finset.sum_const,
    ← Set.ncard_eq_toFinset_card _ hRP.extremePoints_finite]
  have hs' : ∑ x ∈ hRP.extremePoints_finite.toFinset,
      (Nat.card {K : Face (R : Set E) // K.rank = 2 ∧ x ∈ (K : Set E)} : ℤ) =
        2 * Nat.card {K : Face (R : Set E) // K.rank = 2} := by exact_mod_cast hs
  rw [hs']
  simp
  ring

/-! ### The exact relative slack -/

open scoped Classical in
/-- At a vertex `w` of `X`, the identity behind (d): `α_w + β_w - 3 c_{wR}` (with `c_{wR}` only at
vertices of `R`) is `3 η_{wR}` (inside `R`) or `2 α_w - β_w` (outside `R`), plus the weighted
defects of the edges at `w`. -/
private theorem vertex_identity (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    {R : Face X} (hR : R.rank = 4) {w : E} (hw : w ∈ extremePoints ℝ X) :
    degreeExcess X w + facetExcess X w -
        3 * (if w ∈ (R : Set E) then
          ((Nat.card {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E) ∧ (K : Set E) ⊆ R} : ℤ) - 3)
          else 0) =
      3 * (if w ∈ (R : Set E) then exteriorCycleRank X R w else 0) +
        (if w ∈ (R : Set E) then 0 else 2 * degreeExcess X w - facetExcess X w) +
        ∑ᶠ K : {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)},
          edgeDefect X (K.val : Set E) * edgeWeight R w K.val := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite (Face X)
  have hcorner := hX.two_mul_facetExcess_sub_degreeExcess h4 hw
  rw [finsum_subtype_eq_sum_ite (fun K : Face X ↦ K.rank = 2 ∧ w ∈ (K : Set E))
    fun K ↦ edgeDefect X (K : Set E)] at hcorner
  rw [finsum_subtype_eq_sum_ite (fun K : Face X ↦ K.rank = 2 ∧ w ∈ (K : Set E))
    fun K ↦ edgeDefect X (K : Set E) * edgeWeight R w K]
  by_cases hwR : w ∈ (R : Set E)
  · have hwR' : w ∈ extremePoints ℝ (R : Set E) := by
      have h : extremePoints ℝ (R : Set E) = (R : Set E) ∩ extremePoints ℝ X :=
        R.isFaceOf.extremePoints_eq
      rw [h]
      exact ⟨hwR, hw⟩
    have hbal := hX.facetExcess_eq_add_exteriorCycleRank h4 hR hwR'
    rw [finsum_subtype_eq_sum_ite
      (fun K : Face X ↦ K.rank = 2 ∧ w ∈ (K : Set E) ∧ (K : Set E) ⊆ R)
      fun K ↦ edgeDefect X (K : Set E)] at hbal
    have hD : ∑ K : Face X, (if K.rank = 2 ∧ w ∈ (K : Set E) then
        edgeDefect X (K : Set E) * edgeWeight R w K else 0) =
        3 * ∑ K : Face X, (if K.rank = 2 ∧ w ∈ (K : Set E) ∧ (K : Set E) ⊆ R then
          edgeDefect X (K : Set E) else 0) -
        ∑ K : Face X, (if K.rank = 2 ∧ w ∈ (K : Set E) then edgeDefect X (K : Set E) else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      unfold edgeWeight
      split_ifs <;> first | ring1 | (exfalso; tauto)
    rw [hD]
    simp only [hwR, ↓reduceIte]
    linarith
  · simp only [hwR, ↓reduceIte, edgeWeight]
    have : ∀ K : Face X, (if K.rank = 2 ∧ w ∈ (K : Set E) then
        edgeDefect X (K : Set E) * (1 : ℤ) else 0) =
        if K.rank = 2 ∧ w ∈ (K : Set E) then edgeDefect X (K : Set E) else 0 := fun K ↦ by
      split_ifs <;> simp
    simp only [this]
    linarith

/-- **Part (d)**: the exact relative slack. Sum the
vertex identity over the vertices of `X`: `∑ (α_w + β_w) = 3 u + z`, `∑_{w ∈ R} c_{wR} = ε_R`, and
the weighted edge defects add up to `4 z_in + 2 z_out`. -/
theorem relative_ridge_slack_eq (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {R : Face X} (hR : R.rank = 4) :
    3 * charge X + flagDefect X -
        3 * (2 * ((Nat.card {G : Face (R : Set E) // G.rank = 3} : ℤ) - 4) -
          (((extremePoints ℝ (R : Set E)).ncard : ℤ) - 4)) =
      4 * ∑ᶠ K : {K : Face X // K.rank = 2 ∧ (K : Set E) ⊆ R}, edgeDefect X (K.val : Set E) +
        2 * ∑ᶠ K : {K : Face X // K.rank = 2 ∧ Disjoint (K : Set E) R},
          edgeDefect X (K.val : Set E) +
        ∑ᶠ w ∈ extremePoints ℝ X \ (R : Set E), (2 * degreeExcess X w - facetExcess X w) +
        3 * ∑ᶠ w ∈ extremePoints ℝ (R : Set E), exteriorCycleRank X R w := by
  classical
  set V := hX.extremePoints_finite.toFinset with hV
  have hε := sum_degree_sub_three_face hX hR
  have hDC := sum_vertices_edgeDefect_mul_edgeWeight hX R
  have hα := hX.sum_degreeExcess h4
  have hβ := hX.sum_facetExcess h4
  have hpt := fun w (hw : w ∈ V) ↦
    vertex_identity hX h4 hR (hX.extremePoints_finite.mem_toFinset.1 hw)
  have hsum := Finset.sum_congr rfl hpt
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hdiff : ∑ᶠ w ∈ extremePoints ℝ X \ (R : Set E), (2 * degreeExcess X w - facetExcess X w) =
      ∑ w ∈ V, if w ∈ (R : Set E) then 0 else (2 * degreeExcess X w - facetExcess X w) := by
    have h : extremePoints ℝ X \ (R : Set E) = ↑(V.filter fun x ↦ x ∉ (R : Set E)) := by
      ext x
      simp [hV]
    rw [h, finsum_mem_coe_finset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp_all
  have hη := hX.finsum_extremePoints_face R (fun w ↦ exteriorCycleRank X R w)
  rw [hdiff, hη]
  linarith

/-- The defect of an edge (a face of rank `2`) of a four-polytope is nonnegative. -/
private theorem edgeDefect_nonneg_of_rank_eq_two (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {K : Face X} (hK : K.rank = 2) :
    0 ≤ edgeDefect X (K : Set E) := by
  obtain ⟨a, ha, b, -, -, hKab⟩ := (Face.rank_eq_two_iff hX K).1 hK
  rw [hKab]
  exact hX.edgeDefect_nonneg h4 ha ⟨K, hK, hKab⟩

/-- **Part (f)**: the relative ridge bound `3 ε_R ≤ 3 u + z`.
Every term on the right of (d) is nonnegative: `δ_K ≥ 0`, `2 α_w - β_w ≥ 0`
(clause (e)) and `η_{wR} ≥ 0`. -/
theorem three_mul_ridgeMoment_le (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {R : Face X} (hR : R.rank = 4) :
    3 * (2 * ((Nat.card {G : Face (R : Set E) // G.rank = 3} : ℤ) - 4) -
        (((extremePoints ℝ (R : Set E)).ncard : ℤ) - 4)) ≤
      3 * charge X + flagDefect X := by
  have h := hX.relative_ridge_slack_eq h4 hR
  have h1 : 0 ≤ ∑ᶠ K : {K : Face X // K.rank = 2 ∧ (K : Set E) ⊆ R},
      edgeDefect X (K.val : Set E) :=
    finsum_nonneg fun K ↦ edgeDefect_nonneg_of_rank_eq_two hX h4 K.property.1
  have h2 : 0 ≤ ∑ᶠ K : {K : Face X // K.rank = 2 ∧ Disjoint (K : Set E) R},
      edgeDefect X (K.val : Set E) :=
    finsum_nonneg fun K ↦ edgeDefect_nonneg_of_rank_eq_two hX h4 K.property.1
  have h3 : 0 ≤ ∑ᶠ w ∈ extremePoints ℝ X \ (R : Set E),
      (2 * degreeExcess X w - facetExcess X w) := by
    rw [finsum_mem_def]
    exact finsum_nonneg fun w ↦ Set.indicator_nonneg (fun w hw ↦ by
      have := hX.facetExcess_le_two_mul_degreeExcess h4 hw.1
      linarith) w
  have h4' : 0 ≤ ∑ᶠ w ∈ extremePoints ℝ (R : Set E), exteriorCycleRank X R w := by
    rw [finsum_mem_def]
    exact finsum_nonneg fun w ↦ Set.indicator_nonneg
      (fun w hw ↦ hX.exteriorCycleRank_nonneg hw) w
  linarith

/-! ### Ridge-moment bounds -/

/-- The ridge-moment lower bound of the selected ridge price theorem (d). -/
theorem max_le_finsum_max_ridgeMoment (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    max (3 * charge X - flagDefect X) (2 * (charge X + vertexSurplus X - facetSurplus X)) ≤
      ∑ᶠ T : {T : Face X // T.rank = 4},
        max (2 * ((Nat.card {K : Face ((T : Face X) : Set E) // K.rank = 3} : ℤ) - 4) -
              (((extremePoints ℝ ((T : Face X) : Set E)).ncard : ℤ) - 4))
          ((Nat.card {K : Face ((T : Face X) : Set E) // K.rank = 3} : ℤ) - 4) := by
  have := hX.finite_face
  have h6 := hX.finsum_ridgeMoment_ridges h4
  have h5 := hX.finsum_natCard_rank_three_ridges h4
  refine max_le ?_ ?_
  · rw [← h6]
    exact finsum_le_finsum (Set.toFinite _) (Set.toFinite _) fun T ↦ le_max_left _ _
  · have : 2 * (charge X + vertexSurplus X - facetSurplus X) =
        ∑ᶠ T : {T : Face X // T.rank = 4},
          ((Nat.card {K : Face ((T : Face X) : Set E) // K.rank = 3} : ℤ) - 4) := by
      rw [h5]; ring
    rw [this]
    exact finsum_le_finsum (Set.toFinite _) (Set.toFinite _) fun T ↦ le_max_right _ _

/-- A ridge `T` of a facet `F` (both faces of `X`): the relative bound in `F`, and
`f₀(T) + 1 ≤ f₀(F)`. -/
private theorem ridge_bounds (hX : PolytopeSet X) {F T : Face X} (hF : F.rank = 5)
    (hT : T.rank = 4) (hTF : T ≤ F) :
    3 * (2 * ((Nat.card {K : Face (T : Set E) // K.rank = 3} : ℤ) - 4) -
        (((extremePoints ℝ (T : Set E)).ncard : ℤ) - 4)) ≤
      3 * charge (F : Set E) + flagDefect (F : Set E) ∧
    ((extremePoints ℝ (T : Set E)).ncard : ℤ) + 1 ≤ (extremePoints ℝ (F : Set E)).ncard := by
  have hFP : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF
  set T' : Face (F : Set E) := ⟨T, IsFaceOf.of_subset T.isFaceOf F.isFaceOf hTF⟩ with hT'def
  have hT' : T'.rank = 4 := by rw [← hT]; exact Face.rank_eq_of_coe_eq rfl
  have h1 := hFP.three_mul_ridgeMoment_le h4 hT'
  have hlt : T < F := lt_of_le_of_ne hTF fun h ↦ by
    have : T.rank = F.rank := by rw [h]
    omega
  have h2 := Set.ncard_lt_ncard (Face.extremePoints_ssubset_of_lt hX hlt)
    (F.isFaceOf.polytopeSet hX).extremePoints_finite
  exact ⟨h1, by omega⟩

/-- **Part (b)**: `max (ε_T, b_T) ≤ min (C_F, C_G)` for a ridge `T` of two
facets `F`, `G`. -/
theorem max_ridgeMoment_le_min_capacity (hX : PolytopeSet X) {F G T : Face X}
    (hF : F.rank = 5) (hG : G.rank = 5) (hT : T.rank = 4) (hTF : T ≤ F) (hTG : T ≤ G) :
    max (2 * ((Nat.card {K : Face (T : Set E) // K.rank = 3} : ℤ) - 4) -
          (((extremePoints ℝ (T : Set E)).ncard : ℤ) - 4))
        ((Nat.card {K : Face (T : Set E) // K.rank = 3} : ℤ) - 4) ≤
      min (max (charge (F : Set E) + flagDefect (F : Set E) / 3) (vertexSurplus (F : Set E) - 1))
        (max (charge (G : Set E) + flagDefect (G : Set E) / 3)
          (vertexSurplus (G : Set E) - 1)) := by
  obtain ⟨hεF, hvF⟩ := ridge_bounds hX hF hT hTF
  obtain ⟨hεG, hvG⟩ := ridge_bounds hX hG hT hTG
  simp only [vertexSurplus]
  rcases lt_or_ge (Nat.card {K : Face (T : Set E) // K.rank = 3} : ℤ)
    ((extremePoints ℝ (T : Set E)).ncard : ℤ) with hb | hb
  · -- `f₂(T) < f₀(T)`: `b_T ≤ f₀(T) - 5 ≤ v - 1` at both facets
    refine le_min (max_le ?_ ?_) (max_le ?_ ?_)
    all_goals first
      | exact le_max_of_le_left (by omega)
      | exact le_max_of_le_right (by omega)
  · -- `f₀(T) ≤ f₂(T)`: `b_T ≤ ε_T`
    refine le_min (max_le ?_ ?_) (max_le ?_ ?_)
    all_goals exact le_max_of_le_left (by omega)

end PolytopeSet

end KalaiD5
