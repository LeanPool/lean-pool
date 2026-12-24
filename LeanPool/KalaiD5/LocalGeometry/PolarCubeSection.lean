/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.Polar
public import LeanPool.KalaiD5.LocalGeometry.CubeSection

/-!
# Antipodal representatives and the polar as a cube section

A *choice of antipodal representatives* of a centred centrally symmetric polytope `Q` is a family
`v : ι → E` picking exactly one point of each pair `{x, -x}` of vertices (`IsAntipodalReps`): `v` is
injective, `V(Q) = range v ∪ -range v`, and the two ranges are disjoint. The index type `ι` is
abstract (F002 §2.2), so `q = |ι|`; it is finite as soon as `Q` is a polytope
(`IsAntipodalReps.finite`). Representatives exist (`CentralAt.exists_isAntipodalReps`): this is
proved by keeping, of each pair `{x, -x}`, the point that comes first in a well-order of `E`.

For such `v`:
* (a) `Q° = {φ | |φ (v i)| ≤ 1 for all i}` (`IsAntipodalReps.polar_eq`);
* (b) `ev_v` maps `Q°` onto the cube section `L_v ∩ C_q` (`IsAntipodalReps.image_evalMap_polar`),
  and is injective when `Q` is full-dimensional (`IsAntipodalReps.evalMap_injective`);
* (c) for `φ ∈ Q°`, the level set `{x ∈ Q | φ x = 1}` is the convex hull of the points
  `φ (v i) • v i` with `|φ (v i)| = 1` (`IsAntipodalReps.level_eq_convexHull`), and `s • v i`
  (`s = ±1`) lies in it iff `φ (v i) = s` (`IsAntipodalReps.smul_mem_level_iff`).

Declarations assume only what they use: no finiteness of `ι` and no finite dimension is needed.
Everything here is general: no reference to the dimension-five ambient space.
-/

@[expose] public section

open Set Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}

/-- A *choice of antipodal representatives* of `Q`: an injective
family `v : ι → E` such that the vertices of `Q` are `±v i` and no `v i` is the negative of a
`v j`. For a centred centrally symmetric polytope, such a family picks exactly one point of each
antipodal pair of vertices; it exists by `CentralAt.exists_isAntipodalReps`. -/
structure IsAntipodalReps (Q : Set E) (v : ι → E) : Prop where
  /-- Distinct indices give distinct representatives. -/
  injective : Function.Injective v
  /-- The vertices of `Q` are exactly the points `±v i`. -/
  extremePoints_eq : Set.extremePoints ℝ Q = Set.range v ∪ -Set.range v
  /-- No representative is the negative of a representative. -/
  disjoint : Disjoint (Set.range v) (-Set.range v)

/-- A centred centrally symmetric polytope `Q ≠ {0}` has a finite
set of antipodal representatives. Of each pair `{x, -x}` of vertices we keep the point that comes
first in a well-order of `E`. -/
theorem CentralAt.exists_isAntipodalReps {Q : Set E} (hQ : PolytopeSet Q) (hc : CentralAt 0 Q)
    (h0 : Q ≠ {0}) : ∃ S : Set E, S.Finite ∧ IsAntipodalReps Q ((↑) : S → E) := by
  have hneg : ∀ x ∈ Set.extremePoints ℝ Q, -x ∈ Set.extremePoints ℝ Q := fun x hx ↦ by
    rw [← hc.neg_extremePoints]; simpa using hx
  have hne : ∀ x ∈ Set.extremePoints ℝ Q, x ≠ -x := fun x hx h ↦ by
    have h2 : (2 : ℝ) • x = 0 := by
      rw [two_smul]; nth_rw 2 [h]; exact add_neg_cancel x
    exact hc.zero_notMem_extremePoints h0 ((smul_eq_zero.1 h2).resolve_left two_ne_zero ▸ hx)
  let r : E → E → Prop := WellOrderingRel
  refine ⟨{x ∈ Set.extremePoints ℝ Q | r x (-x)}, hQ.extremePoints_finite.subset fun x hx ↦ hx.1,
    Subtype.coe_injective, ?_, ?_⟩
  · rw [Subtype.range_coe]
    refine Subset.antisymm (fun x hx ↦ ?_) ?_
    · rcases trichotomous_of r x (-x) with h | h | h
      · exact Or.inl ⟨hx, h⟩
      · exact absurd h (hne x hx)
      · exact Or.inr ⟨hneg x hx, by rwa [neg_neg]⟩
    · rintro x (hx | hx)
      · exact hx.1
      · simpa using hneg _ hx.1
  · rw [Subtype.range_coe, Set.disjoint_left]
    rintro x ⟨-, hx⟩ ⟨-, hx'⟩
    rw [neg_neg] at hx'
    exact asymm hx hx'

namespace IsAntipodalReps

variable {Q : Set E} {v : ι → E}

/-- Every representative lies in `Q`. -/
theorem mem (h : IsAntipodalReps Q v) (i : ι) : v i ∈ Q :=
  extremePoints_subset (by rw [h.extremePoints_eq]; exact Or.inl (mem_range_self i))

/-- The negative of every representative lies in `Q`. -/
theorem neg_mem (h : IsAntipodalReps Q v) (i : ι) : -v i ∈ Q :=
  extremePoints_subset (by rw [h.extremePoints_eq]; exact Or.inr ⟨i, (neg_neg _).symm⟩)

/-- Each `s • v i` with `s = ±1` lies in `Q`. -/
theorem smul_mem (h : IsAntipodalReps Q v) {s : ℝ} (hs : s = 1 ∨ s = -1) (i : ι) : s • v i ∈ Q := by
  rcases hs with rfl | rfl
  · simpa using h.mem i
  · simpa using h.neg_mem i

/-- No representative is `0`. -/
theorem ne_zero (h : IsAntipodalReps Q v) (i : ι) : v i ≠ 0 := fun h0 ↦
  Set.disjoint_left.1 h.disjoint (mem_range_self i) ⟨i, by simp [h0]⟩

/-- The index type of representatives of a polytope is finite. -/
theorem finite (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q) : Finite ι :=
  (Set.finite_range_iff h.injective).1 <|
    hQ.extremePoints_finite.subset (h.extremePoints_eq ▸ subset_union_left)

/-- A polytope is the convex hull of `±v i`. -/
theorem convexHull_eq (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q) :
    Q = convexHull ℝ (Set.range v ∪ -Set.range v) := by
  rw [← h.extremePoints_eq, hQ.convexHull_extremePoints]

/-- The representatives of a full-dimensional polytope span. -/
theorem span_eq_top (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q) (hfull : FullDim Q) :
    Submodule.span ℝ (Set.range v) = ⊤ := by
  have hle : vectorSpan ℝ (Set.extremePoints ℝ Q) ≤ Submodule.span ℝ (Set.extremePoints ℝ Q) := by
    rw [vectorSpan_def]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
  rw [hQ.vectorSpan_extremePoints_eq_top hfull, h.extremePoints_eq, Submodule.span_union,
    Submodule.span_neg, sup_idem] at hle
  exact eq_top_iff.2 hle

/-- Part (a): `Q° = {φ | |φ (v i)| ≤ 1 for all i}`. -/
theorem polar_eq (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q) :
    polar Q = {φ : Module.Dual ℝ E | ∀ i, |φ (v i)| ≤ 1} := by
  rw [hQ.polar_eq, h.extremePoints_eq]
  ext φ
  simp only [polar, mem_union, mem_range, mem_neg, mem_ofPred_eq]
  refine ⟨fun hφ i ↦ abs_le.2 ⟨?_, hφ _ (Or.inl ⟨i, rfl⟩)⟩, fun hφ x hx ↦ ?_⟩
  · have := hφ (-v i) (Or.inr ⟨i, by rw [neg_neg]⟩)
    rw [map_neg] at this
    linarith
  · rcases hx with ⟨i, rfl⟩ | ⟨i, hi⟩
    · exact (le_abs_self _).trans (hφ i)
    · rw [← neg_neg x, ← hi, map_neg]
      exact (neg_le_abs _).trans (hφ i)

/-- Part (b): `ev_v` maps the polar `Q°` onto the cube section `L_v ∩ C_q`.
Together with `IsAntipodalReps.evalMap_injective` (from `CubeSection.evalMap_injective` and
`span_eq_top`, for full-dimensional `Q`) and `L_v = range ev_v` (`CubeSection.rowSpace`), this says
that `ev_v` is a linear isomorphism `E^* ≃ L_v` mapping `Q°` onto `L_v ∩ C_q`. -/
theorem image_evalMap_polar (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q) :
    CubeSection.evalMap v '' polar Q = cubeSection v := by
  rw [h.polar_eq hQ]
  ext z
  simp only [cubeSection, mem_image, mem_ofPred_eq, mem_inter_iff, SetLike.mem_coe,
    CubeSection.mem_rowSpace, mem_Icc]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨⟨φ, rfl⟩, fun i ↦ (abs_le.1 (hφ i)).1, fun i ↦ (abs_le.1 (hφ i)).2⟩
  · rintro ⟨⟨φ, rfl⟩, hlo, hhi⟩
    exact ⟨φ, fun i ↦ abs_le.2 ⟨hlo i, hhi i⟩, rfl⟩

/-- Part (b): for a full-dimensional polytope, `ev_v` is injective. -/
theorem evalMap_injective (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q) (hfull : FullDim Q) :
    Function.Injective (CubeSection.evalMap v) :=
  CubeSection.evalMap_injective (h.span_eq_top hQ hfull)

/-- The vertices of `Q` where `φ` equals `1` are the points `φ (v i) • v i` with `|φ (v i)| = 1`. -/
private theorem setOf_extremePoints_eq_one (h : IsAntipodalReps Q v) (φ : Module.Dual ℝ E) :
    {w ∈ Set.extremePoints ℝ Q | φ w = 1} =
      {x | ∃ i, |φ (v i)| = 1 ∧ x = φ (v i) • v i} := by
  rw [h.extremePoints_eq]
  ext x
  simp only [mem_union, mem_range, mem_neg, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨i, rfl⟩ | ⟨i, hi⟩, hx⟩
    · exact ⟨i, by rw [hx, abs_one], by rw [hx, one_smul]⟩
    · rw [← neg_neg x, ← hi, map_neg, neg_eq_iff_eq_neg] at hx
      refine ⟨i, by rw [hx, abs_neg, abs_one], ?_⟩
      rw [hx, neg_one_smul, hi, neg_neg]
  · rintro ⟨i, hi, rfl⟩
    rcases abs_eq (zero_le_one' ℝ) |>.1 hi with h1 | h1
    · exact ⟨Or.inl ⟨i, by rw [h1, one_smul]⟩, by rw [map_smul, h1, smul_eq_mul, one_mul]⟩
    · refine ⟨Or.inr ⟨i, by rw [h1, neg_one_smul, neg_neg]⟩, ?_⟩
      rw [map_smul, h1, smul_eq_mul]
      norm_num

/-- Part (c): for `φ ∈ Q°`, the face `{x ∈ Q | φ x = 1}` is the convex hull of
the points `z_i v_i` with `|z_i| = 1`, where `z = ev_v φ`. -/
theorem level_eq_convexHull (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q)
    {φ : Module.Dual ℝ E} (hφ : φ ∈ polar Q) :
    {x ∈ Q | φ x = 1} = convexHull ℝ {x | ∃ i, |φ (v i)| = 1 ∧ x = φ (v i) • v i} := by
  rw [← h.setOf_extremePoints_eq_one φ]
  refine Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ⟨?_, ?_⟩
  · -- The level set contains `x`, so it is the face where `φ` is maximal.
    obtain ⟨hxQ, hx1⟩ := hx
    have hmax : x ∈ {y ∈ Q | ∀ z ∈ Q, φ z ≤ φ y} := ⟨hxQ, fun z hz ↦ hx1 ▸ hφ z hz⟩
    rw [hQ.argmax_eq_convexHull] at hmax
    have hsub : {w ∈ Set.extremePoints ℝ Q | ∀ y ∈ Q, φ y ≤ φ w} ⊆
        {w ∈ Set.extremePoints ℝ Q | φ w = 1} := fun w hw ↦
      ⟨hw.1, le_antisymm (hφ w (extremePoints_subset hw.1)) (hx1 ▸ hw.2 x hxQ)⟩
    exact convexHull_mono hsub hmax
  · rw [hQ.convexHull_extremePoints.symm]
    exact convexHull_mono (s := {w ∈ Set.extremePoints ℝ Q | φ w = 1}) (fun _ hw ↦ hw.1) hx
  · exact convexHull_min (s := {w ∈ Set.extremePoints ℝ Q | φ w = 1}) (fun _ hw ↦ hw.2)
      (convex_hyperplane φ.isLinear 1) hx

/-- Part (c): for `s = ±1`, `s • v i` lies in `{x ∈ Q | φ x = 1}` iff
`φ (v i) = s`. Neither `φ ∈ Q°` nor `PolytopeSet Q` is needed. -/
theorem smul_mem_level_iff (h : IsAntipodalReps Q v) (φ : Module.Dual ℝ E) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (i : ι) : s • v i ∈ {x ∈ Q | φ x = 1} ↔ φ (v i) = s := by
  simp only [mem_ofPred_eq, h.smul_mem hs i, true_and, map_smul, smul_eq_mul]
  rcases hs with rfl | rfl
  · simp
  · constructor <;> intro h1 <;> linarith

end IsAntipodalReps

end KalaiD5
