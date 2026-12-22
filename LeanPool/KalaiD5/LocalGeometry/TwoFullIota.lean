/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.Antipodes
public import LeanPool.KalaiD5.Counting.FlagTransport
public import LeanPool.KalaiD5.Geometry.Edge
public import LeanPool.KalaiD5.Geometry.SupportFunctionals
public import LeanPool.KalaiD5.Hanner.Segments
public import LeanPool.KalaiD5.Hanner.Structure
public import LeanPool.KalaiD5.Hanner.Summands
public import LeanPool.KalaiD5.LocalGeometry.CayleyStrictPairs
public import LeanPool.KalaiD5.LocalGeometry.DifferenceBody
public import LeanPool.KalaiD5.Rigidity.Whiteley

/-!
# Three antipodal pairs at an odd three-dimensional base

`R` and `T` are polytopes, `D_R = R - R`, `D_T = T - T`, `D = conv (D_R ∪ D_T)`,
`S = V(D) \ (D_R ∩ D_T)` and `ι` is the number of antipodal pairs `{z, -z}` with `z ∈ S`.

* `PolytopeSet.natCard_edges_eq_one_of_ncard_extremePoints_eq_two`: a
  polytope with two vertices is a segment, of dimension `1`, so it is its only edge.
* `CentralAt.two_mul_finrank_vectorSpan_le_ncard_extremePoints`: a polytope centred at `0` has at
  least `2 dim` vertices, by transport along the inclusion of its span.
* `three_le_ncard_image_pair_neg_of_odd_natCard_edges`: if `dim R = 3`,
  `f_0(T) = 2` and `f_1(R)` is odd, then `ι ≥ 3`. At most two vertices of `D` lie in `D_T`, so
  `|V(D)| = 2 ι + s` with `s ≤ 2`, and `|V(D)| ≥ 6`. If `ι ≤ 2` then `D = D_R` has six vertices,
  so `D_R` is a Hanner polytope (`CentralAt.hannerIn_of_ncard_extremePoints_eq`), `R` is centrally
  symmetric about some `c` (`PolytopeSet.exists_centralAt_of_hannerIn_sub_self`), and `f_1(R) =
  f_1(R - c)` is even (`CentralAt.even_natCard_rank`).

Everything holds in an arbitrary real vector space; nothing refers to dimension five.
-/

@[expose] public section

open Set Module
open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

local notation "f[" X ", " k "]" => Nat.card {K : Face X // Face.rank K = k}

/-! ### The segment count -/

/-- A polytope with two vertices is a segment, and it is its only
face of rank `2` (dimension `1`). -/
theorem PolytopeSet.natCard_edges_eq_one_of_ncard_extremePoints_eq_two {T : Set E}
    (hT : PolytopeSet T) (h2 : (extremePoints ℝ T).ncard = 2) : f[T, 2] = 1 := by
  obtain ⟨t₁, t₂, ht, hV⟩ := ncard_eq_two.1 h2
  have hseg : T = segment ℝ t₁ t₂ := by
    rw [← hT.convexHull_extremePoints, hV, convexHull_pair]
  have hne : T.Nonempty := ⟨t₁, hseg ▸ left_mem_segment ℝ t₁ t₂⟩
  have hrank : (⟨T, IsFaceOf.self hT.convex⟩ : Face T).rank = 2 :=
    (Face.rank_eq_two_iff_of_coe_eq_segment _ hseg).2 ht
  rw [Face.rank_eq_finrank_vectorSpan_add_one _ hne] at hrank
  change finrank ℝ (vectorSpan ℝ T) + 1 = 2 at hrank
  exact hT.natCard_rank_eq_finrank_add_one hne (d := 1) (by omega)

/-! ### Vertices of a difference body of a segment -/

/-- If `T` has two vertices, at most two extreme points of a set `D ⊇ T - T` lie in `T - T`:
they are extreme in `T - T = conv {0, e, -e}`, and `0` is not. -/
private theorem ncard_extremePoints_inter_sub_self_le_two {T D : Set E} (hT : PolytopeSet T)
    (hT2 : (extremePoints ℝ T).ncard = 2) (hTD : T - T ⊆ D) :
    (extremePoints ℝ D ∩ (T - T)).ncard ≤ 2 := by
  obtain ⟨t₁, t₂, ht, hV⟩ := ncard_eq_two.1 hT2
  have hmem : ∀ t ∈ ({t₁, t₂} : Set E), t ∈ T := fun t h ↦ (hV ▸ h : t ∈ extremePoints ℝ T).1
  have h₁ := hmem t₁ (mem_insert _ _)
  have h₂ := hmem t₂ (mem_insert_of_mem _ rfl)
  have hsub : extremePoints ℝ D ∩ (T - T) ⊆ {t₁ - t₂, t₂ - t₁} := by
    intro z hz
    have hz' : z ∈ extremePoints ℝ (T - T) :=
      inter_extremePoints_subset_extremePoints_of_subset hTD ⟨hz.2, hz.1⟩
    have hzV : z ∈ extremePoints ℝ T - extremePoints ℝ T := by
      have h := hz'
      rw [hT.sub_self_eq_convexHull] at h
      exact extremePoints_convexHull_subset h
    -- `0` is not extreme in `T - T`: it is the midpoint of `t₁ - t₂` and `t₂ - t₁`
    have h0 : (0 : E) ∉ extremePoints ℝ (T - T) := fun h ↦ by
      have hseg : (0 : E) ∈ openSegment ℝ (t₁ - t₂) (t₂ - t₁) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
          rw [← smul_add, sub_add_sub_cancel, sub_self, smul_zero]⟩
      have := (mem_extremePoints_iff_left.1 h).2 _ ⟨t₁, h₁, t₂, h₂, rfl⟩ _
        ⟨t₂, h₂, t₁, h₁, rfl⟩ hseg
      exact ht (sub_eq_zero.1 this)
    rw [hV] at hzV
    obtain ⟨a, ha, b, hb, rfl⟩ := hzV
    dsimp only at hz' ⊢
    have hab : a ≠ b := fun h ↦ h0 (by rwa [h, sub_self] at hz')
    simp only [mem_insert_iff, mem_singleton_iff] at ha hb ⊢
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    all_goals first | exact absurd rfl hab | exact Or.inl rfl | exact Or.inr rfl
  refine (ncard_le_ncard hsub (toFinite _)).trans ((ncard_insert_le _ _).trans ?_)
  rw [ncard_singleton]

/-! ### At least `2 dim` vertices -/

/-- A polytope `D` centred at `0` has at least `2 dim D` vertices: the
preimage of `D` under the inclusion of `W = vectorSpan ℝ D` is a full-dimensional polytope in `W`,
centred at `0`, with as many vertices as `D` (`CentralAt.two_mul_finrank_le_ncard_extremePoints`
in `W`). -/
theorem CentralAt.two_mul_finrank_vectorSpan_le_ncard_extremePoints [FiniteDimensional ℝ E]
    {D : Set E} (hD : PolytopeSet D) (hc : CentralAt 0 D) (h0 : (0 : E) ∈ D) :
    2 * finrank ℝ (vectorSpan ℝ D) ≤ (extremePoints ℝ D).ncard := by
  set W := vectorSpan ℝ D
  let j : W →ᵃ[ℝ] E := W.subtype.toAffineMap
  have hj : Function.Injective j := W.injective_subtype
  have hrange : D ⊆ range j := fun x hx ↦
    ⟨⟨x, by simpa using vsub_mem_vectorSpan ℝ hx h0⟩, rfl⟩
  have himage : j '' (j ⁻¹' D) = D := image_preimage_eq_of_subset hrange
  have hD' : PolytopeSet (j ⁻¹' D) := hD.preimage_of_injective j hj hrange
  have h0' : (0 : W) ∈ j ⁻¹' D := by simpa [j] using h0
  have hfull : FullDim (j ⁻¹' D) := by
    rw [FullDim, AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _
      ⟨0, h0'⟩]
    apply Submodule.map_injective_of_injective W.injective_subtype
    have h := AffineMap.map_vectorSpan j (s := j ⁻¹' D)
    rw [himage] at h
    rw [Submodule.map_subtype_top]
    exact h
  have hc' : CentralAt 0 (j ⁻¹' D) := fun x hx ↦ by
    simpa [AffineEquiv.pointReflection_apply, Equiv.pointReflection_apply, j] using
      hc.neg_mem hx
  have h := CentralAt.two_mul_finrank_le_ncard_extremePoints hD' hfull hc'
  rwa [← ncard_image_of_injective _ hj, ← extremePoints_image_of_injective j hj, himage] at h

/-! ### Three antipodal pairs -/

/-- Let `R, T` be polytopes with `dim R = 3`, `f_0(T) = 2` and `f_1(R)` odd,
`D = conv ((R - R) ∪ (T - T))` and `S = V(D) \ ((R - R) ∩ (T - T))`. Then `S` contains at least
three antipodal pairs `{z, -z}`. -/
theorem three_le_ncard_image_pair_neg_of_odd_natCard_edges [FiniteDimensional ℝ E]
    {R T : Set E} (hR : PolytopeSet R) (hT : PolytopeSet T)
    (hR3 : finrank ℝ (vectorSpan ℝ R) = 3) (hT2 : (extremePoints ℝ T).ncard = 2)
    (hodd : Odd f[R, 2]) :
    3 ≤ ((fun z : E ↦ ({z, -z} : Set E)) ''
      (extremePoints ℝ (convexHull ℝ ((R - R) ∪ (T - T))) \ ((R - R) ∩ (T - T)))).ncard := by
  classical
  have hDpoly : PolytopeSet (convexHull ℝ ((R - R) ∪ (T - T))) := by
    obtain ⟨SA, hSA⟩ := hR.sub hR
    obtain ⟨SB, hSB⟩ := hT.sub hT
    refine ⟨SA ∪ SB, ?_⟩
    rw [hSA, hSB, convexHull_convexHull_union_left, convexHull_convexHull_union_right,
      Finset.coe_union]
  -- nonemptiness: `0 ∈ (R - R) ∩ (T - T)`
  obtain ⟨r, hr⟩ : R.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, vectorSpan_empty, finrank_bot] at hR3
    exact absurd hR3 (by norm_num)
  obtain ⟨t, ht⟩ : T.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, extremePoints_empty, ncard_empty] at hT2
    exact absurd hT2 (by norm_num)
  set D := convexHull ℝ ((R - R) ∪ (T - T)) with hD
  set S := extremePoints ℝ D \ ((R - R) ∩ (T - T))
  have h0R : (0 : E) ∈ R - R := ⟨r, hr, r, hr, sub_self r⟩
  have h0T : (0 : E) ∈ T - T := ⟨t, ht, t, ht, sub_self t⟩
  have hRD : R - R ⊆ D := subset_union_left.trans (subset_convexHull ℝ _)
  have hTD : T - T ⊆ D := subset_union_right.trans (subset_convexHull ℝ _)
  -- `D` is centred at `0`
  have hcR := centralAt_zero_sub_self R
  have hcT := centralAt_zero_sub_self T
  have hcD : CentralAt 0 D := by
    have hneg : -D = D := by
      rw [hD, ← convexHull_neg, union_neg, hcR.neg_eq, hcT.neg_eq]
    intro x hx
    have : -x ∈ D := hneg ▸ neg_mem_neg.2 hx
    simpa [AffineEquiv.pointReflection_apply, Equiv.pointReflection_apply] using this
  have hVfin : (extremePoints ℝ D).Finite := hDpoly.extremePoints_finite
  -- (2) counting: `|V(D)| = 2 ι + s`, with `s ≤ 2`
  have hSpair := ncard_eq_two_mul_ncard_image_pair_neg (S := S) (hVfin.subset fun _ h ↦ h.1)
    (fun z hz ↦ ⟨hcD.neg_extremePoints ▸ neg_mem_neg.2 hz.1, fun h ↦ hz.2 (by
      simpa using And.intro (hcR.neg_mem h.1) (hcT.neg_mem h.2))⟩)
    (fun h ↦ h.2 ⟨h0R, h0T⟩)
  have hsplit : (extremePoints ℝ D ∩ ((R - R) ∩ (T - T))).ncard + S.ncard =
      (extremePoints ℝ D).ncard :=
    ncard_inter_add_ncard_sdiff_eq_ncard _ _ hVfin
  have hBA : (extremePoints ℝ D ∩ ((R - R) ∩ (T - T))).ncard ≤
      (extremePoints ℝ D ∩ (T - T)).ncard :=
    ncard_le_ncard (inter_subset_inter_right _ inter_subset_right) (hVfin.subset inter_subset_left)
  have hA := ncard_extremePoints_inter_sub_self_le_two hT hT2 hTD
  -- (3) `|V(D)| ≥ 6`
  have hsix : 6 ≤ (extremePoints ℝ D).ncard := by
    have h := CentralAt.two_mul_finrank_vectorSpan_le_ncard_extremePoints hDpoly hcD (hRD h0R)
    have hmono : finrank ℝ (vectorSpan ℝ (R - R)) ≤ finrank ℝ (vectorSpan ℝ D) :=
      Submodule.finrank_mono (vectorSpan_mono ℝ hRD)
    rw [vectorSpan_sub_self, hR3] at hmono
    omega
  -- (4) `ι ≤ 2` forces `D = D_R` with six vertices
  by_contra hlt
  set ι := ((fun z : E ↦ ({z, -z} : Set E)) '' S).ncard
  have hAB : extremePoints ℝ D ∩ ((R - R) ∩ (T - T)) = extremePoints ℝ D ∩ (T - T) :=
    eq_of_subset_of_ncard_le (inter_subset_inter_right _ inter_subset_right) (by omega)
      (hVfin.subset inter_subset_left)
  have hVR : extremePoints ℝ D ⊆ R - R := by
    intro x hx
    rcases extremePoints_convexHull_subset hx with h | h
    · exact h
    · exact ((hAB.symm ▸ ⟨hx, h⟩ : x ∈ extremePoints ℝ D ∩ ((R - R) ∩ (T - T)))).2.1
  have hDR : D = R - R := by
    refine Subset.antisymm ?_ hRD
    rw [← hDpoly.convexHull_extremePoints]
    exact convexHull_min hVR (hR.convex.sub hR.convex)
  have hn : (extremePoints ℝ (R - R)).ncard = 2 * finrank ℝ (vectorSpan ℝ (R - R)) := by
    rw [vectorSpan_sub_self, hR3, ← hDR]
    omega
  -- (5) `ι = 2` is impossible: `R` would be centrally symmetric, with an even number of edges
  have hH := CentralAt.hannerIn_of_ncard_extremePoints_eq (hR.sub hR) hcR ⟨0, h0R⟩ hn
  obtain ⟨c, -, hc, -⟩ := hR.exists_centralAt_of_hannerIn_sub_self hH
  let φ : E →ᵃ[ℝ] E := (AffineEquiv.constVAdd ℝ E (-c)).toAffineMap
  have hφ : Function.Injective φ := (AffineEquiv.constVAdd ℝ E (-c)).injective
  have himg : φ '' R = -c +ᵥ R := by
    rw [← image_sub_eq_neg_vadd]
    ext y
    simp [φ, sub_eq_neg_add]
  have hc0 : CentralAt 0 (φ '' R) := by
    rw [himg, ← image_sub_eq_neg_vadd]
    exact centralAt_zero_image_sub_iff.2 hc
  have heven := hc0.even_natCard_rank (k := 2) (by norm_num)
    (by rw [himg, vectorSpan_vadd, hR3]; norm_num)
  rw [natCard_rank_image_of_injective φ hφ R 2] at heven
  exact (Nat.not_even_iff_odd.2 hodd) heven

end KalaiD5
