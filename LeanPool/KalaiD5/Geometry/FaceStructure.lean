/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.Convex.Between
public import LeanPool.KalaiD5.Geometry.Edge
public import LeanPool.KalaiD5.Geometry.Exposed
public import LeanPool.KalaiD5.Geometry.Vertices

/-!
# The face structure of a polytope

For a polytope `P` in an arbitrary real vector space (no topology, no finite dimension):
* (a) a face of a face is a face (`IsFaceOf.trans`) and `F = conv (F ∩ V(P))`
  (`IsFaceOf.convexHull_inter_extremePoints`); the remaining clauses of (a) are
  `IsFaceOf.extremePoints_eq`, `IsFaceOf.of_subset` and `PolytopeSet.finite_face`;
* (b) faces are closed under intersection, with `V(F ∩ G) = V(F) ∩ V(G)`;
* (c) `F = P ∩ aff F` (`IsFaceOf.eq_inter_affineSpan`), from `IsFaceOf.mem_of_mem_affineSpan`
  (`KalaiD5/Geometry/Exposed.lean`), the algebraic barycentre argument:
  write `x ∈ aff F` as an affine combination of finitely many points of `F`, let `y` be their
  barycentre, and push `y` slightly away from `x`; this proof does not use that `P` is a polytope;
* (d) the rank is strictly monotone on faces, bounded by `dim P + 1`, and `P` is the only face of
  top rank;
* (e) the faces of rank `1` are the singletons of vertices, the faces of rank `2` are the
  segments between two distinct vertices, and a polytope is determined by its vertex set; a
  vertex gives the singleton face `Face.ofExtremePoint`, and
  `PolytopeSet.extremePointsEquivRankOne` is the bijection of the vertices with the faces of
  rank `1`;
* (f) no three distinct extreme points of any set are collinear.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P F G : Set E}

/-! ### (a) and (b): transitivity, intersections, vertex sets -/

namespace IsFaceOf

/-- A face of a face of `P` is a face of `P`. -/
theorem trans (hG : IsFaceOf G F) (hF : IsFaceOf F P) : IsFaceOf G P :=
  ⟨hG.convex, hF.isExtreme.trans hG.isExtreme⟩

/-- A face of a polytope is the convex hull of the vertices of the polytope that it contains. -/
theorem convexHull_inter_extremePoints (hP : PolytopeSet P) (hF : IsFaceOf F P) :
    convexHull ℝ (F ∩ Set.extremePoints ℝ P) = F := by
  rw [← hF.extremePoints_eq]
  exact (hF.polytopeSet hP).convexHull_extremePoints

/-- The intersection of two faces is a face. -/
theorem inter (hF : IsFaceOf F P) (hG : IsFaceOf G P) : IsFaceOf (F ∩ G) P :=
  ⟨hF.convex.inter hG.convex, hF.isExtreme.inter hG.isExtreme⟩

/-- The vertices of the intersection of two faces are the common vertices. -/
theorem extremePoints_inter (hF : IsFaceOf F P) (hG : IsFaceOf G P) :
    Set.extremePoints ℝ (F ∩ G) = Set.extremePoints ℝ F ∩ Set.extremePoints ℝ G := by
  rw [(hF.inter hG).extremePoints_eq, hF.extremePoints_eq, hG.extremePoints_eq]
  ext x
  simp only [mem_inter_iff]
  tauto

/-! ### (c): a face is cut out by its affine span -/

/-- A face `F` of a polytope `P` is the intersection of `P` with the affine span of `F`. No
nonemptiness hypothesis is needed, since `aff ∅ = ∅`. The polytope hypothesis is not used: the
argument (`IsFaceOf.mem_of_mem_affineSpan`, from `KalaiD5.Geometry.Exposed`) works for any `P`. -/
theorem eq_inter_affineSpan (_hP : PolytopeSet P) (hF : IsFaceOf F P) :
    F = P ∩ (affineSpan ℝ F : Set E) :=
  Subset.antisymm (fun _ hx ↦ ⟨hF.isExtreme.subset hx, subset_affineSpan ℝ F hx⟩)
    fun _ hx ↦ hF.mem_of_mem_affineSpan hx.1 hx.2

end IsFaceOf

/-! ### (d): ranks -/

/-- The vector span of a polytope is finite-dimensional. -/
theorem PolytopeSet.finiteDimensional_vectorSpan (hP : PolytopeSet P) :
    FiniteDimensional ℝ (vectorSpan ℝ P) := by
  obtain ⟨S, rfl⟩ := hP
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  exact finite_vectorSpan_of_finite ℝ S.finite_toSet

namespace Face

/-- The rank is strictly monotone on the faces of a polytope:
if `F ⊊ G` then `dim F < dim G`, with `dim ∅ = -1`. -/
theorem rank_strictMono (hP : PolytopeSet P) : StrictMono (Face.rank : Face P → ℕ) := by
  intro F G hFG
  have hle : (F : Set E) ⊆ G := hFG.le
  have hne : (F : Set E) ≠ G := fun h ↦ hFG.ne (SetLike.coe_injective h)
  have hG : (G : Set E).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro hG
    exact hne (hG ▸ subset_empty_iff.1 (hG ▸ hle))
  rcases (F : Set E).eq_empty_or_nonempty with hF | hF
  · rw [(rank_eq_zero_iff F).2 hF, rank_eq_finrank_vectorSpan_add_one G hG]
    exact Nat.succ_pos _
  rw [rank_eq_finrank_vectorSpan_add_one F hF, rank_eq_finrank_vectorSpan_add_one G hG,
    Nat.add_lt_add_iff_right]
  have : FiniteDimensional ℝ (vectorSpan ℝ (G : Set E)) :=
    (G.isFaceOf.polytopeSet hP).finiteDimensional_vectorSpan
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (vectorSpan_mono ℝ hle) fun h ↦ hne ?_)
  obtain ⟨p, hp⟩ := hF
  have haff : affineSpan ℝ (F : Set E) = affineSpan ℝ (G : Set E) :=
    AffineSubspace.ext_of_direction_eq (by rw [direction_affineSpan, direction_affineSpan, h])
      ⟨p, subset_affineSpan ℝ _ hp, subset_affineSpan ℝ _ (hle hp)⟩
  calc (F : Set E) = P ∩ (affineSpan ℝ (F : Set E) : Set E) := F.isFaceOf.eq_inter_affineSpan hP
    _ = P ∩ (affineSpan ℝ (G : Set E) : Set E) := by rw [haff]
    _ = G := (G.isFaceOf.eq_inter_affineSpan hP).symm

/-- The rank of a face of a polytope is at most `dim P + 1`. -/
theorem rank_le (hP : PolytopeSet P) (G : Face P) :
    G.rank ≤ Module.finrank ℝ (vectorSpan ℝ P) + 1 := by
  rcases (G : Set E).eq_empty_or_nonempty with hG | hG
  · rw [(rank_eq_zero_iff G).2 hG]
    exact Nat.zero_le _
  rw [rank_eq_finrank_vectorSpan_add_one G hG, Nat.add_le_add_iff_right]
  have := hP.finiteDimensional_vectorSpan
  exact Submodule.finrank_mono (vectorSpan_mono ℝ G.isFaceOf.isExtreme.subset)

/-- A nonempty polytope `P` is its only face of rank `dim P + 1`. -/
theorem coe_eq_iff_rank_eq (hP : PolytopeSet P) (hne : P.Nonempty) (G : Face P) :
    (G : Set E) = P ↔ G.rank = Module.finrank ℝ (vectorSpan ℝ P) + 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [rank_eq_finrank_vectorSpan_add_one G (h.symm ▸ hne), h]
  let T : Face P := ⟨P, IsFaceOf.self hP.convex⟩
  have hT : T.rank = Module.finrank ℝ (vectorSpan ℝ P) + 1 :=
    rank_eq_finrank_vectorSpan_add_one T hne
  by_contra hGP
  have hlt : G < T := lt_of_le_of_ne (show (G : Set E) ⊆ P from G.isFaceOf.isExtreme.subset)
    fun e ↦ hGP (congrArg (fun F : Face P ↦ (F : Set E)) e)
  have := rank_strictMono hP hlt
  omega

end Face

/-! ### (f): no three collinear vertices -/

/-- No three distinct extreme points of a set are collinear:
the middle one lies in the segment between the other two. -/
theorem not_collinear_of_mem_extremePoints {x y z : E} (hx : x ∈ Set.extremePoints ℝ P)
    (hy : y ∈ Set.extremePoints ℝ P) (hz : z ∈ Set.extremePoints ℝ P) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) : ¬ Collinear ℝ ({x, y, z} : Set E) := by
  intro h
  -- If `b` lies in the segment `[a, c]` of points of `P`, extremality of `b` forces
  -- `a = b ∨ c = b`.
  have key : ∀ {a b c : E}, a ∈ Set.extremePoints ℝ P → b ∈ Set.extremePoints ℝ P →
      c ∈ Set.extremePoints ℝ P → Wbtw ℝ a b c → a = b ∨ c = b := fun ha hb hc hw ↦
    (mem_extremePoints_iff_forall_segment.1 hb).2 _ ha.1 _ hc.1
      (by rwa [Wbtw, affineSegment_eq_segment] at hw)
  rcases h.wbtw_or_wbtw_or_wbtw with hw | hw | hw
  · exact (key hx hy hz hw).elim hxy fun e ↦ hyz e.symm
  · exact (key hy hz hx hw).elim hyz fun e ↦ hxz e
  · exact (key hz hx hy hw).elim (fun e ↦ hxz e.symm) fun e ↦ hxy e.symm

/-! ### (e): vertices and edges -/

/-- The extreme points of a segment are its endpoints. -/
theorem extremePoints_segment (x y : E) : Set.extremePoints ℝ (segment ℝ x y) = {x, y} := by
  refine Subset.antisymm (by rw [← convexHull_pair]; exact extremePoints_convexHull_subset) ?_
  -- By symmetry it suffices to show that the left endpoint is extreme.
  have hleft : ∀ a b : E, a ∈ Set.extremePoints ℝ (segment ℝ a b) := by
    intro a b
    refine ⟨left_mem_segment ℝ a b, fun p hp q hq ha ↦ ?_⟩
    rw [segment_eq_image'] at hp hq
    obtain ⟨s, ⟨hs0, -⟩, rfl⟩ := hp
    obtain ⟨t, ⟨ht0, -⟩, rfl⟩ := hq
    obtain ⟨c, d, hc, hd, hcd, h⟩ := ha
    -- `a = a + (c s + d t) • (b - a)`, so `c s + d t = 0` or `b = a`.
    have h' : (c * s + d * t) • (b - a) = 0 := by
      rw [← sub_eq_zero] at h
      rw [← h]
      linear_combination (norm := module) hcd • (-1 : ℝ) • a
    rcases smul_eq_zero.1 h' with h0 | h0
    · have hs : s = 0 := by nlinarith [mul_nonneg hc.le hs0, mul_nonneg hd.le ht0]
      have ht : t = 0 := by nlinarith [mul_nonneg hc.le hs0, mul_nonneg hd.le ht0]
      simp [hs]
    · simp [sub_eq_zero.1 h0]
  rintro p (rfl | rfl)
  · exact hleft p y
  · rw [segment_symm]
    exact hleft p x

/-- A polytope is determined by its vertex set; in particular
distinct edges have distinct vertex pairs. -/
theorem PolytopeSet.eq_of_extremePoints_eq (hF : PolytopeSet F) (hG : PolytopeSet G)
    (h : Set.extremePoints ℝ F = Set.extremePoints ℝ G) : F = G := by
  rw [← hF.convexHull_extremePoints, h, hG.convexHull_extremePoints]

namespace Face

/-- The faces of rank `1` (dimension `0`) of a polytope are the singletons of its vertices. -/
theorem rank_eq_one_iff (hP : PolytopeSet P) (G : Face P) :
    G.rank = 1 ↔ ∃ v ∈ Set.extremePoints ℝ P, (G : Set E) = {v} := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨v, hv⟩ : (G : Set E).Nonempty :=
      ne_empty_iff_nonempty.1 fun h0 ↦ by simp [(rank_eq_zero_iff G).2 h0] at h
    rw [rank_eq_finrank_vectorSpan_add_one G ⟨v, hv⟩, Nat.add_eq_right] at h
    have : FiniteDimensional ℝ (vectorSpan ℝ (G : Set E)) :=
      (G.isFaceOf.polytopeSet hP).finiteDimensional_vectorSpan
    rw [Submodule.finrank_eq_zero] at h
    have hGv : (G : Set E) = {v} := eq_singleton_iff_unique_mem.2 ⟨hv, fun u hu ↦ by
      simpa [h, sub_eq_zero] using vsub_mem_vectorSpan ℝ hu hv⟩
    refine ⟨v, ?_, hGv⟩
    have hext : v ∈ Set.extremePoints ℝ (G : Set E) := by
      rw [hGv, extremePoints_singleton]
      rfl
    exact (G.isFaceOf.extremePoints_eq ▸ hext).2
  · rintro ⟨v, -, hG⟩
    rw [rank_eq_finrank_vectorSpan_add_one G (hG ▸ singleton_nonempty v), hG, vectorSpan_singleton,
      finrank_bot]

/-- The faces of rank `2` (dimension `1`, edges) of a polytope are the segments between two
distinct vertices. -/
theorem rank_eq_two_iff (hP : PolytopeSet P) (G : Face P) :
    G.rank = 2 ↔ ∃ v ∈ Set.extremePoints ℝ P, ∃ w ∈ Set.extremePoints ℝ P,
      v ≠ w ∧ (G : Set E) = segment ℝ v w := by
  refine ⟨fun h ↦ ?_, fun ⟨v, _, w, _, hvw, hG⟩ ↦ (G.rank_eq_two_iff_of_coe_eq_segment hG).2 hvw⟩
  have hGne : (G : Set E).Nonempty :=
    ne_empty_iff_nonempty.1 fun h0 ↦ by simp [(rank_eq_zero_iff G).2 h0] at h
  rw [rank_eq_finrank_vectorSpan_add_one G hGne] at h
  have hfin : Module.finrank ℝ (vectorSpan ℝ (G : Set E)) = 1 := by omega
  have hGpoly : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hP
  have := hGpoly.finiteDimensional_vectorSpan
  have hcol : Collinear ℝ (G : Set E) := collinear_iff_finrank_le_one.2 hfin.le
  have hext : Set.extremePoints ℝ (G : Set E) = (G : Set E) ∩ Set.extremePoints ℝ P :=
    G.isFaceOf.extremePoints_eq
  obtain ⟨v, hv⟩ := hGpoly.extremePoints_nonempty hGne
  -- A second vertex `w ≠ v` exists, since otherwise `G = conv {v} = {v}` has dimension `0`.
  obtain ⟨w, hw, hwv⟩ : ∃ w ∈ Set.extremePoints ℝ (G : Set E), w ≠ v := by
    by_contra! hall
    have hV : Set.extremePoints ℝ (G : Set E) = {v} :=
      eq_singleton_iff_unique_mem.2 ⟨hv, hall⟩
    have hGv : (G : Set E) = {v} := by
      rw [← hGpoly.convexHull_extremePoints, hV, convexHull_singleton]
    rw [hGv, vectorSpan_singleton, finrank_bot] at hfin
    exact zero_ne_one hfin
  -- Every vertex of `G` is `v` or `w`, since no three distinct vertices are collinear.
  have hV : Set.extremePoints ℝ (G : Set E) = {v, w} := by
    refine Subset.antisymm (fun u hu ↦ ?_) (insert_subset hv (singleton_subset_iff.2 hw))
    by_contra hu'
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hu'
    exact not_collinear_of_mem_extremePoints hv hw hu (Ne.symm hwv) (Ne.symm hu'.1)
      (Ne.symm hu'.2) (hcol.subset (insert_subset hv.1 (insert_subset hw.1
        (singleton_subset_iff.2 hu.1))))
  refine ⟨v, (hext ▸ hv).2, w, (hext ▸ hw).2, Ne.symm hwv, ?_⟩
  rw [← hGpoly.convexHull_extremePoints, hV, convexHull_pair]

/-- A face of rank at most `2` of a polytope has at most two extreme points (the empty face, a
vertex or an edge; `rank_eq_one_iff`, `rank_eq_two_iff`). -/
theorem ncard_extremePoints_le_two (hP : PolytopeSet P) (K : Face P) (hK : K.rank ≤ 2) :
    (Set.extremePoints ℝ (K : Set E)).ncard ≤ 2 := by
  rcases (show K.rank = 0 ∨ K.rank = 1 ∨ K.rank = 2 by omega) with h | h | h
  · rw [(rank_eq_zero_iff K).1 h, extremePoints_empty, ncard_empty]
    omega
  · obtain ⟨v, -, hv⟩ := (rank_eq_one_iff hP K).1 h
    rw [hv, extremePoints_singleton, ncard_singleton]
    omega
  · obtain ⟨v, -, w, -, -, hvw⟩ := (rank_eq_two_iff hP K).1 h
    rw [hvw, extremePoints_segment]
    exact (ncard_insert_le _ _).trans (by rw [ncard_singleton])

end Face

/-! ### (e), continued: the vertices as the faces of rank `1` -/

namespace Face

variable {v : E}

/-- The singleton face `{v}` of a vertex `v` of `P`. -/
def ofExtremePoint (hv : v ∈ Set.extremePoints ℝ P) : Face P :=
  ⟨{v}, convex_singleton v, isExtreme_singleton.2 hv⟩

/-- The underlying set of `Face.ofExtremePoint hv` is `{v}`. -/
@[simp]
theorem coe_ofExtremePoint (hv : v ∈ Set.extremePoints ℝ P) :
    ((ofExtremePoint hv : Face P) : Set E) = {v} :=
  rfl

/-- A face whose underlying set is a singleton has rank `1`, for an arbitrary set `P`. -/
theorem rank_eq_one_of_coe_eq_singleton (G : Face P) {a : E} (hG : (G : Set E) = {a}) :
    G.rank = 1 := by
  rw [rank_eq_finrank_vectorSpan_add_one G (hG ▸ singleton_nonempty a), hG, vectorSpan_singleton,
    finrank_bot]

/-- The singleton face of a vertex has rank `1`. -/
theorem rank_ofExtremePoint (hv : v ∈ Set.extremePoints ℝ P) : (ofExtremePoint hv).rank = 1 :=
  rank_eq_one_of_coe_eq_singleton _ (coe_ofExtremePoint hv)

/-- The singleton face of a vertex `v` lies below a face `G` iff `v ∈ G`. -/
theorem ofExtremePoint_le_iff (hv : v ∈ Set.extremePoints ℝ P) (G : Face P) :
    ofExtremePoint hv ≤ G ↔ v ∈ (G : Set E) :=
  singleton_subset_iff

end Face

namespace PolytopeSet

/-- The vertices of a polytope are in bijection with its faces of rank `1`, by `v ↦ {v}`
(surjectivity is `Face.rank_eq_one_iff`). -/
noncomputable def extremePointsEquivRankOne (hP : PolytopeSet P) :
    Set.extremePoints ℝ P ≃ {G : Face P // G.rank = 1} :=
  Equiv.ofBijective (fun v ↦ ⟨Face.ofExtremePoint v.property, Face.rank_ofExtremePoint v.property⟩)
    ⟨fun v w h ↦ Subtype.ext (singleton_eq_singleton_iff.1
        (congrArg (fun G : {G : Face P // G.rank = 1} ↦ (G.val : Set E)) h)),
      fun G ↦ by
        obtain ⟨v, hv, hG⟩ := (Face.rank_eq_one_iff hP G.val).1 G.property
        exact ⟨⟨v, hv⟩, Subtype.ext (SetLike.coe_injective hG.symm)⟩⟩

/-- `extremePointsEquivRankOne` sends a vertex `v` to the face `{v}`. -/
@[simp]
theorem extremePointsEquivRankOne_apply_coe (hP : PolytopeSet P)
    (v : Set.extremePoints ℝ P) : (hP.extremePointsEquivRankOne v).val =
        Face.ofExtremePoint v.property :=
  rfl

/-- A face of rank `1` of a polytope is the singleton of the vertex it corresponds to under
`extremePointsEquivRankOne`. -/
theorem coe_extremePointsEquivRankOne_symm_apply (hP : PolytopeSet P)
    (G : {G : Face P // G.rank = 1}) :
    (G.val : Set E) = {((hP.extremePointsEquivRankOne.symm G : Set.extremePoints ℝ P) : E)} := by
  conv_lhs => rw [← hP.extremePointsEquivRankOne.apply_symm_apply G]
  rfl

end PolytopeSet

end KalaiD5
