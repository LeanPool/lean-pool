/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Faces
public import LeanPool.VertexGuards.Plane.Region

/-! # Every polygon with holes has a triangulation on its own corners

Lemma 3.1. To read `room_has_triangulation`, only `Statement.lean` and Mathlib's
`convexHull` are needed. That a triangle contains no corner of the polygons other than its own three
is not stated there; it is the field `empty` of `Tiling`. -/

@[expose] public section

open Filter Topology

namespace VertexGuards

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- the triangles fill the region -/
theorem Tiling.cover {P : Set Pt} {p : V → Pt} {W : Finset (V × V)} (T : Tiling p W)
    (hreg : closure (interior P) = P)
    (hw : ∀ᶠ x in Al, (x ∈ P → wind p (ind W) x = 1) ∧ (x ∉ P → wind p (ind W) x = 0)) :
    ⋃ d ∈ T.D, T.cl d = P := by
  classical
  have hcl : IsClosed P := by rw [← hreg]; exact isClosed_closure
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨d, hd, hx⟩ := Set.mem_iUnion₂.1 hx
    by_contra hxP
    obtain ⟨y, hy, hy'⟩ := near_inTri (T.pos d hd) hx (hcl.isOpen_compl.mem_nhds hxP)
    obtain ⟨y, ⟨h1, h2⟩, h3, h4⟩ := exists_gm (hcl.isOpen_compl.inter (isOpen_inTri _ _ _)) ⟨y,
      hy, hy'⟩
      (hw.and (T.wind_pos hd))
    have h5 := h4 h2
    rw [h3.2 h1] at h5
    exact lt_irrefl _ h5
  · have hc : IsClosed (⋃ d ∈ T.D, T.cl d) :=
      T.D.finite_toSet.isClosed_biUnion fun d _ => isClosed_cTri _ _ _
    rw [← hreg]
    intro x hx
    by_contra hxP
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hx _ hc.isOpen_compl hxP
    obtain ⟨y, ⟨h1, h2⟩, h3, h4⟩ := exists_gm (hc.isOpen_compl.inter isOpen_interior) ⟨y, hy, hy'⟩
      (hw.and T.tile)
    rw [h3.1 (interior_subset h2), Finset.sum_eq_zero] at h4
    · norm_num at h4
    · intro d hd
      refine ite_eq_right fun h5 => h1 ?_
      exact Set.mem_iUnion₂.2 ⟨d, hd, InTri.cTri h5⟩

variable {h : ℕ} {C : Fin (h + 1) → Polygon} {P : Set Pt}

/-- for a region: its polygons with the region on the left, the number of edges below a point, and a
triangulation as a set of directed sides -/
theorem IsRegion.exists_tiling (hR : IsRegion C P) : ∃ O : Loops (Cor C), O.p = pt C ∧
    (∀ v, (O.σ v).1 = v.1) ∧ O.Same (fun u v => u.1 = v.1) ∧ O.tr = frontier P ∧ O.LeftOf P ∧
    (∀ᶠ x in Al, (x ∈ P → wind O.p (ind (O.W Finset.univ)) x = 1) ∧
      (x ∉ P → wind O.p (ind (O.W Finset.univ)) x = 0)) ∧
    Rim O.p (O.W Finset.univ) ∧ Nonempty (Tiling O.p (O.W Finset.univ)) := by
  obtain ⟨O, h1, h2, h3, h4, h5⟩ := hR.loops
  have h6 := O.region_wind h4 h5 hR.compact
  have h7 : Rim O.p (O.W Finset.univ) := O.rim (by
    filter_upwards [h6] with x hx
    by_cases hxP : x ∈ P
    · exact .inr (hx.1 hxP)
    · exact .inl (hx.2 hxP))
  exact ⟨O, h1, h2, h3, h4, h5, h6, h7, h7.tiling⟩

/-- `T` cuts the region `P` into triangles whose corners are corners of its polygons. A triangle is
given by the set of its three corners. -/
structure IsTriangulation (C : Fin (h + 1) → Polygon) (P : Set Pt) (T : Finset (Finset Pt)) : Prop
  where
  /-- every corner of a triangle is a corner of one of the polygons -/
  corner : ∀ t ∈ T, ∀ g ∈ t, ∃ i j, g = (C i).corner j
  /-- three corners, and the triangle has an inner point -/
  proper : ∀ t ∈ T, t.card = 3 ∧ (interior (convexHull ℝ (t : Set Pt))).Nonempty
  /-- together the triangles fill exactly the region -/
  fill : ⋃ t ∈ T, convexHull ℝ (t : Set Pt) = P
  /-- two of them meet in nothing, in a common corner, or in a common side -/
  meet : ∀ t ∈ T, ∀ t' ∈ T, convexHull ℝ (t : Set Pt) ∩ convexHull ℝ (t' : Set Pt) =
    convexHull ℝ ((t : Set Pt) ∩ t')

namespace Tiling

/-- the three corners of the triangle on the left of a side, as points -/
noncomputable def tri {V : Type*} [DecidableEq V] {p : V → Pt} {W : Finset (V × V)} (T : Tiling p W)
    (d : V × V) : Finset Pt := (T.cor d).image p

/-- the triangles as sets of three points -/
noncomputable def triangles {V : Type*} [DecidableEq V] {p : V → Pt} {W : Finset (V × V)}
    (T : Tiling p W) : Finset (Finset Pt) := T.D.image T.tri

theorem hull {V : Type*} [DecidableEq V] {p : V → Pt} {W : Finset (V × V)}
    {T : Tiling p W} {d : V × V} (hd : d ∈ T.D) : convexHull ℝ (T.tri d : Set Pt) = T.cl d := by
  classical
  rw [Tiling.cl, ← cTri_hull (T.pos d hd)]
  congr 1
  simp [tri, Tiling.cor]

/-- a `Tiling` with the edges of a region is a triangulation of the region -/
theorem isTriangulation (hR : IsRegion C P) {O : Loops (Cor C)} (hp : O.p = pt C)
    (hw : ∀ᶠ x in Al, (x ∈ P → wind O.p (ind (O.W Finset.univ)) x = 1) ∧
      (x ∉ P → wind O.p (ind (O.W Finset.univ)) x = 0)) (hrim : Rim O.p (O.W Finset.univ))
    (T : Tiling O.p (O.W Finset.univ)) : IsTriangulation C P T.triangles := by
  classical
  have hi : Function.Injective O.p := O.inj
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht g hg
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hg
    exact ⟨c.1, c.2, by rw [hp]; rfl⟩
  · intro t ht
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 ht
    constructor
    · rw [tri, Finset.card_image_of_injective _ hi, Tiling.cor]
      obtain ⟨h1, h2, h3⟩ := ne_of_ccw (T.pos d hd).ne'
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · exact fun e => h2 (by rw [← e])
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => h1 (by rw [e]), fun e => h3 (by rw [← e])⟩
    · rw [hull hd]
      obtain ⟨g, hg⟩ := exists_inTri (T.pos d hd)
      exact ⟨g, mem_interior.2 ⟨_, fun x hx => InTri.cTri hx, isOpen_inTri _ _ _, hg⟩⟩
  · rw [← T.cover hR.regular hw, triangles, Finset.set_biUnion_finset_image]
    exact Set.iUnion₂_congr fun d hd => hull hd
  · intro t ht t' ht'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ht'
    by_cases hs : T.Sib d e
    · have : T.tri e = T.tri d := by simp only [tri, hs.cor hd]
      rw [this, Set.inter_self, Set.inter_self]
    · apply Set.Subset.antisymm
      · rw [hull hd, hull he]
        rintro x ⟨hx, hx'⟩
        have hm : ∀ c ∈ T.cor d ∩ T.cor e, O.p c ∈ convexHull ℝ ((T.tri d : Set Pt) ∩ T.tri e) := by
          intro c hc
          rw [Finset.mem_inter] at hc
          exact subset_convexHull ℝ _ ⟨Finset.mem_coe.2 (Finset.mem_image_of_mem _ hc.1),
            Finset.mem_coe.2 (Finset.mem_image_of_mem _ hc.2)⟩
        rcases T.meet hi hd he hs hrim.val hx hx' with ⟨c, hc, rfl⟩ | ⟨a, ha, b, hb, hab⟩
        · exact hm c hc
        · exact (convex_convexHull ℝ _).segment_subset (hm a ha) (hm b hb) hab
      · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
          (convexHull_mono Set.inter_subset_right)

end Tiling

/-- **Every polygon with holes has a triangulation on its own corners.**

If `P` is a region bounded by pairwise disjoint simple polygons, then there are finitely many
triangles (given by their sets of three corners) such that
* every corner of a triangle is a corner of one of the polygons,
* no triangle is flat,
* together they fill exactly `P`,
* two of them meet in nothing, in a common corner, or in a common side: the common points are the
  convex hull of the common corners. -/
theorem room_has_triangulation (hR : IsRegion C P) : ∃ T : Finset (Finset Pt),
    (∀ t ∈ T, ∀ g ∈ t, ∃ i j, g = (C i).corner j) ∧
    (∀ t ∈ T, t.card = 3 ∧ (interior (convexHull ℝ (t : Set Pt))).Nonempty) ∧
    ⋃ t ∈ T, convexHull ℝ (t : Set Pt) = P ∧
    ∀ t ∈ T, ∀ t' ∈ T, convexHull ℝ (t : Set Pt) ∩ convexHull ℝ (t' : Set Pt) =
      convexHull ℝ ((t : Set Pt) ∩ t') := by
  obtain ⟨O, hp, _, _, _, _, hw, hrim, ⟨T⟩⟩ := hR.exists_tiling
  have h := T.isTriangulation hR hp hw hrim
  exact ⟨_, h.corner, h.proper, h.fill, h.meet⟩

end VertexGuards
