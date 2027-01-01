/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.LowDimEuler
public import LeanPool.KalaiD5.Geometry.VertexStar
public import LeanPool.KalaiD5.Rigidity.BarCount

/-!
# The number of fan triangles and the global count of changing corners

* `Face.eq_of_three_vertices_mem`: a fan triangle determines its `2`-face. Two `2`-faces of a
  polytope sharing three distinct vertices of the polytope are equal; such vertices are not
  collinear.
* `PolytopeSet.ncard_faceFanTriangles_add_two`: the `2`-face `C` contributes `f_0(C) - 2` fan
  triangles, one per edge of `C` not containing the apex.
* `PolytopeSet.ncard_fanTriangles_add_four`: `|fan triangles| + 4 = 2 f_0(X)` for a `3`-polytope,
  from `PolytopeSet.edges_add_finsum_excess_twoFaces` and `PolytopeSet.euler_three`.
* `PolytopeSet.finsum_changingCorners_add_eight_le`: for every labelling
  `c : Sym2 E → Bool`, the total number `∑_x κ_c(x)` of changing corners, where `κ_c(x)` is the set
  expression below, satisfies `∑_x κ_c(x) + 8 ≤ 4 f_0(X)`. A fan triangle has at most `2` changing
  corners, which is a double count over the triangles. All counts are in `ℕ`, without subtraction.

The labelling `c` is a total function on `Sym2 E`; this is the same as `λ : B_X → {0, 1}` because
every bar of a fan triangle lies in `B_X`.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P X : Set E}

/-! ### A fan triangle determines its `2`-face -/

namespace Face

/-- A face `F` of a polytope `P` containing three distinct vertices of `P` that lie in a `2`-face
`C` contains `C`: the three vertices are not collinear, so `F ∩ C` is a face of `C` of rank at
least `3`. -/
theorem coe_subset_of_three_vertices_mem (hP : PolytopeSet P) (C : Face P) (hC : C.rank = 3)
    {x y z : E} (hx : x ∈ Set.extremePoints ℝ P) (hy : y ∈ Set.extremePoints ℝ P)
    (hz : z ∈ Set.extremePoints ℝ P) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxC : x ∈ (C : Set E)) (hyC : y ∈ (C : Set E)) (hzC : z ∈ (C : Set E)) {F : Set E}
    (hF : IsFaceOf F P) (hxF : x ∈ F) (hyF : y ∈ F) (hzF : z ∈ F) : (C : Set E) ⊆ F := by
  have hCpoly : PolytopeSet (C : Set E) := C.isFaceOf.polytopeSet hP
  have hFC : IsFaceOf (F ∩ (C : Set E)) P := hF.inter C.isFaceOf
  let D : Face (C : Set E) := ⟨F ∩ C, hFC.of_subset C.isFaceOf inter_subset_right⟩
  have hCne : (C : Set E).Nonempty := ⟨x, hxC⟩
  have hDpoly : PolytopeSet (D : Set E) := D.isFaceOf.polytopeSet hCpoly
  have hDne : (D : Set E).Nonempty := ⟨x, hxF, hxC⟩
  have hle : D.rank ≤ 3 := by
    have := rank_le hCpoly D
    have := rank_eq_finrank_vectorSpan_add_one C hCne
    omega
  have hge : 2 ≤ Module.finrank ℝ (vectorSpan ℝ (D : Set E)) := by
    by_contra hlt
    have := hDpoly.finiteDimensional_vectorSpan
    have hcol : Collinear ℝ (D : Set E) := collinear_iff_finrank_le_one.2 (by omega)
    refine not_collinear_of_mem_extremePoints hx hy hz hxy hxz hyz (hcol.subset ?_)
    rintro u (rfl | rfl | rfl)
    exacts [⟨hxF, hxC⟩, ⟨hyF, hyC⟩, ⟨hzF, hzC⟩]
  have hDrank := rank_eq_finrank_vectorSpan_add_one D hDne
  have hCrank := rank_eq_finrank_vectorSpan_add_one C hCne
  have hDC : (D : Set E) = C :=
    (coe_eq_iff_rank_eq hCpoly hCne D).2 (by omega)
  intro u hu
  rw [← hDC] at hu
  exact hu.1

/-- **A fan triangle determines its `2`-face**: two
`2`-faces of a polytope `P` sharing three distinct vertices of `P` are equal (such vertices are not
collinear). -/
theorem eq_of_three_vertices_mem (hP : PolytopeSet P) {C C' : Face P} (hC : C.rank = 3)
    (hC' : C'.rank = 3) {x y z : E} (hx : x ∈ Set.extremePoints ℝ P)
    (hy : y ∈ Set.extremePoints ℝ P) (hz : z ∈ Set.extremePoints ℝ P) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) (hxC : x ∈ (C : Set E)) (hyC : y ∈ (C : Set E))
    (hzC : z ∈ (C : Set E)) (hxC' : x ∈ (C' : Set E)) (hyC' : y ∈ (C' : Set E))
    (hzC' : z ∈ (C' : Set E)) : C = C' :=
  le_antisymm
    (coe_subset_of_three_vertices_mem hP C hC hx hy hz hxy hxz hyz hxC hyC hzC C'.isFaceOf hxC'
      hyC' hzC')
    (coe_subset_of_three_vertices_mem hP C' hC' hx hy hz hxy hxz hyz hxC' hyC' hzC' C.isFaceOf
      hxC hyC
      hzC)

end Face

/-! ### The fan triangles of one `2`-face -/

open Classical in
/-- The fan triangles `{c_C, y, z}` of one `2`-face `C`: `[y, z]` is an edge of `C` not containing
the apex `c_C`. -/
def faceFanTriangles (P : Set E) (a : ApexChoice P) (C : Face P) : Set (Finset E) :=
  {t | ∃ y z, y ∈ (C : Set E) ∧ z ∈ (C : Set E) ∧ IsEdge P y z ∧
    a.apex C ≠ y ∧ a.apex C ≠ z ∧ t = {a.apex C, y, z}}

open Classical in
/-- `fanTriangles P a` is the union over the `2`-faces of the fan triangles of each. -/
theorem fanTriangles_eq_iUnion (P : Set E) (a : ApexChoice P) :
    fanTriangles P a = ⋃ C : {C : Face P // C.rank = 3}, faceFanTriangles P a C := by
  ext t
  constructor
  · rintro ⟨C, hC, h⟩
    exact mem_iUnion.2 ⟨⟨C, hC⟩, h⟩
  · intro h
    obtain ⟨⟨C, hC⟩, h⟩ := mem_iUnion.1 h
    exact ⟨C, hC, h⟩

open Classical in
/-- A fan triangle has three distinct points. -/
theorem card_eq_three_of_mem_fanTriangles {a : ApexChoice P} {t : Finset E}
    (ht : t ∈ fanTriangles P a) : t.card = 3 := by
  obtain ⟨C, -, y, z, -, -, h, hy, hz, rfl⟩ := ht
  exact Finset.card_eq_three.2 ⟨_, y, z, hy, hz, (isEdge_iff_isFaceOf_segment.1 h).1, rfl⟩

open Classical in
/-- Every point of a fan triangle is a vertex of `P`. -/
theorem mem_extremePoints_of_mem_fanTriangles {a : ApexChoice P} {t : Finset E}
    (ht : t ∈ fanTriangles P a) {u : E} (hu : u ∈ t) : u ∈ Set.extremePoints ℝ P := by
  obtain ⟨C, hC, y, z, hyC, hzC, h, hy, hz, rfl⟩ := ht
  have hx := (C.isFaceOf.isExtreme.extremePoints_eq ▸ a.apex_mem C hC :
    a.apex C ∈ (C : Set E) ∩ Set.extremePoints ℝ P).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · exact hx
  · exact h.symm.mem_extremePoints_right
  · exact h.mem_extremePoints_right

/-- The set of fan triangles of a polytope is finite: its members are finite sets of vertices. -/
theorem PolytopeSet.finite_fanTriangles (hP : PolytopeSet P) (a : ApexChoice P) :
    (fanTriangles P a).Finite := by
  classical
  refine (Finset.finite_toSet (hP.extremePoints_finite.toFinset.powerset)).subset fun t ht ↦ ?_
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro u hu
  exact hP.extremePoints_finite.mem_toFinset.2 (mem_extremePoints_of_mem_fanTriangles ht hu)

open Classical in
/-- A fan triangle of the `2`-face `C` determines `C`: its three points are distinct vertices of
`C` (`Face.eq_of_three_vertices_mem`). -/
theorem PolytopeSet.eq_of_mem_faceFanTriangles (hP : PolytopeSet P) (a : ApexChoice P)
    {C C' : Face P} (hC : C.rank = 3) (hC' : C'.rank = 3) {t : Finset E}
    (ht : t ∈ faceFanTriangles P a C) (ht' : t ∈ faceFanTriangles P a C') : C = C' := by
  obtain ⟨y, z, hyC, hzC, he, hy, hz, rfl⟩ := ht
  obtain ⟨y', z', hyC', hzC', he', hy', hz', h⟩ := ht'
  have hcC := (a.apex_mem C hC).1
  have hcC' := (a.apex_mem C' hC').1
  have hmem : ∀ u ∈ ({a.apex C, y, z} : Finset E), u ∈ (C' : Set E) := fun u hu ↦ by
    rw [h] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have hcx := (C.isFaceOf.isExtreme.extremePoints_eq ▸ a.apex_mem C hC :
    a.apex C ∈ (C : Set E) ∩ Set.extremePoints ℝ P).2
  exact Face.eq_of_three_vertices_mem hP hC hC' hcx he.symm.mem_extremePoints_right
    he.mem_extremePoints_right hy hz
    (isEdge_iff_isFaceOf_segment.1 he).1 hcC hyC hzC
    (hmem _ (by simp)) (hmem _ (by simp)) (hmem _ (by simp))

/-- **The fan triangles of one `2`-face**: a `2`-face `C` has
`f_0(C) - 2` fan triangles, as `|fan triangles of C| + 2 = f_0(C)`. They correspond to the edges
of the polygon `C` not containing the apex: of its `f_0(C)` edges, two contain the apex
(`PolytopeSet.ncard_polygonNbrs`). -/
theorem PolytopeSet.ncard_faceFanTriangles_add_two (hP : PolytopeSet P) (a : ApexChoice P)
    {C : Face P} (hC : C.rank = 3) :
    (faceFanTriangles P a C).ncard + 2 = (Set.extremePoints ℝ (C : Set E)).ncard := by
  classical
  have hc := a.apex_mem C hC
  have hcC : a.apex C ∈ (C : Set E) := hc.1
  have hCne : (C : Set E).Nonempty := ⟨_, hcC⟩
  have hpoly : PolytopeSet (C : Set E) := C.isFaceOf.polytopeSet hP
  have h2 : Module.finrank ℝ (vectorSpan ℝ (C : Set E)) = 2 := by
    have := Face.rank_eq_finrank_vectorSpan_add_one C hCne
    omega
  have hCext : Set.extremePoints ℝ (C : Set E) = (C : Set E) ∩ Set.extremePoints ℝ P :=
    (show IsExtreme ℝ P (C : Set E) from C.isFaceOf.isExtreme).extremePoints_eq
  set c := a.apex C
  -- the edges of `C` not containing `c`, and the edges of `C` at `c`
  let Ed : Set (Sym2 E) := {e | ∃ y z, e = s(y, z) ∧ y ∈ (C : Set E) ∧ z ∈ (C : Set E) ∧
    IsEdge P y z ∧ c ≠ y ∧ c ≠ z}
  let Nc : Set (Sym2 E) := (fun y ↦ s(c, y)) '' polygonNbrs P C c
  have hsplit : edgeBars (C : Set E) = Ed ∪ Nc := by
    ext e
    constructor
    · rintro ⟨y, z, rfl, he⟩
      obtain ⟨hyC, hzC⟩ := he.mem_and_mem
      have hyz := (isEdge_iff_isFaceOf_segment.1 he).1
      have he' : IsEdge P y z := (isEdge_face_iff C hyC hzC).1 he
      have hyx : y ∈ Set.extremePoints ℝ (C : Set E) :=
        hCext.symm ▸ ⟨hyC, he'.symm.mem_extremePoints_right⟩
      have hzx : z ∈ Set.extremePoints ℝ (C : Set E) :=
        hCext.symm ▸ ⟨hzC, he'.mem_extremePoints_right⟩
      by_cases hcy : c = y
      · subst hcy
        exact Or.inr ⟨z, ⟨hzx, hyz.symm, he'⟩, rfl⟩
      by_cases hcz : c = z
      · subst hcz
        exact Or.inr ⟨y, ⟨hyx, Ne.symm hcy, he'.symm⟩, Sym2.eq_swap.symm⟩
      exact Or.inl ⟨y, z, rfl, hyC, hzC, he', hcy, hcz⟩
    · rintro (⟨y, z, rfl, hyC, hzC, he, -, -⟩ | ⟨y, ⟨hy, -, he⟩, rfl⟩)
      · exact ⟨y, z, rfl, (isEdge_face_iff C hyC hzC).2 he⟩
      · exact ⟨c, y, rfl, (isEdge_face_iff C hcC hy.1).2 he⟩
  have hdisj : Disjoint Ed Nc := by
    refine Set.disjoint_left.2 ?_
    rintro e ⟨y, z, rfl, -, -, -, hcy, hcz⟩ ⟨y', -, hy'⟩
    have : c ∈ s(y, z) := by rw [← hy']; exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.1 this with h | h
    exacts [hcy h, hcz h]
  have hEfin : (edgeBars (C : Set E)).Finite :=
    (hpoly.finite_twoSkeleton (a.restrict C)).subset fun e he ↦ by
      obtain ⟨x, y, rfl, h⟩ := he
      exact ⟨x, y, rfl, Or.inl h⟩
  have hNc : Nc.ncard = 2 := by
    rw [Set.ncard_image_of_injective _ fun y y' h ↦ Sym2.congr_right.1 h,
      hP.ncard_polygonNbrs hC hc]
  have hcount : (edgeBars (C : Set E)).ncard = (Set.extremePoints ℝ (C : Set E)).ncard := by
    rw [hpoly.ncard_edgeBars, hpoly.natCard_polygon_edges h2]
  rw [hsplit, Set.ncard_union_eq hdisj (hEfin.subset (hsplit ▸ subset_union_left))
    (hEfin.subset (hsplit ▸ subset_union_right)), hNc] at hcount
  -- the fan triangles of `C` are the images of these edges
  let T : Sym2 E → Finset E := Sym2.lift ⟨fun y z ↦ {c, y, z}, fun y z ↦ by
    change ({c, y, z} : Finset E) = {c, z, y}
    rw [Finset.pair_comm y z]⟩
  have hT : ∀ y z, T s(y, z) = {c, y, z} := fun _ _ ↦ rfl
  have himg : faceFanTriangles P a C = T '' Ed := by
    ext t
    constructor
    · rintro ⟨y, z, hyC, hzC, he, hcy, hcz, rfl⟩
      exact ⟨s(y, z), ⟨y, z, rfl, hyC, hzC, he, hcy, hcz⟩, hT y z⟩
    · rintro ⟨_, ⟨y, z, rfl, hyC, hzC, he, hcy, hcz⟩, rfl⟩
      exact ⟨y, z, hyC, hzC, he, hcy, hcz, hT y z⟩
  have hinj : Set.InjOn T Ed := by
    rintro _ ⟨y, z, rfl, -, -, he, hcy, hcz⟩ _ ⟨y', z', rfl, -, -, he', hcy', hcz'⟩ h
    rw [hT, hT] at h
    have hyz := (isEdge_iff_isFaceOf_segment.1 he).1
    have hyz' := (isEdge_iff_isFaceOf_segment.1 he').1
    have key : ∀ {u : E}, u ≠ c → u ∈ ({c, y', z'} : Finset E) → u = y' ∨ u = z' := fun hu hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      tauto
    have key' : ∀ {u : E}, u ≠ c → u ∈ ({c, y, z} : Finset E) → u = y ∨ u = z := fun hu hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      tauto
    have hy := key (Ne.symm hcy) (h ▸ by simp)
    have hz := key (Ne.symm hcz) (h ▸ by simp)
    have hy' := key' (Ne.symm hcy') (h.symm ▸ by simp)
    have hz' := key' (Ne.symm hcz') (h.symm ▸ by simp)
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    · exact absurd rfl hyz
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hyz
  rw [himg, hinj.ncard_image]
  omega

/-! ### The number of fan triangles -/

/-- **The number of fan triangles**: a `3`-polytope `X` has
`2 f_0 - 4` fan triangles, in the additive form `|fan triangles| + 4 = 2 f_0`. The fan triangles of
distinct `2`-faces are distinct (`PolytopeSet.eq_of_mem_faceFanTriangles`), a `2`-face `C`
contributes `f_0(C) - 2` of them (`PolytopeSet.ncard_faceFanTriangles_add_two`), and the total
follows from `PolytopeSet.edges_add_finsum_excess_twoFaces` and Euler's relation
`PolytopeSet.euler_three`. -/
theorem PolytopeSet.ncard_fanTriangles_add_four (hX : PolytopeSet X)
    (h3 : Module.finrank ℝ (vectorSpan ℝ X) = 3) (a : ApexChoice X) :
    (fanTriangles X a).ncard + 4 = 2 * (Set.extremePoints ℝ X).ncard := by
  classical
  have hfin := hX.finite_face
  have : Finite {C : Face X // C.rank = 3} := Subtype.finite
  have := Fintype.ofFinite {C : Face X // C.rank = 3}
  have hFfin := hX.finite_fanTriangles a
  have hU := fanTriangles_eq_iUnion X a
  have hCfin : ∀ C : {C : Face X // C.rank = 3}, (faceFanTriangles X a C).Finite := fun C ↦
    hFfin.subset (by rw [hU]; exact Set.subset_iUnion (fun C : {C : Face X // C.rank = 3} ↦
      faceFanTriangles X a C) C)
  have hpair : Pairwise (Function.onFun Disjoint fun C : {C : Face X // C.rank = 3} ↦
      faceFanTriangles X a C) := fun C C' hne ↦
    Set.disjoint_left.2 fun t ht ht' ↦
      hne (Subtype.ext (hX.eq_of_mem_faceFanTriangles a C.property C'.property ht ht'))
  have hcard : (fanTriangles X a).ncard =
      ∑ᶠ C : {C : Face X // C.rank = 3}, (faceFanTriangles X a C).ncard := by
    rw [hU, Set.ncard_iUnion_of_finite hCfin hpair]
  have hexc := hX.edges_add_finsum_excess_twoFaces h3
  have heul := hX.euler_three h3
  rw [finsum_eq_sum_of_fintype] at hexc
  rw [hcard, finsum_eq_sum_of_fintype]
  have hterm : ∀ C : {C : Face X // C.rank = 3}, ((faceFanTriangles X a C).ncard : ℤ) =
      (((Set.extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) + 1 := fun C ↦ by
    have := hX.ncard_faceFanTriangles_add_two a C.property
    omega
  have hsum : (∑ C : {C : Face X // C.rank = 3}, ((faceFanTriangles X a C).ncard : ℤ)) =
      ∑ C : {C : Face X // C.rank = 3}, (((Set.extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) +
        Nat.card {C : Face X // C.rank = 3} := by
    rw [Finset.sum_congr rfl fun C _ ↦ hterm C, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one]
  rw [← hX.natCard_rank_eq_one] at *
  have hz : (((∑ C : {C : Face X // C.rank = 3}, (faceFanTriangles X a C).ncard : ℕ) : ℤ) + 4) =
      2 * (Nat.card {K : Face X // K.rank = 1} : ℤ) := by
    push_cast
    linarith
  exact_mod_cast hz

/-! ### The global count of changing corners -/

omit [AddCommGroup E] [Module ℝ E] in
open Classical in
/-- A fan triangle has at most `2` changing corners: if the corners at three distinct points
`x, u, v` all changed, the three bar labels `c s(x,u)`, `c s(x,v)`, `c s(u,v)` would be pairwise
distinct values in `Bool`. -/
private theorem card_changing_le_two (c : Sym2 E → Bool) {t : Finset E} (ht : t.card = 3)
    (S : Finset E) (hS : ∀ x ∈ S, ∃ y z, y ≠ x ∧ z ≠ x ∧ t = {x, y, z} ∧
      c s(x, y) ≠ c s(x, z)) : S.card ≤ 2 := by
  -- a changing corner at `x` has different labels on the bars to any two other points of `t`
  have hchg : ∀ x ∈ S, ∀ u ∈ t, ∀ v ∈ t, x ≠ u → x ≠ v → u ≠ v → c s(x, u) ≠ c s(x, v) := by
    intro x hx u hu v hv hxu hxv huv
    obtain ⟨y, z, hy, hz, htxyz, hc⟩ := hS x hx
    have hyz : y ≠ z := fun h ↦ hc (by rw [h])
    have key : ∀ {w : E}, w ∈ t → x ≠ w → w = y ∨ w = z := fun hw hxw ↦ by
      rw [htxyz] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      tauto
    rcases key hu hxu with rfl | rfl <;> rcases key hv hxv with rfl | rfl
    · exact absurd rfl huv
    · exact hc
    · exact fun h ↦ hc h.symm
    · exact absurd rfl huv
  have hsub : S ⊆ t := fun x hx ↦ by
    obtain ⟨y, z, -, -, h, -⟩ := hS x hx
    rw [h]
    simp
  by_contra hlt
  have hSt : S = t := Finset.eq_of_subset_of_card_le hsub (by omega)
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.1 ht
  have hp := hchg p (hSt ▸ by simp) q (by simp) r (by simp) hpq hpr hqr
  have hq := hchg q (hSt ▸ by simp) p (by simp) r (by simp) hpq.symm hqr hpr
  have hr := hchg r (hSt ▸ by simp) p (by simp) q (by simp) hpr.symm hqr.symm hpq
  rw [Sym2.eq_swap (a := q) (b := p)] at hq
  rw [Sym2.eq_swap (a := r) (b := p), Sym2.eq_swap (a := r) (b := q)] at hr
  revert hp hq hr
  generalize c s(p, q) = b1
  generalize c s(p, r) = b2
  generalize c s(q, r) = b3
  cases b1 <;> cases b2 <;> cases b3 <;> simp

open Classical in
/-- **The global count of changing corners**: for a `3`-polytope `X`
with an apex choice and any labelling `c : Sym2 E → Bool` of the bars, writing `κ_c(x)` for the
number of fan triangles `t ∋ x` whose corner at `x` gets two different labels,
`∑_x κ_c(x) + 8 ≤ 4 f_0(X)`. A triangle has at most two changing corners, so the total is at most
twice the number of fan triangles, which is `2 f_0 - 4` (`PolytopeSet.ncard_fanTriangles_add_four`).
-/
theorem PolytopeSet.finsum_changingCorners_add_eight_le (hX : PolytopeSet X)
    (h3 : Module.finrank ℝ (vectorSpan ℝ X) = 3) (a : ApexChoice X) (c : Sym2 E → Bool) :
    (∑ᶠ x ∈ Set.extremePoints ℝ X, {t : Finset E | t ∈ fanTriangles X a ∧ ∃ y z, y ≠ x ∧
      z ≠ x ∧ t = {x, y, z} ∧ c s(x, y) ≠ c s(x, z)}.ncard) + 8 ≤
        4 * (Set.extremePoints ℝ X).ncard := by
  have hV := hX.extremePoints_finite
  have hF := hX.finite_fanTriangles a
  let R : E → Finset E → Prop := fun x t ↦ ∃ y z, y ≠ x ∧ z ≠ x ∧ t = {x, y, z} ∧
    c s(x, y) ≠ c s(x, z)
  have hK : ∀ x, {t : Finset E | t ∈ fanTriangles X a ∧ R x t}.ncard =
      (hF.toFinset.filter (R x ·)).card := fun x ↦ by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext t
    simp
  rw [finsum_mem_eq_finite_toFinset_sum _ hV]
  simp only [R] at hK
  rw [Finset.sum_congr rfl fun x _ ↦ hK x]
  have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := hV.toFinset)
    (t := hF.toFinset) R
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hdc
  rw [hdc]
  have hle : ∀ t ∈ hF.toFinset, (hV.toFinset.filter (R · t)).card ≤ 2 := fun t ht ↦
    card_changing_le_two c (card_eq_three_of_mem_fanTriangles (hF.mem_toFinset.1 ht)) _
      fun x hx ↦ (Finset.mem_filter.1 hx).2
  calc ∑ t ∈ hF.toFinset, (hV.toFinset.filter (R · t)).card + 8
      ≤ ∑ t ∈ hF.toFinset, 2 + 8 := by
        gcongr with t ht
        exact hle t ht
    _ = 2 * (fanTriangles X a).ncard + 8 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card _ hF]
    _ ≤ 4 * (Set.extremePoints ℝ X).ncard := by
        have := hX.ncard_fanTriangles_add_four h3 a
        omega

end KalaiD5
