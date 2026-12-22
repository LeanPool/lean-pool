/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.SmallChargeStress
public import LeanPool.KalaiD5.LocalGeometry.BipyramidDiamondSection
public import LeanPool.KalaiD5.Geometry.HyperplaneSection.HalfSpaceCount
public import LeanPool.KalaiD5.Counting.DegreeBounds

/-!
# The charge-two cut: the core and the cutting hyperplane

Let `X` be a four-polytope with `u = charge X = 2` and `z = flagDefect X = 6`, and write `N` for its
set of nonsimple vertices `{w ∈ V(X) | α_w ≠ 0}`, always written inline.
* (a) `PolytopeSet.ncard_nonsimple_of_flagDefect_eq_six`, `PolytopeSet.label_of_mem_nonsimple`: `N`
  has four points, each with label `(1, 2)` and equatorial neighbours `N \ {w}`; so (D) of
  the diamond lemma holds for every labelling `N = {p, q, a, b}`, and the diamond lemmas give
  `inter_affineSpan_nonsimple` (`X ∩ aff N = conv N`), `finrank_vectorSpan_nonsimple`
  (`dim aff N = 3`) and `eq_of_nonsimple_subset` (a face containing `N` is `X`);
  `extremePoints_convexHull_nonsimple` says `V(conv N) = N`.
* (b) `exists_cut_of_flagDefect_eq_six`: a functional `g` and `δ` with `g = δ` on `N` and `g` not
  constant on `X`, vanishing on the direction of `aff N` (as in the Balinski step). For every such
  pair, `inter_hyperplane_of_flagDefect_eq_six` (`X ∩ {g = δ} = conv N`: inside `vectorSpan X`, the
  kernel of `g` is a proper subspace containing the `3`-dimensional `vectorSpan N`, hence equal to
  it), `extremePoints_inter_hyperplane_of_flagDefect_eq_six` (`V(X) ∩ {g = δ} = N`) and
  `exists_extremePoints_lt_of_flagDefect_eq_six` (a vertex strictly above: otherwise
  `X ∩ {g = δ}` is the face of `X` where `g` is maximal, it contains `N`, so it is `X`).

The pieces (parts (c)-(e)) are in `KalaiD5.LocalGeometry.ChargeTwoCutPieces`. Statements about
`X ∩ {g ≤ δ}` and vertices below the hyperplane are those for `(-g, -δ)`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-! ### (a): the core -/

/-- The conclusion of the charge-two gap (`flagDefect_le_three_or_of_charge_eq_two`) at `z = 6`,
with the set of nonsimple vertices as a `Finset`. -/
private theorem exists_finset_nonsimple (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6) :
    ∃ S : Finset E, S.card = 4 ∧
      (S : Set E) = {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0} ∧
      (∀ w ∈ S, degreeExcess X w = 1 ∧ facetExcess X w = 2) ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsEdge X a b ∧ edgeDefect X (segment ℝ a b) = 1) ∧
      ∀ a b, IsEdge X a b → (a ∉ S ∨ b ∉ S) → edgeDefect X (segment ℝ a b) = 0 := by
  rcases hX.flagDefect_le_three_or_of_charge_eq_two h4 hu with h | ⟨-, S, hS4, hSV, hSN, hl, hE, h0⟩
  · omega
  exact ⟨S, hS4, Set.ext fun w ↦ ⟨fun hw ↦ ⟨hSV hw, (hSN w (hSV hw)).1 hw⟩,
    fun hw ↦ (hSN w hw.1).2 hw.2⟩, hl, hE, h0⟩

/-- **Part (a)**: at `(u, z) = (2, 6)` the polytope `X` has exactly four nonsimple
vertices. -/
theorem ncard_nonsimple_of_flagDefect_eq_six (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6) :
    {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}.ncard = 4 := by
  obtain ⟨S, hS4, hSN, -⟩ := exists_finset_nonsimple hX h4 hu hz
  rw [← hSN, Set.ncard_coe_finset, hS4]

/-- **Part (a)**: at `(u, z) = (2, 6)` every nonsimple vertex `w` has label
`(α_w, β_w) = (1, 2)`, and its neighbours along edges of defect `1` are the other three nonsimple
vertices. -/
theorem label_of_mem_nonsimple (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hu : charge X = 2) (hz : flagDefect X = 6) {w : E}
    (hw : w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}) :
    degreeExcess X w = 1 ∧ facetExcess X w = 2 ∧
      {x | IsEdge X w x ∧ edgeDefect X (segment ℝ w x) = 1} =
        {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0} \ {w} := by
  obtain ⟨S, -, hSN, hl, hE, h0⟩ := exists_finset_nonsimple hX h4 hu hz
  rw [← hSN] at hw ⊢
  refine ⟨(hl w hw).1, (hl w hw).2, Set.ext fun x ↦ ⟨fun hx ↦ ⟨?_, fun h ↦ ?_⟩,
    fun hx ↦ hE w hw x hx.1 (Ne.symm hx.2)⟩⟩
  · by_contra hxS
    have h := h0 w x hx.1 (Or.inr hxS)
    rw [hx.2] at h
    exact one_ne_zero h
  · exact (isEdge_iff_isFaceOf_segment.1 hx.1).1 (mem_singleton_iff.1 h).symm

/-- A labelling `N = {p, q, a, b}` of the nonsimple vertices satisfying the hypotheses (D) of
the diamond lemma. -/
private theorem exists_diamond_nonsimple (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6) :
    ∃ p q a b : E, {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0} = {p, q, a, b} ∧
      p ∈ extremePoints ℝ X ∧ q ∈ extremePoints ℝ X ∧
      (degreeExcess X p = 1 ∧ facetExcess X p = 2) ∧
      (degreeExcess X q = 1 ∧ facetExcess X q = 2) ∧
      {w | IsEdge X p w ∧ edgeDefect X (segment ℝ p w) = 1} = {q, a, b} ∧
      {w | IsEdge X q w ∧ edgeDefect X (segment ℝ q w) = 1} = {p, a, b} := by
  classical
  obtain ⟨S, hS4, hSN, -⟩ := exists_finset_nonsimple hX h4 hu hz
  obtain ⟨p, T, hpT, rfl, hT3⟩ := Finset.card_eq_succ.1 hS4
  obtain ⟨q, a, b, hqa, hqb, hab, rfl⟩ := Finset.card_eq_three.1 hT3
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpT
  obtain ⟨hpq, hpa, hpb⟩ := hpT
  have hN : {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0} = {p, q, a, b} := by
    rw [← hSN]
    push_cast
    rfl
  have hpN : p ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0} := by rw [hN]; simp
  have hqN : q ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0} := by rw [hN]; simp
  obtain ⟨hlp1, hlp2, hEp⟩ := label_of_mem_nonsimple hX h4 hu hz hpN
  obtain ⟨hlq1, hlq2, hEq⟩ := label_of_mem_nonsimple hX h4 hu hz hqN
  refine ⟨p, q, a, b, hN, hpN.1, hqN.1, ⟨hlp1, hlp2⟩, ⟨hlq1, hlq2⟩, ?_, ?_⟩
  · rw [hEp, hN, Set.insert_sdiff_self_of_notMem (by simp [hpq, hpa, hpb])]
  · rw [hEq, hN, Set.insert_comm, Set.insert_sdiff_self_of_notMem
      (by simp [Ne.symm hpq, hqa, hqb])]

/-- **Part (a)**: at `(u, z) = (2, 6)`, `X ∩ aff N = conv N` for the set `N` of
nonsimple vertices. -/
theorem inter_affineSpan_nonsimple (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hu : charge X = 2) (hz : flagDefect X = 6) :
    X ∩ affineSpan ℝ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0} =
      convexHull ℝ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0} := by
  obtain ⟨p, q, a, b, hN, hp, hq, hlp, hlq, hEp, hEq⟩ := exists_diamond_nonsimple hX h4 hu hz
  rw [hN]
  exact inter_affineSpan_diamond hX h4 hp hq hlp hlq hEp hEq

/-- **Part (a)**: the vertices of `conv N` are the points of `N`. A vertex of `X`
lying in `conv N ⊆ X` is a vertex of `conv N`. -/
theorem extremePoints_convexHull_nonsimple (hX : PolytopeSet X) :
    extremePoints ℝ (convexHull ℝ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}) =
      {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0} := by
  refine Subset.antisymm extremePoints_convexHull_subset fun w hw ↦ ?_
  have hsub : convexHull ℝ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0} ⊆ X :=
    convexHull_min (fun v hv ↦ extremePoints_subset hv.1) hX.convex
  exact inter_extremePoints_subset_extremePoints_of_subset hsub
    ⟨subset_convexHull ℝ _ hw, hw.1⟩

/-- **Part (a)**: at `(u, z) = (2, 6)` the four nonsimple vertices are affinely
independent, so their affine span has dimension `3`. -/
theorem finrank_vectorSpan_nonsimple (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hu : charge X = 2) (hz : flagDefect X = 6) :
    finrank ℝ (vectorSpan ℝ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}) = 3 := by
  obtain ⟨p, q, a, b, hN, hp, hq, hlp, hlq, hEp, hEq⟩ := exists_diamond_nonsimple hX h4 hu hz
  have h := (affineIndependent_diamond hX h4 hp hq hlp hlq hEp hEq).finrank_vectorSpan
    (n := 3) (by simp)
  have hrange : Set.range ![p, q, a, b] = {p, q, a, b} := by
    simp only [Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union]
  rwa [hrange, ← hN] at h

/-- **Part (a)**: at `(u, z) = (2, 6)` every face of `X` containing all nonsimple
vertices is `X`. -/
theorem eq_of_nonsimple_subset (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hu : charge X = 2) (hz : flagDefect X = 6) (K : Face X)
    (hK : {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0} ⊆ (K : Set E)) : (K : Set E) = X := by
  obtain ⟨p, q, a, b, hN, hp, hq, hlp, hlq, hEp, hEq⟩ := exists_diamond_nonsimple hX h4 hu hz
  rw [hN] at hK
  exact eq_of_diamond_subset hX h4 hp hq hlp hlq hEp hEq K hK

/-- The set of nonsimple vertices is nonempty at `(u, z) = (2, 6)`. -/
private theorem nonempty_nonsimple (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hu : charge X = 2) (hz : flagDefect X = 6) :
    {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}.Nonempty :=
  Set.nonempty_of_ncard_ne_zero (by rw [ncard_nonsimple_of_flagDefect_eq_six hX h4 hu hz]; norm_num)

/-! ### (b): the cutting hyperplane -/

/-- A functional equal to `δ` on a set `S` vanishes on `vectorSpan ℝ S`. -/
private theorem vectorSpan_le_ker {S : Set E} {g : Module.Dual ℝ E} {δ : ℝ}
    (hg : ∀ w ∈ S, g w = δ) : vectorSpan ℝ S ≤ LinearMap.ker g := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  simp [hg x hx, hg y hy]

/-- **Part (b)**, existence: at `(u, z) = (2, 6)` there are a functional `g` and
`δ ∈ ℝ` with `g = δ` on the nonsimple vertices and `g` not constant on `X`. Since
`dim aff N = 3 < 4 = dim X`, some vector of `vectorSpan X` is not in `vectorSpan N`, and a
functional vanishing on `vectorSpan N` is nonzero there. -/
theorem exists_cut_of_flagDefect_eq_six (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6) :
    ∃ (g : Module.Dual ℝ E) (δ : ℝ),
      (∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ) ∧ ∃ x ∈ X, g x ≠ δ := by
  set N := {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0} with hNdef
  have h3 : finrank ℝ (vectorSpan ℝ N) = 3 := finrank_vectorSpan_nonsimple hX h4 hu hz
  have : FiniteDimensional ℝ (vectorSpan ℝ N) := Module.finite_of_finrank_pos (by omega)
  have hnle : ¬ vectorSpan ℝ X ≤ vectorSpan ℝ N := fun h ↦ by
    have := Submodule.finrank_mono h
    omega
  obtain ⟨v, hvX, hvN⟩ := IsConcreteLE.not_le_iff_exists.1 hnle
  obtain ⟨g, hgv, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hvN inferInstance
  have hg0 : ∀ y ∈ vectorSpan ℝ N, g y = 0 := fun y hy ↦ by
    have h : g y ∈ Submodule.map g (vectorSpan ℝ N) := Submodule.mem_map_of_mem hy
    rw [hmap] at h
    exact (Submodule.mem_bot ℝ).1 h
  obtain ⟨p, hp⟩ := nonempty_nonsimple hX h4 hu hz
  refine ⟨g, g p, fun w hw ↦ ?_, ?_⟩
  · have h := hg0 (w -ᵥ p) (vsub_mem_vectorSpan ℝ hw hp)
    rwa [vsub_eq_sub, map_sub, sub_eq_zero] at h
  · by_contra hcon
    push Not at hcon
    exact hgv (vectorSpan_le_ker hcon hvX)

section Cut

variable {g : Module.Dual ℝ E} {δ : ℝ}

/-- **Part (b)**: at `(u, z) = (2, 6)`, for `g = δ` on the nonsimple vertices and
`g` not constant on `X`, the hyperplane `{g = δ}` meets `X` in `conv N`. Inside `vectorSpan X`, the
kernel of `g` is a proper subspace containing `vectorSpan N`, of dimension `3`; so the two are
equal, `{g = δ}` meets `aff X` in `aff N`, and `X ∩ aff N = conv N` by (a). -/
theorem inter_hyperplane_of_flagDefect_eq_six (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) :
    X ∩ {x | g x = δ} = convexHull ℝ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0} := by
  set N := {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0} with hNdef
  rw [← inter_affineSpan_nonsimple hX h4 hu hz]
  obtain ⟨p, hp⟩ := nonempty_nonsimple hX h4 hu hz
  have hpX : p ∈ X := extremePoints_subset hp.1
  have hNX : N ⊆ X := fun w hw ↦ extremePoints_subset hw.1
  have : FiniteDimensional ℝ (vectorSpan ℝ X) := Module.finite_of_finrank_pos (by omega)
  have hNW : vectorSpan ℝ N ≤ vectorSpan ℝ X ⊓ LinearMap.ker g :=
    le_inf (vectorSpan_mono ℝ hNX) (vectorSpan_le_ker hgN)
  have hWlt : vectorSpan ℝ X ⊓ LinearMap.ker g < vectorSpan ℝ X := by
    refine lt_of_le_of_ne inf_le_left fun h ↦ ?_
    obtain ⟨x, hx, hgx⟩ := hgX
    have hmem : x -ᵥ p ∈ vectorSpan ℝ X ⊓ LinearMap.ker g := by
      rw [h]
      exact vsub_mem_vectorSpan ℝ hx hpX
    have h0 : g (x - p) = 0 := hmem.2
    rw [map_sub, hgN p hp, sub_eq_zero] at h0
    exact hgx h0
  have hlt := Submodule.finrank_lt_finrank_of_lt hWlt
  have hmono := Submodule.finrank_mono hNW
  rw [finrank_vectorSpan_nonsimple hX h4 hu hz] at hmono
  have heq : vectorSpan ℝ N = vectorSpan ℝ X ⊓ LinearMap.ker g :=
    Submodule.eq_of_le_of_finrank_eq hNW (by rw [finrank_vectorSpan_nonsimple hX h4 hu hz]; omega)
  ext x
  refine ⟨fun ⟨hx, hgx⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hxA⟩ ↦ ⟨hx, ?_⟩⟩
  · have hmem : x -ᵥ p ∈ vectorSpan ℝ N := by
      rw [heq]
      refine ⟨vsub_mem_vectorSpan ℝ hx hpX, ?_⟩
      change g (x - p) = 0
      rw [map_sub, hgx, hgN p hp, sub_self]
    have h := AffineSubspace.vadd_mem_of_mem_direction
      ((direction_affineSpan ℝ N).symm ▸ hmem) (subset_affineSpan ℝ N hp)
    rwa [vsub_vadd] at h
  · have hmem := AffineSubspace.vsub_mem_direction hxA (subset_affineSpan ℝ N hp)
    rw [direction_affineSpan] at hmem
    have h0 : g (x - p) = 0 := vectorSpan_le_ker hgN hmem
    rw [map_sub, hgN p hp, sub_eq_zero] at h0
    exact h0

/-- **Part (b)**: at `(u, z) = (2, 6)`, for `g = δ` on the nonsimple vertices and
`g` not constant on `X`, the vertices of `X` on `{g = δ}` are exactly the nonsimple vertices. -/
theorem extremePoints_inter_hyperplane_of_flagDefect_eq_six (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) :
    extremePoints ℝ X ∩ {x | g x = δ} = {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0} := by
  refine Subset.antisymm (fun v hv ↦ ?_) fun w hw ↦ ⟨hw.1, hgN w hw⟩
  have hvΔ : v ∈ X ∩ {x | g x = δ} := ⟨extremePoints_subset hv.1, hv.2⟩
  rw [inter_hyperplane_of_flagDefect_eq_six hX h4 hu hz hgN hgX] at hvΔ
  have hsub : convexHull ℝ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0} ⊆ X :=
    convexHull_min (fun v hv ↦ extremePoints_subset hv.1) hX.convex
  exact extremePoints_convexHull_subset
    (inter_extremePoints_subset_extremePoints_of_subset hsub ⟨hvΔ, hv.1⟩)

/-- **Part (b)**: at `(u, z) = (2, 6)`, for `g = δ` on the nonsimple vertices and
`g` not constant on `X`, some vertex of `X` lies strictly above `{g = δ}`. Otherwise `g ≤ δ` on
`X`, so `g` is maximal on `X` at the nonsimple vertices; the face of `X` where `g` is maximal
contains them, hence is `X`, and `g = δ` on `X`. -/
theorem exists_extremePoints_lt_of_flagDefect_eq_six (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) : ∃ w ∈ extremePoints ℝ X, δ < g w := by
  by_contra hcon
  push Not at hcon
  have hle : ∀ x ∈ X, g x ≤ δ := fun x hx ↦ by
    rw [← hX.convexHull_extremePoints] at hx
    exact convexHull_min (fun w hw ↦ hcon w hw) (convex_halfSpace_le g.isLinear δ) hx
  obtain ⟨p, hp⟩ := nonempty_nonsimple hX h4 hu hz
  let K : Face X := ⟨{x ∈ X | ∀ y ∈ X, g y ≤ g x}, isFaceOf_argmax hX.convex g⟩
  have hNK : {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0} ⊆ (K : Set E) := fun w hw ↦
    ⟨extremePoints_subset hw.1, fun y hy ↦ (hle y hy).trans (hgN w hw).ge⟩
  have hKX := eq_of_nonsimple_subset hX h4 hu hz K hNK
  obtain ⟨x, hx, hgx⟩ := hgX
  have hxK : x ∈ (K : Set E) := by
    rw [hKX]
    exact hx
  have hpx : g p ≤ g x := hxK.2 p (extremePoints_subset hp.1)
  rw [hgN p hp] at hpx
  exact hgx (le_antisymm (hle x hx) hpx)

end Cut

end PolytopeSet

end KalaiD5
