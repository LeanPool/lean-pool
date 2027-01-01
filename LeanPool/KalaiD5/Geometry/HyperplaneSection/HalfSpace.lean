/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.Facet
public import LeanPool.KalaiD5.Geometry.HyperplaneSection

/-!
# Halfspace pieces without new vertices

The statements are general: no dimension and no topology.

Let `X` be a polytope in a real vector space, `g` a linear functional and `δ ∈ ℝ`, and write
`H = {g = δ}`, `H⁺ = {δ ≤ g}`, `X⁺ = X ∩ H⁺`, `X⁰ = X ∩ H`. The hypothesis `h0` says that the
section has no new vertices: `X⁰ = conv (V(X) ∩ H)`. A set is *above* `H` if it has a point with
`δ < g`.
* (a) `PolytopeSet.inter_halfSpace_eq_convexHull`, `PolytopeSet.polytopeSet_inter_halfSpace`,
  `PolytopeSet.extremePoints_inter_halfSpace`: `X⁺ = conv (V(X) ∩ H⁺)`, so `X⁺` is a polytope with
  `V(X⁺) = V(X) ∩ H⁺`. A point `x ∈ conv V(X)` with `g x ≥ δ` splits as a point `p` of
  `conv (V ∩ H⁺)` and a point `q` of `conv (V ∩ {g < δ})`; if `q` is really present, `x` lies on
  the segment from `p` to the point where `[p, q]` crosses `H`, and that point is in
  `X⁰ = conv (V ∩ H)` by `h0`. This rebalances the weights by working with two points
  instead;
* (b) `affineSpan_inter_halfSpace`, `Face.rank_inter_halfSpace`,
  `isFaceOf_inter_hyperplane_inter_halfSpace`, `isFaceOf_inter_halfSpace_iff_of_subset`: for a
  convex set `K` above `H`, `aff (K ∩ H⁺) = aff K`; the section `X⁰` is a face of `X⁺`, and a face
  of `X⁺` inside `H` is the same as a face of `X⁰`;
* (c) `PolytopeSet.exists_isFaceOf_inter_halfSpace_eq`, `IsFaceOf.eq_of_inter_halfSpace_eq`: a face
  `Q` of `X⁺` above `H` is `K ∩ H⁺` for a face `K` of `X` above `H`, namely the face of `X`
  through the barycentre of a finite generating set of `Q` (`isFaceOf_setOf_add_smul_sub_mem`),
  and `K` is unique since `K = X ∩ aff K = X ∩ aff (K ∩ H⁺)`;

Parts (d) (the face counts `PolytopeSet.natCard_rank_inter_halfSpace` and
`PolytopeSet.natCard_rank_mem_inter_halfSpace`) and (e) (`PolytopeSet.not_crossing_of_isEdge`) are
in `KalaiD5.Geometry.HyperplaneSection.HalfSpaceCount`. The lower piece is the upper piece for
`(-g, -δ)` and is not stated separately. -/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E} {g : Module.Dual ℝ E} {δ : ℝ}

/-! ### (a): the piece is the hull of the vertices on its side -/

/-- A point of `[p, q]` with `δ ≤ g p`, `g q < δ` and `δ ≤ g x` lies in a convex set `C` that
contains `p` and every point of `[p, q]` on `{g = δ}`: it lies on the segment from `p` to the
point where `[p, q]` crosses `{g = δ}`. -/
private theorem mem_of_mem_segment_of_crossing {C : Set E} (hC : Convex ℝ C) {p q x : E}
    (hp : p ∈ C) (hgp : δ ≤ g p) (hgq : g q < δ) (hx : x ∈ segment ℝ p q) (hgx : δ ≤ g x)
    (hz : ∀ z ∈ segment ℝ p q, g z = δ → z ∈ C) : x ∈ C := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hx
  have hpq : 0 < g p - g q := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (g p - δ) / (g p - g q) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := ht ▸ div_nonneg (by linarith) hpq.le
  have ht1 : t ≤ 1 := ht ▸ (div_le_one hpq).2 (by linarith)
  have hgl : ∀ r : ℝ, g (AffineMap.lineMap p q r) = g p + r * (g q - g p) := fun r ↦ by
    simp [AffineMap.lineMap_apply, map_add, map_smul]
    ring
  have htg : g p + t * (g q - g p) = δ := by
    rw [ht]
    field_simp
    ring
  have hz' : AffineMap.lineMap p q t ∈ C :=
    hz _ (by rw [segment_eq_image_lineMap]; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩) (by rw [hgl, htg])
  rw [hgl] at hgx
  have hst : s ≤ t := by
    rw [ht, le_div_iff₀ hpq]
    nlinarith
  rcases ht0.eq_or_lt with h0 | h0
  · have hs : s = 0 := le_antisymm (h0 ▸ hst) hs0
    subst hs
    simpa using hp
  · have := hC.lineMap_mem hp hz' (t := s / t) ⟨div_nonneg hs0 ht0, (div_le_one h0).2 hst⟩
    convert this using 1
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_sub]
    have h : s / t * t = s := div_mul_cancel₀ s h0.ne'
    linear_combination (norm := module) h • (p - q)

namespace PolytopeSet

/-- If the section `X ∩ {g = δ}` of the polytope `X` has no
vertices other than vertices of `X`, then the closed halfspace piece `X ∩ {δ ≤ g}` is the convex
hull of the vertices of `X` that it contains. -/
theorem inter_halfSpace_eq_convexHull (hX : PolytopeSet X)
    (h0 : X ∩ {x | g x = δ} = convexHull ℝ (extremePoints ℝ X ∩ {x | g x = δ})) :
    X ∩ {x | δ ≤ g x} = convexHull ℝ (extremePoints ℝ X ∩ {x | δ ≤ g x}) := by
  have hXc := hX.convex
  have hH : Convex ℝ {x : E | δ ≤ g x} := convex_halfSpace_ge g.isLinear δ
  refine Subset.antisymm ?_ (convexHull_min
    (inter_subset_inter_left _ extremePoints_subset) (hXc.inter hH))
  rintro x ⟨hxX, hgx⟩
  set V := extremePoints ℝ X with hV
  set A := V ∩ {x | δ ≤ g x} with hA
  set B := V ∩ {x | g x < δ} with hB
  have hVAB : V = A ∪ B :=
    Subset.antisymm (fun v hv ↦ (le_or_gt δ (g v)).imp (fun h ↦ ⟨hv, h⟩) (fun h ↦ ⟨hv, h⟩))
      (union_subset inter_subset_left inter_subset_left)
  have hxV : x ∈ convexHull ℝ V := hX.convexHull_extremePoints.symm ▸ hxX
  rcases B.eq_empty_or_nonempty with hBe | hBne
  · rw [hVAB, hBe, union_empty] at hxV
    exact hxV
  rcases A.eq_empty_or_nonempty with hAe | hAne
  · rw [hVAB, hAe, empty_union] at hxV
    have : convexHull ℝ B ⊆ {x : E | g x < δ} :=
      convexHull_min (fun v hv ↦ hv.2) (convex_halfSpace_lt g.isLinear δ)
    have h1 : g x < δ := this hxV
    have h2 : δ ≤ g x := hgx
    exact absurd h2 (not_le.2 h1)
  rw [hVAB, convexHull_union hAne hBne, mem_convexJoin] at hxV
  obtain ⟨p, hp, q, hq, hxpq⟩ := hxV
  have hA_sub : A ⊆ {v | δ ≤ g v} := fun _ hv ↦ hv.2
  have hB_sub : B ⊆ {v | g v < δ} := fun _ hv ↦ hv.2
  have hgp : δ ≤ g p := convexHull_min hA_sub hH hp
  have hgq : g q < δ := convexHull_min hB_sub (convex_halfSpace_lt g.isLinear δ) hq
  refine mem_of_mem_segment_of_crossing (convex_convexHull ℝ _) hp hgp hgq hxpq hgx ?_
  intro z hz hgz
  have hpX : p ∈ X := by
    rw [← hX.convexHull_extremePoints]
    exact convexHull_mono inter_subset_left hp
  have hqX : q ∈ X := by
    rw [← hX.convexHull_extremePoints]
    exact convexHull_mono inter_subset_left hq
  have hzX : z ∈ X ∩ {x | g x = δ} := ⟨hXc.segment_subset hpX hqX hz, hgz⟩
  rw [h0] at hzX
  have hsub : extremePoints ℝ X ∩ {x | g x = δ} ⊆ A := fun v hv ↦ ⟨hv.1, le_of_eq hv.2.symm⟩
  exact convexHull_mono hsub hzX

/-- Under the no-new-vertices hypothesis `h0`, the halfspace piece
`X ∩ {δ ≤ g}` of the polytope `X` is a polytope. -/
theorem polytopeSet_inter_halfSpace (hX : PolytopeSet X)
    (h0 : X ∩ {x | g x = δ} = convexHull ℝ (extremePoints ℝ X ∩ {x | g x = δ})) :
    PolytopeSet (X ∩ {x | δ ≤ g x}) :=
  ⟨(hX.extremePoints_finite.inter_of_left _).toFinset, by
    rw [Set.Finite.coe_toFinset]
    exact hX.inter_halfSpace_eq_convexHull h0⟩

/-- Under the no-new-vertices hypothesis `h0`, the vertices of the
halfspace piece `X ∩ {δ ≤ g}` are the vertices of `X` that lie in it. -/
theorem extremePoints_inter_halfSpace (hX : PolytopeSet X)
    (h0 : X ∩ {x | g x = δ} = convexHull ℝ (extremePoints ℝ X ∩ {x | g x = δ})) :
    extremePoints ℝ (X ∩ {x | δ ≤ g x}) = extremePoints ℝ X ∩ {x | δ ≤ g x} := by
  have h := hX.inter_halfSpace_eq_convexHull h0
  refine Subset.antisymm (fun v hv ↦ ?_) (fun v hv ↦ ?_)
  · rw [h] at hv
    exact extremePoints_convexHull_subset hv
  · exact inter_extremePoints_subset_extremePoints_of_subset inter_subset_left
      ⟨⟨hv.1.1, hv.2⟩, hv.1⟩

end PolytopeSet

/-! ### (b): faces of the piece -/

/-- If a convex set `K` has a point strictly above `{g = δ}`, then the affine span of `K ∩ {δ ≤ g}`
is that of `K`: a point `x` of `K` below the hyperplane lies on the line through `y ∈ K` above it
and the point `y + t (x - y) ∈ K` for small `t > 0`, which is still above. -/
theorem affineSpan_inter_halfSpace {K : Set E} (hK : Convex ℝ K) (hup : ∃ y ∈ K, δ < g y) :
    affineSpan ℝ (K ∩ {x | δ ≤ g x}) = affineSpan ℝ K := by
  obtain ⟨y, hyK, hgy⟩ := hup
  refine le_antisymm (affineSpan_mono ℝ inter_subset_left) (affineSpan_le.2 fun x hxK ↦ ?_)
  by_cases hgx : δ ≤ g x
  · exact subset_affineSpan ℝ _ ⟨hxK, hgx⟩
  push Not at hgx
  have hgt : 0 < g y - g x := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (g y - δ) / (2 * (g y - g x)) := ⟨_, rfl⟩
  have ht0 : 0 < t := ht ▸ div_pos (by linarith) (by linarith)
  have ht1 : t ≤ 1 := ht ▸ (div_le_one (by linarith)).2 (by linarith)
  have hyt : AffineMap.lineMap y x t ∈ K ∩ {x | δ ≤ g x} := by
    refine ⟨hK.lineMap_mem hyK hxK ⟨ht0.le, ht1⟩, ?_⟩
    have h1 : g (AffineMap.lineMap y x t) = g y + t * (g x - g y) := by
      simp [AffineMap.lineMap_apply]
      ring
    have h2 : t * (2 * (g y - g x)) = g y - δ := by
      rw [ht]
      field_simp
    change δ ≤ g (AffineMap.lineMap y x t)
    nlinarith
  have hy' : y ∈ K ∩ {x | δ ≤ g x} := ⟨hyK, hgy.le⟩
  have hmem := affineSpan_pair_le_of_mem_of_mem (k := ℝ) (subset_affineSpan ℝ _ hy')
    (subset_affineSpan ℝ _ hyt) (AffineMap.lineMap_mem_affineSpan_pair (1 / t) y
      (AffineMap.lineMap y x t))
  have hx' : AffineMap.lineMap y (AffineMap.lineMap y x t) (1 / t) = x := by
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_sub]
    have h : 1 / t * t = 1 := one_div_mul_cancel ht0.ne'
    linear_combination (norm := module) h • (x - y)
  exact SetLike.mem_coe.2 (hx' ▸ hmem)

/-- A face `K` of `X` above `{g = δ}` and the face `K'` of
`X ∩ {δ ≤ g}` with underlying set `K ∩ {δ ≤ g}` have the same rank, since they have the same affine
span. -/
theorem Face.rank_inter_halfSpace (K : Face X) (K' : Face (X ∩ {x | δ ≤ g x}))
    (hup : ∃ y ∈ (K : Set E), δ < g y) (hK' : (K' : Set E) = (K : Set E) ∩ {x | δ ≤ g x}) :
    K'.rank = K.rank := by
  unfold Face.rank
  rw [hK', affineSpan_inter_halfSpace (K := (K : Set E)) K.isFaceOf.convex hup]

/-- A convex combination of two points on or above `{g = δ}` that lies on `{g = δ}` has both
points on it. -/
private theorem apply_eq_of_mem_openSegment {x₁ x₂ x : E} (h₁ : δ ≤ g x₁) (h₂ : δ ≤ g x₂)
    (hx : g x = δ) (hxs : x ∈ openSegment ℝ x₁ x₂) : g x₁ = δ ∧ g x₂ = δ := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hxs
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hx
  have hd : (a + b) * δ = δ := by rw [hab, one_mul]
  have e₁ : 0 ≤ a * (g x₁ - δ) := mul_nonneg ha.le (by linarith)
  have e₂ : 0 ≤ b * (g x₂ - δ) := mul_nonneg hb.le (by linarith)
  have f₁ : a * (g x₁ - δ) = 0 := by linarith
  have f₂ : b * (g x₂ - δ) = 0 := by linarith
  exact ⟨by linarith [(mul_eq_zero.1 f₁).resolve_left ha.ne'],
    by linarith [(mul_eq_zero.1 f₂).resolve_left hb.ne']⟩

/-- The section `X ∩ {g = δ}` of a convex set `X` is a face of
`X ∩ {δ ≤ g}`. -/
theorem isFaceOf_inter_hyperplane_inter_halfSpace (hX : Convex ℝ X) :
    IsFaceOf (X ∩ {x | g x = δ}) (X ∩ {x | δ ≤ g x}) :=
  by
  refine ⟨hX.inter (convex_hyperplane g.isLinear δ),
    ⟨inter_subset_inter_right _ fun _ hx ↦ le_of_eq hx.symm, ?_⟩⟩
  intro x₁ hx₁ x₂ hx₂ x hx hxs
  have h := apply_eq_of_mem_openSegment hx₁.2 hx₂.2 hx.2 hxs
  exact ⟨hx₁.1, h.1⟩

/-- A subset `Q` of `{g = δ}` is a face of `X ∩ {δ ≤ g}` iff it is a
face of the section `X ∩ {g = δ}`. -/
theorem isFaceOf_inter_halfSpace_iff_of_subset (hX : Convex ℝ X) {Q : Set E}
    (hQ : Q ⊆ {x | g x = δ}) :
    IsFaceOf Q (X ∩ {x | δ ≤ g x}) ↔ IsFaceOf Q (X ∩ {x | g x = δ}) := by
  have h0 := isFaceOf_inter_hyperplane_inter_halfSpace (g := g) (δ := δ) hX
  refine ⟨fun hQf ↦ hQf.of_subset h0 fun x hx ↦ ⟨(hQf.isExtreme.subset hx).1, hQ hx⟩,
    fun hQf ↦ hQf.trans h0⟩

/-! ### (c): faces above the hyperplane are determined by their traces -/

/-- A face `K₁` of `X` above `{g = δ}` is determined by its trace
`K₁ ∩ {δ ≤ g}` among the faces of `X`, since `K = X ∩ aff K = X ∩ aff (K ∩ {δ ≤ g})`. Neither a
polytope hypothesis nor the no-new-vertices hypothesis is needed. -/
theorem IsFaceOf.eq_of_inter_halfSpace_eq {K₁ K₂ : Set E} (h₁ : IsFaceOf K₁ X)
    (h₂ : IsFaceOf K₂ X) (hup : ∃ y ∈ K₁, δ < g y)
    (h : K₁ ∩ {x | δ ≤ g x} = K₂ ∩ {x | δ ≤ g x}) : K₁ = K₂ := by
  have hup₂ : ∃ y ∈ K₂, δ < g y := by
    obtain ⟨y, hy, hgy⟩ := hup
    have : y ∈ K₂ ∩ {x | δ ≤ g x} := h ▸ ⟨hy, hgy.le⟩
    exact ⟨y, this.1, hgy⟩
  have hspan : affineSpan ℝ K₁ = affineSpan ℝ K₂ := by
    rw [← affineSpan_inter_halfSpace h₁.convex hup, ← affineSpan_inter_halfSpace h₂.convex hup₂,
      h]
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · exact h₂.mem_of_mem_affineSpan (h₁.isExtreme.subset hx) (hspan ▸ subset_affineSpan ℝ _ hx)
  · exact h₁.mem_of_mem_affineSpan (h₂.isExtreme.subset hx) (hspan ▸ subset_affineSpan ℝ _ hx)

/-- If `δ < g b`, some point `b + s (y - b)` with `0 < s ≤ 1` of the segment from `b` towards `y`
has `δ ≤ g`: take `s = 1` if `y` is already on or above `{g = δ}`, and otherwise the crossing
parameter. -/
private theorem exists_lineMap_apply_ge {b : E} (y : E) (hb : δ < g b) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ δ ≤ g (AffineMap.lineMap b y s) := by
  by_cases hy : δ ≤ g y
  · exact ⟨1, one_pos, le_rfl, by simpa using hy⟩
  push Not at hy
  have hpos : 0 < g b - g y := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (g b - δ) / (g b - g y) := ⟨_, rfl⟩
  refine ⟨s, hs ▸ div_pos (by linarith) hpos, hs ▸ (div_le_one hpos).2 (by linarith), ?_⟩
  have h : s * (g b - g y) = g b - δ := by rw [hs]; field_simp
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub,
    smul_eq_mul]
  linarith

namespace PolytopeSet

/-- Under the no-new-vertices hypothesis `h0`, a face `Q` of
`X ∩ {δ ≤ g}` above `{g = δ}` is the trace `K ∩ {δ ≤ g}` of a face `K` of `X` above `{g = δ}`.
With `b` the barycentre of a finite generating set of `Q`, `K` is the face
`{x ∈ X | b + ε (b - x) ∈ X for some ε > 0}` of `X` through `b`. -/
theorem exists_isFaceOf_inter_halfSpace_eq (hX : PolytopeSet X)
    (h0 : X ∩ {x | g x = δ} = convexHull ℝ (extremePoints ℝ X ∩ {x | g x = δ})) {Q : Set E}
    (hQ : IsFaceOf Q (X ∩ {x | δ ≤ g x})) (hup : ∃ y ∈ Q, δ < g y) :
    ∃ K, IsFaceOf K X ∧ (∃ y ∈ K, δ < g y) ∧ K ∩ {x | δ ≤ g x} = Q := by
  obtain ⟨S, hS⟩ := hQ.polytopeSet (hX.polytopeSet_inter_halfSpace h0)
  have hQX : Q ⊆ X ∩ {x | δ ≤ g x} := hQ.isExtreme.subset
  have hSQ : (S : Set E) ⊆ Q := hS ▸ subset_convexHull ℝ _
  obtain ⟨y, hyQ, hgy⟩ := hup
  have hSup : ∃ v ∈ S, δ < g v := by
    by_contra hcon
    push Not at hcon
    have hle : convexHull ℝ (S : Set E) ⊆ {x | g x ≤ δ} :=
      convexHull_min (fun v hv ↦ hcon v hv) (convex_halfSpace_le g.isLinear δ)
    have h1 : g y ≤ δ := hle (hS ▸ hyQ)
    exact absurd h1 (not_le.2 hgy)
  obtain ⟨v₀, hv₀, hgv₀⟩ := hSup
  have hr : 0 < (S.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 ⟨v₀, hv₀⟩)
  set r : ℝ := (S.card : ℝ) with hrdef
  have hrinv : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
  have hsum : ∑ _v ∈ S, r⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm, inv_mul_cancel₀ hr.ne']
  -- the barycentre of `S`
  have hbQ : r⁻¹ • ∑ v ∈ S, v ∈ Q := by
    rw [Finset.smul_sum]
    exact hQ.convex.sum_mem (fun _ _ ↦ inv_nonneg.2 hr.le) hsum fun v hv ↦ hSQ hv
  set b : E := r⁻¹ • ∑ v ∈ S, v with hb
  have hbX : b ∈ X := (hQX hbQ).1
  have hgb : δ < g b := by
    have hlt : ∑ _v ∈ S, δ < ∑ v ∈ S, g v :=
      Finset.sum_lt_sum (fun v hv ↦ (hQX (hSQ hv)).2) ⟨v₀, hv₀, hgv₀⟩
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    rw [hb, map_smul, map_sum, smul_eq_mul]
    calc δ = r⁻¹ * (r * δ) := by rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
      _ < r⁻¹ * ∑ v ∈ S, g v := mul_lt_mul_of_pos_left hlt (inv_pos.2 hr)
  refine ⟨_, isFaceOf_setOf_add_smul_sub_mem hX.convex b,
    ⟨b, ⟨hbX, 1, one_pos, by simpa using hbX⟩, hgb⟩, Subset.antisymm ?_ fun x hxQ ↦ ?_⟩
  · -- `K ∩ {δ ≤ g} ⊆ Q`
    rintro x ⟨⟨hxX, ε, hε, hyX⟩, hgx⟩
    obtain ⟨s, hs0, hs1, hgs⟩ := exists_lineMap_apply_ge (g := g) (b + ε • (b - x)) hgb
    have hy'X : AffineMap.lineMap b (b + ε • (b - x)) s ∈ X :=
      hX.convex.lineMap_mem hbX hyX ⟨hs0.le, hs1⟩
    have hu : 0 < s * ε := mul_pos hs0 hε
    refine hQ.isExtreme.left_mem_of_mem_openSegment (x := x)
      (y := AffineMap.lineMap b (b + ε • (b - x)) s) ⟨hxX, hgx⟩ ⟨hy'X, hgs⟩ hbQ
      ⟨s * ε / (1 + s * ε), 1 / (1 + s * ε), by positivity, by positivity, by field_simp; ring, ?_⟩
    have hc : (1 + s * ε)⁻¹ * (1 + s * ε) = 1 := inv_mul_cancel₀ (by positivity)
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_sub, div_eq_mul_inv,
      one_mul]
    linear_combination (norm := module) hc • b
  · -- `Q ⊆ K ∩ {δ ≤ g}`
    refine ⟨⟨(hQX hxQ).1, r⁻¹, inv_pos.2 hr, ?_⟩, (hQX hxQ).2⟩
    obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 (hS ▸ hxQ)
    have hw : ∀ v ∈ S, w v ≤ 1 := fun v hv ↦ hw1 ▸ Finset.single_le_sum hw0 hv
    have hcomb : b + r⁻¹ • (b - x) =
        ∑ v ∈ S, (r⁻¹ * (1 + r⁻¹) - r⁻¹ * w v) • v := by
      have h : ∑ v ∈ S, (r⁻¹ * (1 + r⁻¹) - r⁻¹ * w v) • v =
          (r⁻¹ * (1 + r⁻¹)) • ∑ v ∈ S, v - r⁻¹ • ∑ v ∈ S, w v • v := by
        rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ ↦ by module
      rw [h, hwx, hb]
      module
    have hcsum : ∑ v ∈ S, (r⁻¹ * (1 + r⁻¹) - r⁻¹ * w v) = 1 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hw1]
      field_simp
      ring
    rw [hcomb]
    exact (hQX (hQ.convex.sum_mem
      (fun v hv ↦ by nlinarith [hw v hv, inv_pos.2 hr, mul_pos (inv_pos.2 hr) (inv_pos.2 hr)])
      hcsum fun v hv ↦ hSQ hv)).1

end PolytopeSet

end KalaiD5
