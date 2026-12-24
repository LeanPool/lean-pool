/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.FullDifference

/-!
# A centrally symmetric full facet gives a prism

Let `Q` be a centred centrally symmetric polytope, `F` a full facet of `Q`, and suppose the facet is
geometrically centrally symmetric: `F = c + R` for some `c` and some `R = -R`. This hypothesis is
not derived from face counts here.

* `mem_of_eq_vadd_of_neg_eq`: a nonempty convex `F = c + R` with `R = -R` contains `c`.
* `CentralAt.eq_add_segment_of_isFullFacet`: `Q = R + [-c, c]`, with no full-dimensionality
  hypothesis.
* `CentralAt.exists_linearEquiv_prism_of_isFullFacet`: for full-dimensional `Q` and the facet
  functional `φ`, `φ c = 1`, `R ⊆ ker φ`, and `normalFormEquiv` with `p = c` maps `R × [-1, 1]`
  onto `Q`.
* `CentralAt.prismBase_of_isFullFacet`: the base `R ⊆ ker φ` is a full-dimensional centred
  centrally symmetric polytope in `ker φ`.

`FiniteDimensional ℝ E` is derived from `PolytopeSet Q` and `FullDim Q`, not assumed. No reference
to the dimension-five ambient space.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A nonempty convex set `F = c + R` with `R = -R` contains `c`: it is the midpoint
`½ (c + r) + ½ (c - r)` of two of its points. -/
theorem mem_of_eq_vadd_of_neg_eq {F R : Set E} {c : E} (hF : Convex ℝ F) (hne : F.Nonempty)
    (hR : -R = R) (h : F = c +ᵥ R) : c ∈ F := by
  obtain ⟨x, hx⟩ := hne
  rw [h, mem_vadd_set] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  have hr' : -r ∈ R := by rw [← hR]; exact neg_mem_neg.2 hr
  have h1 : c +ᵥ r ∈ F := h ▸ vadd_mem_vadd_set hr
  have h2 : c +ᵥ -r ∈ F := h ▸ vadd_mem_vadd_set hr'
  have hmid := hF h1 h2 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  convert hmid using 1
  simp only [vadd_eq_add, smul_add]
  module

variable {Q : Set E}

/-- The ambient space of a full-dimensional polytope is finite-dimensional: its vector span is. -/
private theorem PolytopeSet.finiteDimensional_of_fullDim (hQ : PolytopeSet Q) (hfull : FullDim Q) :
    FiniteDimensional ℝ E := by
  have hne := hfull.nonempty
  have := hQ.finiteDimensional_vectorSpan
  rw [FullDim, ← AffineSubspace.direction_eq_top_iff_of_nonempty
    ((affineSpan_nonempty ℝ).2 hne), direction_affineSpan] at hfull
  rw [hfull] at this
  exact Module.Finite.equiv (Submodule.topEquiv (R := ℝ) (M := E))

omit [Module ℝ E] in
/-- `-r ∈ R` is the same as `r ∈ R` for a set with `-R = R`. -/
private theorem neg_mem_iff_of_neg_eq {R : Set E} (hR : -R = R) {r : E} : -r ∈ R ↔ r ∈ R := by
  rw [← mem_neg, hR]

omit [Module ℝ E] in
/-- `-F = -c + R` when `F = c + R` and `R = -R`. -/
private theorem neg_eq_vadd_of_eq_vadd {F R : Set E} {c : E} (hR : -R = R) (h : F = c +ᵥ R) :
    -F = -c +ᵥ R := by
  ext x
  rw [mem_neg, h, mem_vadd_set, mem_vadd_set]
  constructor
  · rintro ⟨r, hr, hx⟩
    refine ⟨-r, (neg_mem_iff_of_neg_eq hR).2 hr, ?_⟩
    simp only [vadd_eq_add] at hx ⊢
    rw [← neg_add, hx, neg_neg]
  · rintro ⟨r, hr, hx⟩
    refine ⟨-r, (neg_mem_iff_of_neg_eq hR).2 hr, ?_⟩
    simp only [vadd_eq_add] at hx ⊢
    rw [← hx]
    abel

/-- `R + [-c, c] = ⋃_{t ∈ [-1, 1]} (R + t • c)`. -/
private theorem add_segment_eq (R : Set E) (c : E) :
    R + segment ℝ (-c) c = {x | ∃ r ∈ R, ∃ t ∈ Icc (-1 : ℝ) 1, r + t • c = x} := by
  ext x
  simp only [Set.mem_add, mem_ofPred_eq]
  constructor
  · rintro ⟨r, hr, s, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
    refine ⟨r, hr, b - a, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [smul_neg, sub_smul]
    abel
  · rintro ⟨r, hr, t, ⟨ht1, ht2⟩, rfl⟩
    refine ⟨r, hr, _, ⟨(1 - t) / 2, (1 + t) / 2, by linarith, by linarith, by ring, rfl⟩, ?_⟩
    module

/-- For convex `R`, `conv ((c + R) ∪ (-c + R)) = R + [-c, c]`. -/
private theorem convexHull_vadd_union_eq_add_segment {R : Set E} (hR : Convex ℝ R) (c : E) :
    convexHull ℝ ((c +ᵥ R) ∪ (-c +ᵥ R)) = R + segment ℝ (-c) c := by
  have h : R + segment ℝ (-c) c = convexHull ℝ (R + {-c, c}) := by
    rw [convexHull_add, hR.convexHull_eq, convexHull_pair]
  rw [h]
  congr 1
  ext x
  simp only [mem_union, Set.mem_add, mem_vadd_set, vadd_eq_add, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact ⟨r, hr, c, Or.inr rfl, add_comm _ _⟩
    · exact ⟨r, hr, -c, Or.inl rfl, add_comm _ _⟩
  · rintro ⟨r, hr, s, rfl | rfl, rfl⟩
    · exact Or.inr ⟨r, hr, add_comm _ _⟩
    · exact Or.inl ⟨r, hr, add_comm _ _⟩

/-- A full facet of a full-dimensional polytope is nonempty: `Q` has a vertex, which lies in `F` or
in `-F`. -/
private theorem IsFullFacet.nonempty (hQ : PolytopeSet Q) (hfull : FullDim Q) {F : Face Q}
    (hF : IsFullFacet F) : (F : Set E).Nonempty := by
  obtain ⟨x, hx⟩ := hQ.extremePoints_nonempty hfull.nonempty
  rcases hF.2 hx with hx | hx
  · exact ⟨x, hx⟩
  · exact ⟨-x, hx⟩

section Central

variable (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) {F : Face Q} (hF : IsFullFacet F)
  {c : E} {R : Set E} (hR : -R = R) (hFR : (F : Set E) = c +ᵥ R)

include hQ hc hF hR hFR

/-- A full facet `F = c + R` with `R = -R` makes `Q` the prism `R + [-c, c]`. Here `Q = conv (F ∪
-F)` by
`CentralAt.eq_convexHull_union_neg_of_extremePoints_subset`, `-F = -c + R`, and `R` is convex.
No full-dimensionality hypothesis is needed: for `Q = ∅` both sides are empty. -/
theorem CentralAt.eq_add_segment_of_isFullFacet : Q = R + segment ℝ (-c) c := by
  have hRc : Convex ℝ R := by
    have : Convex ℝ (-c +ᵥ (F : Set E)) := F.isFaceOf.convex.vadd (-c)
    rwa [hFR, vadd_vadd, neg_add_cancel, zero_vadd] at this
  have hQeq : Q = convexHull ℝ ((F : Set E) ∪ -(F : Set E)) :=
    hc.eq_convexHull_union_neg_of_extremePoints_subset hQ F.isFaceOf.isExtreme.subset hF.2
  rw [neg_eq_vadd_of_eq_vadd hR hFR, hFR] at hQeq
  exact hQeq.trans (convexHull_vadd_union_eq_add_segment hRc c)

variable {φ : Module.Dual ℝ E}

/-- **A centrally symmetric full facet gives a prism**: for the
facet functional `φ` of `F = c + R`, `φ c = 1`, `R ⊆ ker φ`, and the normal-form isomorphism
`Ψ (h, t) = h + t • c` (`normalFormEquiv` with `p = c`) maps `R × [-1, 1]` onto `Q`. -/
theorem CentralAt.exists_linearEquiv_prism_of_isFullFacet (hfull : FullDim Q)
    (hFφ : (F : Set E) = {x ∈ Q | φ x = 1}) :
    φ c = 1 ∧ (∀ r ∈ R, φ r = 0) ∧
      ∃ Ψ : (LinearMap.ker φ × ℝ) ≃ₗ[ℝ] E,
        (∀ (h : LinearMap.ker φ) (t : ℝ), Ψ (h, t) = (h : E) + t • c) ∧
        Ψ '' ({h : LinearMap.ker φ | (h : E) ∈ R} ×ˢ Icc (-1 : ℝ) 1) = Q := by
  have hF1 : ∀ x ∈ (F : Set E), φ x = 1 := fun x hx ↦ by rw [hFφ] at hx; exact hx.2
  have hcF : c ∈ (F : Set E) :=
    mem_of_eq_vadd_of_neg_eq F.isFaceOf.convex (hF.nonempty hQ hfull) hR hFR
  have hφc : φ c = 1 := hF1 c hcF
  have hφr : ∀ r ∈ R, φ r = 0 := fun r hr ↦ by
    have h1 := hF1 (c +ᵥ r) (hFR ▸ vadd_mem_vadd_set hr)
    have h2 := hF1 (c +ᵥ -r) (hFR ▸ vadd_mem_vadd_set ((neg_mem_iff_of_neg_eq hR).2 hr))
    simp only [vadd_eq_add, map_add, map_neg] at h1 h2
    linarith
  refine ⟨hφc, hφr, normalFormEquiv hφc, fun h t ↦ rfl, ?_⟩
  rw [hc.eq_add_segment_of_isFullFacet hQ hF hR hFR, add_segment_eq]
  ext x
  constructor
  · rintro ⟨⟨h, t⟩, ⟨hh, ht⟩, rfl⟩
    exact ⟨h, hh, t, ht, rfl⟩
  · rintro ⟨r, hr, t, ht, rfl⟩
    exact ⟨(⟨r, LinearMap.mem_ker.2 (hφr r hr)⟩, t), ⟨hr, ht⟩, rfl⟩

omit hc in
/-- The base `R ⊆ ker φ` of a centrally symmetric full facet `F = c + R` is a full-dimensional,
centred, centrally symmetric polytope in `ker φ`. It is the facet base
`F₀ = {h | h + c ∈ F}` of the full normal form lemma (c) with `p = c`. The hypothesis `hc` is kept
to
match `CentralAt.exists_linearEquiv_prism_of_isFullFacet`; the proof does not use it. -/
theorem CentralAt.prismBase_of_isFullFacet (hfull : FullDim Q)
    (hFφ : (F : Set E) = {x ∈ Q | φ x = 1}) :
    PolytopeSet {h : LinearMap.ker φ | (h : E) ∈ R} ∧ FullDim {h : LinearMap.ker φ | (h : E) ∈ R} ∧
      CentralAt 0 {h : LinearMap.ker φ | (h : E) ∈ R} := by
  have := hQ.finiteDimensional_of_fullDim hfull
  have hF1 : ∀ x ∈ (F : Set E), φ x = 1 := fun x hx ↦ by rw [hFφ] at hx; exact hx.2
  have hφc : φ c = 1 :=
    hF1 c (mem_of_eq_vadd_of_neg_eq F.isFaceOf.convex (hF.nonempty hQ hfull) hR hFR)
  have hbase : {h : LinearMap.ker φ | (h : E) + c ∈ F} = {h : LinearMap.ker φ | (h : E) ∈ R} := by
    ext h
    change (h : E) + c ∈ (F : Set E) ↔ (h : E) ∈ R
    rw [hFR, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    simp
  have hcen : CentralAt 0 {h : LinearMap.ker φ | (h : E) ∈ R} := by
    intro h hh
    have : AffineEquiv.pointReflection ℝ (0 : LinearMap.ker φ) h = -h := by
      rw [AffineEquiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]; abel
    change ((AffineEquiv.pointReflection ℝ (0 : LinearMap.ker φ) h : LinearMap.ker φ) : E) ∈ R
    rw [this, Submodule.coe_neg]
    exact (neg_mem_iff_of_neg_eq hR).2 hh
  rw [← hbase] at hcen ⊢
  exact ⟨hQ.polytopeSet_facetBase F hFφ hφc, PolytopeSet.fullDim_facetBase F hF.1 hFφ hφc, hcen⟩

end Central

end KalaiD5
