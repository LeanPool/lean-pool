/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.DifferenceBody
public import LeanPool.KalaiD5.Geometry.CentralFaces

/-!
# The normal form of a full facet

* (a) `CentralAt.eq_convexHull_union_neg_of_extremePoints_subset`: if every vertex of a centred
  centrally symmetric polytope `Q` lies in `F ∪ -F` for some `F ⊆ Q`, then `Q = conv (F ∪ -F)`.
  The hypothesis `V(Q) ⊆ F ∪ -F` is the Lean form of fullness: since
  `V(Q) = {±vᵢ}`, it says `vᵢ ∈ F` or `-vᵢ ∈ F` for every `i`, for any choice of antipodal
  representatives. The disjointness `F ∩ -F = ∅` is `CentralAt.inter_neg_eq_empty`.
* (b) `normalFormEquiv hp : (ker φ × ℝ) ≃ₗ[ℝ] E`, `Ψ (h, t) = h + t • p`, for `φ p = 1`, and
  `normalFormEquiv_image_prod_one`, `normalFormEquiv_image_prod_neg_one`,
  `normalFormEquiv_image_convexHull`: `Ψ (B₊) = F`, `Ψ (B₋) = -F` and `Ψ (Q') = conv (F ∪ -F)`,
  which is `Q` by (a).
* (c) `PolytopeSet.polytopeSet_facetBase`, `PolytopeSet.fullDim_facetBase`: for a facet
  `F = {x ∈ Q | φ x = 1}`, the base `F₀ = {h ∈ ker φ | h + p ∈ F} = F - p` is a full-dimensional
  polytope in `ker φ`; its difference body is then a centred, centrally symmetric, full-dimensional
  polytope by `PolytopeSet.sub`, `centralAt_zero_sub_self` and `FullDim.sub_self`.
  `isFaceOf_prod_one_convexHull_union` and `isFaceOf_prod_neg_one_convexHull_union`: `B₊` and `B₋`
  are faces of `Q'`. These two hold for any convex bases in any real vector space.

The base `F₀` is written inline as `{h : LinearMap.ker φ | (h : E) + p ∈ F}`. No reference to the
dimension-five ambient space.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### (a) A full facet and its negative span `Q` -/

/-- If every vertex of a centred centrally symmetric polytope `Q` lies in `F ∪ -F`, where `F ⊆ Q`,
then `Q = conv (F ∪ -F)`. The hypothesis `hfull` is fullness
of `F`. -/
theorem CentralAt.eq_convexHull_union_neg_of_extremePoints_subset {Q : Set E} (hQ : PolytopeSet Q)
    (hc : CentralAt 0 Q) {F : Set E} (hFQ : F ⊆ Q) (hfull : extremePoints ℝ Q ⊆ F ∪ -F) :
    Q = convexHull ℝ (F ∪ -F) := by
  refine Subset.antisymm ?_ (convexHull_min (union_subset hFQ fun x hx ↦ ?_) hQ.convex)
  · conv_lhs => rw [← hQ.convexHull_extremePoints]
    exact convexHull_mono hfull
  · simpa using hc.neg_mem (hFQ hx)

/-! ### (b) The linear isomorphism `Ψ` -/

section NormalForm

variable {φ : Module.Dual ℝ E} {p : E}

/-- The normal-form isomorphism `Ψ : ker φ × ℝ ≃ E`, `Ψ (h, t) = h + t • p`, for `φ p = 1`. Its
inverse is `x ↦ (x - φ x • p, φ x)`. -/
noncomputable def normalFormEquiv (hp : φ p = 1) : (LinearMap.ker φ × ℝ) ≃ₗ[ℝ] E where
  toFun x := (x.1 : E) + x.2 • p
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
    abel
  map_smul' c x := by simp [smul_add, smul_smul]
  invFun x := (⟨x - φ x • p, by simp [hp]⟩, φ x)
  left_inv x := by
    have hx : φ x.1 = 0 := x.1.property
    ext <;> simp [hx, hp]
  right_inv x := by simp

/-- `Ψ (h, t) = h + t • p`. -/
@[simp]
theorem normalFormEquiv_apply (hp : φ p = 1) (h : LinearMap.ker φ) (t : ℝ) :
    normalFormEquiv hp (h, t) = (h : E) + t • p :=
  rfl

/-- The `ker φ` component of `Ψ⁻¹ x` is `x - φ x • p`. -/
@[simp]
theorem coe_normalFormEquiv_symm_fst (hp : φ p = 1) (x : E) :
    (((normalFormEquiv hp).symm x).1 : E) = x - φ x • p :=
  rfl

/-- The `ℝ` component of `Ψ⁻¹ x` is `φ x`. -/
@[simp]
theorem normalFormEquiv_symm_snd (hp : φ p = 1) (x : E) :
    ((normalFormEquiv hp).symm x).2 = φ x :=
  rfl

variable {F : Set E}

/-- `Ψ (B₊) = F`: `Ψ` maps `F₀ × {1}` onto `F`, where
`F₀ = {h ∈ ker φ | h + p ∈ F}` and `F` lies in the hyperplane `{φ = 1}`. -/
theorem normalFormEquiv_image_prod_one (hp : φ p = 1) (hF : ∀ x ∈ F, φ x = 1) :
    normalFormEquiv hp '' ({h : LinearMap.ker φ | (h : E) + p ∈ F} ×ˢ {1}) = F := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨(⟨x - p, by simp [hF x hx, hp]⟩, 1), ⟨by simpa using hx, rfl⟩, by simp⟩⟩
  rintro ⟨⟨h, t⟩, ⟨hh, rfl : t = 1⟩, rfl⟩
  simpa using hh

/-- `Ψ (B₋) = -F`: `Ψ` maps `(-F₀) × {-1}` onto `-F`. -/
theorem normalFormEquiv_image_prod_neg_one (hp : φ p = 1) (hF : ∀ x ∈ F, φ x = 1) :
    normalFormEquiv hp '' ((-{h : LinearMap.ker φ | (h : E) + p ∈ F}) ×ˢ {-1}) = -F := by
  ext x
  constructor
  · rintro ⟨⟨h, t⟩, ⟨hh, rfl : t = -1⟩, rfl⟩
    have hh' : ((-h : LinearMap.ker φ) : E) + p ∈ F := hh
    rw [mem_neg]
    convert hh' using 1
    simp only [normalFormEquiv_apply, Submodule.coe_neg]
    module
  · intro hx
    have hφx : φ x = -1 := by have := hF _ hx; simp at this; linarith
    refine ⟨(⟨x + p, by simp [hφx, hp]⟩, -1), ⟨?_, rfl⟩, by simp⟩
    change ((-(⟨x + p, _⟩ : LinearMap.ker φ) : LinearMap.ker φ) : E) + p ∈ F
    simpa using hx

/-- `Ψ (Q') = conv (F ∪ -F)`, where
`Q' = conv ((F₀ × {1}) ∪ ((-F₀) × {-1}))`. With
`CentralAt.eq_convexHull_union_neg_of_extremePoints_subset` this gives `Ψ (Q') = Q`. -/
theorem normalFormEquiv_image_convexHull (hp : φ p = 1) (hF : ∀ x ∈ F, φ x = 1) :
    normalFormEquiv hp '' convexHull ℝ
        (({h : LinearMap.ker φ | (h : E) + p ∈ F} ×ˢ {1}) ∪
          ((-{h : LinearMap.ker φ | (h : E) + p ∈ F}) ×ˢ {-1})) =
      convexHull ℝ (F ∪ -F) := by
  rw [show (normalFormEquiv hp : LinearMap.ker φ × ℝ → E) = (normalFormEquiv hp).toLinearMap
      from rfl, LinearMap.image_convexHull, image_union, LinearEquiv.coe_toLinearMap,
    normalFormEquiv_image_prod_one hp hF, normalFormEquiv_image_prod_neg_one hp hF]

end NormalForm

/-! ### (c) The facet base -/

section FacetBase

variable {Q : Set E} {φ : Module.Dual ℝ E} {p : E}

/-- The base `F₀ = {h ∈ ker φ | h + p ∈ F}` of a face `F = {x ∈ Q | φ x = 1}` of a polytope is a
polytope in `ker φ`: it is the image of `F` under the linear
map `x ↦ x - φ x • p`. -/
theorem PolytopeSet.polytopeSet_facetBase (hQ : PolytopeSet Q) (F : Face Q)
    (hFφ : (F : Set E) = {x ∈ Q | φ x = 1}) (hp : φ p = 1) :
    PolytopeSet {h : LinearMap.ker φ | (h : E) + p ∈ F} := by
  have hF1 : ∀ x ∈ (F : Set E), φ x = 1 := fun x hx ↦ by rw [hFφ] at hx; exact hx.2
  have heq : {h : LinearMap.ker φ | (h : E) + p ∈ F} =
      (LinearMap.fst ℝ _ ℝ ∘ₗ (normalFormEquiv hp).symm.toLinearMap).toAffineMap '' F := by
    ext h
    refine ⟨fun hh ↦ ⟨_, hh, Subtype.ext ?_⟩, ?_⟩
    · have : φ h = 0 := h.property
      simp [this, hp]
    · rintro ⟨x, hx, rfl⟩
      simpa [hF1 x hx] using hx
  rw [heq]
  exact (F.isFaceOf.polytopeSet hQ).image _

/-- The base `F₀ = {h ∈ ker φ | h + p ∈ F}` of a facet `F = {x ∈ Q | φ x = 1}` is full-dimensional
in `ker φ`: the translation `h ↦ h + p` maps `F₀` onto `F`,
so it carries the direction of `aff F₀` onto that of `aff F`, which lies in `ker φ` and has the same
dimension. No point `p ∈ F` is assumed: the facet is nonempty because `φ p = 1` forces `E ≠ 0`. -/
theorem PolytopeSet.fullDim_facetBase [FiniteDimensional ℝ E] (F : Face Q)
    (hFr : F.rank = finrank ℝ E) (hFφ : (F : Set E) = {x ∈ Q | φ x = 1}) (hp : φ p = 1) :
    FullDim {h : LinearMap.ker φ | (h : E) + p ∈ F} := by
  set F₀ := {h : LinearMap.ker φ | (h : E) + p ∈ F}
  have hF1 : ∀ x ∈ (F : Set E), φ x = 1 := fun x hx ↦ by rw [hFφ] at hx; exact hx.2
  -- `F` is nonempty: `E` is nontrivial, so the rank of `F` is positive
  have hE : 0 < finrank ℝ E := by
    have : Nontrivial E := ⟨⟨p, 0, fun h ↦ by simp [h] at hp⟩⟩
    exact finrank_pos
  have hFne : (F : Set E).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff]
    omega
  -- the translation `f : h ↦ h + p` maps `F₀` onto `F`
  let f : LinearMap.ker φ →ᵃ[ℝ] E :=
    ⟨fun h ↦ (h : E) + p, (LinearMap.ker φ).subtype, fun h v ↦ by simp [add_assoc]⟩
  have hfF : f '' F₀ = F := by
    ext x
    refine ⟨fun ⟨h, hh, hx⟩ ↦ hx ▸ hh, fun hx ↦ ⟨⟨x - p, by simp [hF1 x hx, hp]⟩, ?_, ?_⟩⟩
    · simpa [F₀] using hx
    · exact sub_add_cancel x p
  -- `vectorSpan F` is `ker φ`: it lies in `ker φ` and has dimension `d - 1`
  have hle : vectorSpan ℝ (F : Set E) ≤ LinearMap.ker φ := by
    rw [vectorSpan_def]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    simp [hF1 x hx, hF1 y hy]
  have hker : finrank ℝ (LinearMap.ker φ) + 1 = finrank ℝ E := by
    have hrange : LinearMap.range φ = ⊤ :=
      LinearMap.range_eq_top.2 fun r ↦ ⟨r • p, by simp [hp]⟩
    have := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self] at this
    omega
  have hrk := Face.rank_eq_finrank_vectorSpan_add_one F hFne
  have hVF : vectorSpan ℝ (F : Set E) = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  -- so the direction of `aff F₀` is all of `ker φ`
  have hV : vectorSpan ℝ F₀ = ⊤ := by
    have hmap : Submodule.map (LinearMap.ker φ).subtype (vectorSpan ℝ F₀) =
        vectorSpan ℝ (F : Set E) := by
      rw [← hfF, ← AffineMap.map_vectorSpan]
    refine Submodule.map_injective_of_injective (LinearMap.ker φ).injective_subtype ?_
    rw [Submodule.map_subtype_top, hmap, hVF]
  have hF₀ : F₀.Nonempty := by
    obtain ⟨x, hx⟩ := hFne
    rw [← hfF] at hx
    obtain ⟨h, hh, -⟩ := hx
    exact ⟨h, hh⟩
  rw [FullDim, ← AffineSubspace.direction_eq_top_iff_of_nonempty ((affineSpan_nonempty ℝ).2 hF₀),
    direction_affineSpan, hV]

end FacetBase

/-! ### (c) The bases `B₊` and `B₋` are faces of `Q'` -/

section Bases

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- A convex set `S` on which a functional `ψ` equals `r` is a face of `conv (S ∪ T)` whenever
`ψ < r` on `T`: it is the set where `ψ` is maximal. -/
private theorem isFaceOf_convexHull_union_of_lt {S T : Set H} (hS : Convex ℝ S)
    (ψ : Module.Dual ℝ H) {r : ℝ} (hSr : ∀ x ∈ S, ψ x = r) (hTr : ∀ x ∈ T, ψ x < r) :
    IsFaceOf S (convexHull ℝ (S ∪ T)) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · exact IsFaceOf.empty
  have hle : ∀ y ∈ convexHull ℝ (S ∪ T), ψ y ≤ r :=
    convexHull_min (s := S ∪ T) (fun y hy ↦ hy.elim (fun h ↦ (hSr y h).le) fun h ↦ (hTr y h).le)
      (convex_halfSpace_le ψ.isLinear r)
  suffices S = {x ∈ convexHull ℝ (S ∪ T) | ∀ y ∈ convexHull ℝ (S ∪ T), ψ y ≤ ψ x} by
    have h := isFaceOf_argmax (convex_convexHull ℝ (S ∪ T)) ψ
    rwa [← this] at h
  refine Subset.antisymm (fun x hx ↦ ⟨subset_convexHull ℝ _ (Or.inl hx), fun y hy ↦ ?_⟩) ?_
  · rw [hSr x hx]; exact hle y hy
  rintro x ⟨hxC, hxmax⟩
  have hx : ψ x = r :=
    le_antisymm (hle x hxC) (hSr s hs ▸ hxmax s (subset_convexHull ℝ _ (Or.inl hs)))
  rcases T.eq_empty_or_nonempty with rfl | hT
  · rwa [union_empty, hS.convexHull_eq] at hxC
  rw [convexHull_union ⟨s, hs⟩ hT, hS.convexHull_eq] at hxC
  obtain ⟨a, ha, t, ht, α, β, hα, hβ, hαβ, rfl⟩ := mem_convexJoin.1 hxC
  have htr : ψ t < r := convexHull_min (show T ⊆ {x | ψ x < r} from hTr)
    (convex_halfSpace_lt ψ.isLinear r) ht
  obtain rfl : α = 1 - β := by linarith
  have hβ0 : β = 0 := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hSr a ha] at hx
    by_contra hβ0
    nlinarith [mul_pos (lt_of_le_of_ne hβ (Ne.symm hβ0)) (sub_pos.2 htr)]
  subst hβ0
  simpa using ha

/-- `B₊ = A × {1}` is a face of `Q' = conv ((A × {1}) ∪ (B × {-1}))` for convex `A`: it is where
the last coordinate is maximal. -/
theorem isFaceOf_prod_one_convexHull_union {A : Set H} (hA : Convex ℝ A) (B : Set H) :
    IsFaceOf (A ×ˢ {(1 : ℝ)}) (convexHull ℝ ((A ×ˢ {(1 : ℝ)}) ∪ (B ×ˢ {-1}))) :=
  isFaceOf_convexHull_union_of_lt (hA.prod (convex_singleton 1)) (LinearMap.snd ℝ H ℝ)
    (by rintro ⟨_, _⟩ ⟨_, h⟩; simpa using h)
    (by rintro ⟨_, _⟩ ⟨_, h⟩; simp only [mem_singleton_iff] at h; simp [h])

/-- `B₋ = B × {-1}` is a face of `Q' = conv ((A × {1}) ∪ (B × {-1}))` for convex `B`: it is where
the last coordinate is minimal. -/
theorem isFaceOf_prod_neg_one_convexHull_union (A : Set H) {B : Set H} (hB : Convex ℝ B) :
    IsFaceOf (B ×ˢ {(-1 : ℝ)}) (convexHull ℝ ((A ×ˢ {(1 : ℝ)}) ∪ (B ×ˢ {-1}))) := by
  rw [union_comm]
  exact isFaceOf_convexHull_union_of_lt (hB.prod (convex_singleton (-1))) (-LinearMap.snd ℝ H ℝ)
    (r := 1)
    (by rintro ⟨_, _⟩ ⟨_, h⟩; simp only [mem_singleton_iff] at h; simp [h])
    (by rintro ⟨_, _⟩ ⟨_, h⟩; simp only [mem_singleton_iff] at h; simp [h])

end Bases

end KalaiD5
