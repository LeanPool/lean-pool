/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.DependencyBodyFacets
public import LeanPool.KalaiD5.Rigidity.Whiteley

/-!
# Active labels positively span

Setting (S): `F` is a polytope with core point `0` in a finite-dimensional real vector space `W`,
`e : ι ≃ {G : Face F // G.rank = finrank ℝ W}` indexes its facets by a finite type, and
`ν i = facetNormal F (e i)`. A facet of the dependency body `K = depBody ν` is a face `L` with
`L.rank = finrank ℝ (vectorSpan ℝ K)`, one less than the rank of `K`.

* `exists_mem_zeroSet_of_facet`: `z(L) ≠ ∅`, since `z(L) = z(K) = ∅` would give `L = K`
  (`depBodyFaceEquiv`).
* `eq_setOf_eq_zero_of_facet`: for `i ∈ z(L)`, `L = K_{i} = {z ∈ K | z i = 0}`. The set `K_{i}` is
  a face containing `L`, and it is not `K` (it misses the strictly positive point `p` of
  `exists_pos_mem_depBody`), so its rank is at most that of `L` (`Face.rank_strictMono`).
* `depCoord_ne_zero_of_facet`: for `i ∈ z(L)`, `γ_i ≠ 0`. With `q ≥ d + 2` the facet `L` is
  nonempty, and for `z ∈ L` the direction `z - p` has `γ_i (z - p) = -p i ≠ 0`.
* `exists_nonneg_sum_depCoord_active` (part (c)): every `φ ∈ K₀*` is a nonnegative combination of
  the coordinate normals `γ_i` of the active labels `i`, those in `z(L)` for some facet `L`.

Proof of (c): `K' = T ⁻¹' K` for the translation `T t = p + t` from `K₀` is
a polytope with core point `0`; its facets `G` map to the facets `T '' G` of `K`, and for
`i ∈ z(T '' G)` the facet normal of `G` is `β_i = -γ_i / p i` (`facetNormal_eq_of_level`). Some
`s > 0` has `-s φ ∈ K'° = conv {β_i}` (`core_polar`, `polar_eq_convexHull_facetNormal`), and the
functionals `-∑ c i • γ_i` with `c ≥ 0` supported on active labels form a convex set containing
every `β_i`.

`q ≥ d + 2` (`hq`) is used only by
`depCoord_ne_zero_of_facet` (which is false without it: for `q = d + 1`, `K₀ = 0` and `∅` is a
facet), and is dropped from the other three declarations. Those still hold for `q = d + 1`: then
`K` is a point, its only facet is `∅`, `z(∅)` is every label, `K_{i} = ∅`, and `φ = 0`. The claim
of (a) that `β_i` is the facet normal of `L - p` is the private
`exists_facetNormal_eq_of_facet`. Part (b) of the lemma has no declaration: the facet
description of `K'` enters the proof of (c) through `polar_eq_convexHull_facetNormal`.
-/

@[expose] public section

open Module Set

namespace KalaiD5

section Generic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι] {ν : ι → V}
  {p : ι → ℝ}

/-- `K_{i} = {z ∈ K | z i = 0}` is a face of the dependency body `K`: a point of `K` with `z i = 0`
in an open segment of `K` forces `z i = 0` at both ends, as coordinates are nonnegative. -/
private theorem isFaceOf_setOf_eq_zero (hK : Convex ℝ (depBody ν)) (i : ι) :
    IsFaceOf {z ∈ depBody ν | z i = 0} (depBody ν) := by
  have hi : Convex ℝ {z : ι → ℝ | z i = 0} :=
    convex_hyperplane (LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).isLinear 0
  refine ⟨hK.inter hi, ⟨fun z hz ↦ hz.1, ?_⟩⟩
  rintro x₁ hx₁ x₂ hx₂ z ⟨-, hz⟩ ⟨a, b, ha, hb, -, rfl⟩
  have h : a * x₁ i + b * x₂ i = 0 := by simpa using hz
  have h₁ := mul_nonneg ha.le (hx₁.1 i)
  have h₂ := mul_nonneg hb.le (hx₂.1 i)
  refine ⟨hx₁, ?_⟩
  have : a * x₁ i = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left ha.ne'

/-- A face of `K` other than `K` has rank at most `finrank ℝ (vectorSpan ℝ K)`, the rank of a
facet. -/
private theorem rank_le_of_ne (hp : p ∈ depBody ν) (hpos : ∀ i, 0 < p i) (L : Face (depBody ν))
    (hL : (L : Set (ι → ℝ)) ≠ depBody ν) : L.rank ≤ finrank ℝ (vectorSpan ℝ (depBody ν)) := by
  have hK := polytopeSet_depBody hp hpos
  have h1 := Face.rank_le hK L
  have h2 := (Face.coe_eq_iff_rank_eq hK ⟨p, hp⟩ L).not.1 hL
  omega

/-- Generic form of `exists_mem_zeroSet_of_facet`: given a strictly positive point `p ∈ K`, some
coordinate vanishes on each facet `L` of `K`. -/
private theorem exists_mem_zeroSet_of_pos (hp : p ∈ depBody ν) (hpos : ∀ i, 0 < p i)
    (L : Face (depBody ν)) (hL : L.rank = finrank ℝ (vectorSpan ℝ (depBody ν))) :
    ∃ i, ∀ z ∈ (L : Set (ι → ℝ)), z i = 0 := by
  rcases (L : Set (ι → ℝ)).eq_empty_or_nonempty with hemp | hne
  · -- `ι` is nonempty, as the coordinates of `p` sum to `1`
    obtain ⟨i⟩ : Nonempty ι := by
      by_contra h
      rw [not_nonempty_iff] at h
      simpa using hp.2.2
    exact ⟨i, fun z hz ↦ by simp [hemp] at hz⟩
  by_contra h
  push Not at h
  -- `L = K_{z(L)}` with `z(L) = ∅`, so `L = K`
  have hLK : (L : Set (ι → ℝ)) = depBody ν := by
    have h1 := coe_depBodyFaceEquiv_symm ν (depBodyFaceEquiv ν ⟨L, hne⟩)
    rw [Equiv.symm_apply_apply, coe_depBodyFaceEquiv] at h1
    refine h1.trans (Set.ext fun z ↦ ⟨fun hz ↦ hz.1, fun hz ↦ ⟨hz, fun i hi ↦ ?_⟩⟩)
    obtain ⟨y, hy, hyi⟩ := h i
    exact absurd (hi y hy) hyi
  -- so `L` has rank `finrank ℝ (vectorSpan ℝ K) + 1`
  have hrank := (Face.coe_eq_iff_rank_eq (polytopeSet_depBody hp hpos) ⟨p, hp⟩ L).1 hLK
  omega

/-- Generic form of `eq_setOf_eq_zero_of_facet`: given a strictly positive point `p ∈ K`, a facet
`L` of `K` on which the coordinate `i` vanishes is `K_{i}`. -/
private theorem eq_setOf_eq_zero_of_pos (hp : p ∈ depBody ν) (hpos : ∀ i, 0 < p i)
    (L : Face (depBody ν)) (hL : L.rank = finrank ℝ (vectorSpan ℝ (depBody ν))) {i : ι}
    (hi : ∀ z ∈ (L : Set (ι → ℝ)), z i = 0) :
    (L : Set (ι → ℝ)) = {z ∈ depBody ν | z i = 0} := by
  have hK := polytopeSet_depBody hp hpos
  set Ki : Face (depBody ν) := ⟨_, isFaceOf_setOf_eq_zero hK.convex i⟩
  have hLK : L ≤ Ki := fun z hz ↦ ⟨L.isFaceOf.isExtreme.subset hz, hi z hz⟩
  have hKi : Ki.rank ≤ L.rank := by
    rw [hL]
    refine rank_le_of_ne hp hpos Ki fun h ↦ ?_
    have hpK : p ∈ (Ki : Set (ι → ℝ)) := by rw [h]; exact hp
    exact (hpos i).ne' hpK.2
  by_contra hne
  have := Face.rank_strictMono hK (lt_of_le_of_ne hLK fun h ↦ hne (congrArg SetLike.coe h))
  omega

variable (ν p) in
/-- The translation `T t = p + t` from the direction space `K₀` into `ι → ℝ`. -/
private def depTransl : depDir ν →ᵃ[ℝ] (ι → ℝ) where
  toFun t := p + t
  linear := (depDir ν).subtype
  map_vadd' t v := by simp [vadd_eq_add, add_left_comm]

private theorem depTransl_apply (t : depDir ν) : depTransl ν p t = p + t :=
  rfl

private theorem injective_depTransl : Function.Injective (depTransl ν p) :=
  fun _ _ h ↦ Subtype.ext (add_left_cancel h)

/-- Every point of `K` is `T t` for some `t ∈ K₀`, namely `t = z - p`. -/
private theorem depBody_subset_range_depTransl (hp : p ∈ depBody ν) :
    depBody ν ⊆ range (depTransl ν p) :=
  fun z hz ↦ ⟨⟨z - p, sub_mem_depDir hz hp⟩, add_sub_cancel p z⟩

/-- `K' = T ⁻¹' K` is a polytope (`PolytopeSet.preimage_of_injective`). -/
private theorem polytopeSet_preimage_depTransl (hp : p ∈ depBody ν) (hpos : ∀ i, 0 < p i) :
    PolytopeSet (depTransl ν p ⁻¹' depBody ν) :=
  (polytopeSet_depBody hp hpos).preimage_of_injective _ injective_depTransl
    (depBody_subset_range_depTransl hp)

/-- `0` is a core point of `K' = T ⁻¹' K` (`exists_add_smul_mem_depBody`). -/
private theorem core_preimage_depTransl (hp : p ∈ depBody ν) (hpos : ∀ i, 0 < p i)
    (t : depDir ν) : ∃ s : ℝ, 0 < s ∧ s • t ∈ depTransl ν p ⁻¹' depBody ν :=
  exists_add_smul_mem_depBody hp hpos t.property

/-- Part (a), last claim: for a facet `G` of `K' = T ⁻¹' K`, the image
`L = T '' G` is a facet of `K`, and some `i ∈ z(L)` has `β_i = -γ_i / p i` as the facet normal of
`G`. For `t ∈ K'`, `β_i t = 1` iff `(p + t) i = 0`, so `G = {t ∈ K' | β_i t = 1}` by
`eq_setOf_eq_zero_of_pos`, and `facetNormal_eq_of_level` applies. -/
private theorem exists_facetNormal_eq_of_facet (hp : p ∈ depBody ν) (hpos : ∀ i, 0 < p i)
    (G : Face (depTransl ν p ⁻¹' depBody ν)) (hG : G.rank = finrank ℝ (depDir ν)) :
    ∃ L : Face (depBody ν), L.rank = finrank ℝ (vectorSpan ℝ (depBody ν)) ∧
      ∃ i, (∀ z ∈ (L : Set (ι → ℝ)), z i = 0) ∧
        facetNormal (depTransl ν p ⁻¹' depBody ν) G = -(p i)⁻¹ • depCoord ν i := by
  have hT := injective_depTransl (ν := ν) (p := p)
  have hGK' := (isFaceOf_image_iff_of_injective _ hT).2 G.isFaceOf
  have hGK : IsFaceOf (depTransl ν p '' G) (depBody ν) := by
    rw [image_preimage_eq_of_subset (depBody_subset_range_depTransl hp)] at hGK'
    exact hGK'
  set L : Face (depBody ν) := ⟨depTransl ν p '' G, hGK⟩
  have hLrank : L.rank = finrank ℝ (vectorSpan ℝ (depBody ν)) := by
    rw [vectorSpan_depBody hp hpos, ← hG]
    exact Face.rank_image_of_injective _ hT G hGK'
  obtain ⟨i, hi⟩ := exists_mem_zeroSet_of_pos hp hpos L hLrank
  refine ⟨L, hLrank, i, hi, PolytopeSet.facetNormal_eq_of_level
    (polytopeSet_preimage_depTransl hp hpos) (core_preimage_depTransl hp hpos) hG ?_⟩
  ext t
  have h1 : t ∈ (G : Set (depDir ν)) ↔ depTransl ν p t ∈ (L : Set (ι → ℝ)) :=
    hT.mem_set_image.symm
  rw [h1, eq_setOf_eq_zero_of_pos hp hpos L hLrank hi, mem_sep_iff, mem_sep_iff, mem_preimage]
  refine and_congr_right fun _ ↦ ?_
  have hpi := (hpos i).ne'
  simp only [depTransl_apply, Pi.add_apply, LinearMap.smul_apply, depCoord_apply, smul_eq_mul]
  constructor <;> intro h
  · field_simp
    linarith
  · field_simp at h
    linarith

/-- Generic form of `exists_nonneg_sum_depCoord_active`, given a strictly positive point
`p ∈ K`. -/
private theorem exists_nonneg_sum_depCoord_of_pos (hp : p ∈ depBody ν) (hpos : ∀ i, 0 < p i)
    (φ : Module.Dual ℝ (depDir ν)) :
    ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧
      (∀ i, c i ≠ 0 → ∃ L : Face (depBody ν), L.rank = finrank ℝ (vectorSpan ℝ (depBody ν)) ∧
        ∀ z ∈ (L : Set (ι → ℝ)), z i = 0) ∧
      φ = ∑ i, c i • depCoord ν i := by
  classical
  set K' := depTransl ν p ⁻¹' depBody ν
  -- the functionals `-∑ c i • γ_i`, `c ≥ 0` supported on active labels, form a convex set `C`
  set C : Set (Module.Dual ℝ (depDir ν)) := {ψ | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧
      (∀ i, c i ≠ 0 → ∃ L : Face (depBody ν), L.rank = finrank ℝ (vectorSpan ℝ (depBody ν)) ∧
        ∀ z ∈ (L : Set (ι → ℝ)), z i = 0) ∧ ψ = -∑ i, c i • depCoord ν i}
  have hC : Convex ℝ C := by
    rintro _ ⟨c, hc0, hcL, rfl⟩ _ ⟨c', hc0', hcL', rfl⟩ a b ha hb -
    refine ⟨a • c + b • c', fun i ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hc0 i)) (mul_nonneg hb (hc0' i))
    · by_cases h : c i = 0
      · exact hcL' i fun h' ↦ hi (by simp [h, h'])
      · exact hcL i h
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
        Finset.sum_add_distrib, ← Finset.smul_sum, smul_neg, neg_add]
  -- the facet normals of `K'` lie in `C`
  have hsub : (range fun G : {G : Face K' // G.rank = finrank ℝ (depDir ν)} ↦
      facetNormal K' ((G : Face K') : Set (depDir ν))) ⊆ C := by
    rintro _ ⟨⟨G, hG⟩, rfl⟩
    change facetNormal K' (G : Set (depDir ν)) ∈ C
    obtain ⟨L, hL, i, hi, hnormal⟩ := exists_facetNormal_eq_of_facet hp hpos G hG
    refine ⟨Pi.single i (p i)⁻¹, fun j ↦ ?_, fun j hj ↦ ?_, ?_⟩
    · rw [Pi.single_apply]
      split_ifs
      · exact inv_nonneg.2 (hpos i).le
      · exact le_rfl
    · obtain rfl : j = i := by
        by_contra h
        exact hj (Pi.single_eq_of_ne h _)
      exact ⟨L, hL, hi⟩
    · rw [show facetNormal K' G = _ from hnormal]
      simp [Pi.single_apply, ite_smul]
  -- `-s φ ∈ K'° = conv {facet normals of K'}` for some `s > 0`
  obtain ⟨s, hs, hsφ⟩ := (polytopeSet_preimage_depTransl hp hpos).core_polar (-φ)
  rw [PolytopeSet.polar_eq_convexHull_facetNormal (Equiv.refl _)
    (polytopeSet_preimage_depTransl hp hpos) (core_preimage_depTransl hp hpos)] at hsφ
  obtain ⟨c, hc0, hcL, hc⟩ := convexHull_min hsub hC hsφ
  refine ⟨s⁻¹ • c, fun i ↦ mul_nonneg (inv_nonneg.2 hs.le) (hc0 i), fun i hi ↦ hcL i ?_, ?_⟩
  · intro h
    exact hi (by simp [h])
  · have hsφ' : s • φ = ∑ i, c i • depCoord ν i := by
      rw [← neg_neg (s • φ), ← smul_neg, hc, neg_neg]
    calc φ = s⁻¹ • (s • φ) := by rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      _ = ∑ i, (s⁻¹ • c) i • depCoord ν i := by
        rw [hsφ', Finset.smul_sum]
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul]

end Generic

namespace PolytopeSet

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {F : Set W}
  {ι : Type*} [Fintype ι] (e : ι ≃ {G : Face F // G.rank = finrank ℝ W})

/-- Part (a): every facet `L` of the dependency body `K` of the facet normals
has a label in its zero set `z(L)`. Otherwise `z(L) = ∅ = z(K)`, so `L = K` by the bijection
`depBodyFaceEquiv`, which has the wrong rank. The empty facet (when `K` is a point) has every
label in its zero set. C's `q ≥ d + 2` is not needed. -/
theorem exists_mem_zeroSet_of_facet (hF : PolytopeSet F) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    (L : Face (depBody fun i ↦ facetNormal F ((e i : Face F) : Set W)))
    (hL : L.rank =
      finrank ℝ (vectorSpan ℝ (depBody fun i ↦ facetNormal F ((e i : Face F) : Set W)))) :
    ∃ i, ∀ z ∈ (L : Set (ι → ℝ)), z i = 0 := by
  obtain ⟨p, hp, hpos⟩ := exists_pos_mem_depBody e hF h0
  exact exists_mem_zeroSet_of_pos hp hpos L hL

/-- Part (a): a facet `L` of the dependency body `K` of the facet normals is
`K_{i} = {z ∈ K | z i = 0}` for every label `i ∈ z(L)`. C's `q ≥ d + 2` is not needed. -/
theorem eq_setOf_eq_zero_of_facet (hF : PolytopeSet F) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    (L : Face (depBody fun i ↦ facetNormal F ((e i : Face F) : Set W)))
    (hL : L.rank =
      finrank ℝ (vectorSpan ℝ (depBody fun i ↦ facetNormal F ((e i : Face F) : Set W))))
    {i : ι} (hi : ∀ z ∈ (L : Set (ι → ℝ)), z i = 0) :
    (L : Set (ι → ℝ)) =
      {z ∈ depBody (fun i ↦ facetNormal F ((e i : Face F) : Set W)) | z i = 0} := by
  obtain ⟨p, hp, hpos⟩ := exists_pos_mem_depBody e hF h0
  exact eq_setOf_eq_zero_of_pos hp hpos L hL hi

/-- Part (a): if `q ≥ d + 2`, the coordinate normal `γ_i` of a label
`i ∈ z(L)` of a facet `L` of the dependency body is nonzero. The facet `L` is nonempty, as its
rank `dim K₀ = q - d - 1` is positive; for `z ∈ L` and a strictly positive `p ∈ K`,
`γ_i (z - p) = -p i ≠ 0`. -/
theorem depCoord_ne_zero_of_facet (hF : PolytopeSet F) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    (hq : finrank ℝ W + 2 ≤ Fintype.card ι)
    (L : Face (depBody fun i ↦ facetNormal F ((e i : Face F) : Set W)))
    (hL : L.rank =
      finrank ℝ (vectorSpan ℝ (depBody fun i ↦ facetNormal F ((e i : Face F) : Set W))))
    {i : ι} (hi : ∀ z ∈ (L : Set (ι → ℝ)), z i = 0) :
    depCoord (fun i ↦ facetNormal F ((e i : Face F) : Set W)) i ≠ 0 := by
  obtain ⟨p, hp, hpos⟩ := exists_pos_mem_depBody e hF h0
  have hdim := finrank_depDir_add e hF h0
  rw [vectorSpan_depBody hp hpos] at hL
  obtain ⟨z, hz⟩ : (L : Set (ι → ℝ)).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro hemp
    have := (Face.rank_eq_zero_iff L).2 hemp
    omega
  intro h
  have := LinearMap.congr_fun h ⟨z - p, sub_mem_depDir (L.isFaceOf.isExtreme.subset hz) hp⟩
  simp only [depCoord_apply, Pi.sub_apply, hi z hz, zero_sub, LinearMap.zero_apply,
    neg_eq_zero] at this
  exact (hpos i).ne' this

/-- Part (c): the coordinate normals of the active labels positively span
`K₀*`. Every functional `φ` on the direction space `K₀ = depDir ν` of the dependency body is
`∑ c i • γ_i` with `c ≥ 0` and `c i ≠ 0` only for labels `i` vanishing on some facet of `K`.
C's `q ≥ d + 2` is not needed (for `q = d + 1`, `K₀ = 0` and `φ = 0`). -/
theorem exists_nonneg_sum_depCoord_active (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    (φ : Module.Dual ℝ (depDir fun i ↦ facetNormal F ((e i : Face F) : Set W))) :
    ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧
      (∀ i, c i ≠ 0 → ∃ L : Face (depBody fun i ↦ facetNormal F ((e i : Face F) : Set W)),
        L.rank =
          finrank ℝ (vectorSpan ℝ (depBody fun i ↦ facetNormal F ((e i : Face F) : Set W))) ∧
        ∀ z ∈ (L : Set (ι → ℝ)), z i = 0) ∧
      φ = ∑ i, c i • depCoord (fun i ↦ facetNormal F ((e i : Face F) : Set W)) i := by
  obtain ⟨p, hp, hpos⟩ := exists_pos_mem_depBody e hF h0
  exact exists_nonneg_sum_depCoord_of_pos hp hpos φ

end PolytopeSet

end KalaiD5
