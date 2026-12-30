/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Hanner.Count
public import LeanPool.KalaiD5.Hanner.Parallelotope
public import LeanPool.KalaiD5.LocalGeometry.CubeSection
public import LeanPool.KalaiD5.LocalGeometry.SegmentSplit

/-!
# A coordinate of the polar splits off a segment factor

* `eq_inter_ker_add_segment` (a): if `P = {x | ∀ j, |φ j x| ≤ 1}` and `φ j u = δᵢⱼ`, then
  `P = (P ∩ ker φ i) + [-u, u]`.
* (c) For a full-dimensional polytope `P` centred at `0` and antipodal representatives `φ` of
  `polar P`, with `i ∈ CubeSection.coordSet φ`, the slice `R = (ker φ i).subtype ⁻¹' P` satisfies
  `P = Ψ (R × [-1, 1])` for `Ψ = normalFormEquiv` (`image_normalFormEquiv_prod_Icc`), whence
  `polytopeSet_preimage_ker_of_mem_coordSet_polar`, `finrank_ker_add_one_of_mem_coordSet_polar`,
  `faceCount_eq_three_mul_of_mem_coordSet_polar` and `hanner_of_mem_coordSet_polar`. Central
  symmetry and full dimension of `R` are the `IsAntipodalReps.centralAt_preimage_ker` and
  `IsAntipodalReps.fullDim_preimage_ker`.

Everything here is general: no reference to the dimension-five ambient space.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### (a) The splitting of a cube section -/

/-- The segment `[-u, u]` is `{t • u | t ∈ [-1, 1]}`. -/
private theorem segment_neg_eq_image (u : E) :
    segment ℝ (-u) u = (fun t : ℝ => t • u) '' Icc (-1) 1 := by
  rw [segment_eq_image']
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨2 * s - 1, ⟨by linarith [hs.1], by linarith [hs.2]⟩, by module⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(t + 1) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by module⟩

/-- Part (a): if `P = {x | ∀ j, |φ j x| ≤ 1}` and `φ j u = δᵢⱼ`, then
`P = (P ∩ ker φ i) + [-u, u]`. -/
theorem eq_inter_ker_add_segment {ι : Type*} [DecidableEq ι] {P : Set E}
    (φ : ι → Module.Dual ℝ E) (hP : P = {x | ∀ j, |φ j x| ≤ 1}) {i : ι} {u : E}
    (hu : ∀ j, φ j u = (Pi.single i 1 : ι → ℝ) j) :
    P = (P ∩ (LinearMap.ker (φ i) : Set E)) + segment ℝ (-u) u := by
  have hui : φ i u = 1 := by simpa using hu i
  have huj : ∀ j, j ≠ i → φ j u = 0 := fun j hj => by simpa [hj] using hu j
  ext x
  constructor
  · intro hx
    have hx' : ∀ j, |φ j x| ≤ 1 := by simpa [hP] using hx
    refine ⟨x - φ i x • u, ⟨?_, ?_⟩, φ i x • u, ?_, sub_add_cancel _ _⟩
    · rw [hP]
      intro j
      by_cases hj : j = i
      · subst hj; simp [hui]
      · simpa [huj j hj] using hx' j
    · simp [hui]
    · rw [segment_neg_eq_image]
      exact ⟨φ i x, abs_le.1 (hx' i), rfl⟩
  · rintro ⟨h, ⟨hh, hh0⟩, s, hs, rfl⟩
    rw [segment_neg_eq_image] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    have hh' : ∀ j, |φ j h| ≤ 1 := by simpa [hP] using hh
    have hh0' : φ i h = 0 := hh0
    rw [hP]
    intro j
    by_cases hj : j = i
    · subst hj; simpa [hui, hh0'] using abs_le.2 ht
    · simpa [huj j hj] using hh' j

/-! ### (c) The slice at a coordinate of the polar -/

section Slice

variable {ι : Type*} {P : Set E} {φ : ι → Module.Dual ℝ E} {i : ι}

/-- With `P = {x | ∀ j, |φ j x| ≤ 1}` and `φ j u = δᵢⱼ`, the normal-form isomorphism
`Ψ (h, t) = h + t • u` maps `R × [-1, 1]` onto `P`, where `R = (ker φ i).subtype ⁻¹' P`. -/
theorem image_normalFormEquiv_prod_Icc [DecidableEq ι] (hP : P = {x | ∀ j, |φ j x| ≤ 1}) {u : E}
    (hu : ∀ j, φ j u = (Pi.single i 1 : ι → ℝ) j) (hp : φ i u = 1) :
    normalFormEquiv hp '' (((LinearMap.ker (φ i)).subtype ⁻¹' P) ×ˢ Icc (-1 : ℝ) 1) = P := by
  conv_rhs => rw [eq_inter_ker_add_segment φ hP hu, segment_neg_eq_image, ← image2_add]
  ext x
  constructor
  · rintro ⟨⟨h, t⟩, ⟨hh, ht⟩, rfl⟩
    exact ⟨h, ⟨hh, h.property⟩, t • u, ⟨t, ht, rfl⟩, rfl⟩
  · rintro ⟨h, ⟨hh, hh0⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨(⟨h, hh0⟩, t), ⟨hh, ht⟩, rfl⟩

/-- The vector `u` with `φ j u = δᵢⱼ` for `i ∈ J_φ`, obtained from
`CubeSection.mem_coordSet_iff_exists_dual` through the canonical isomorphism `E ≃ E**`. -/
private theorem exists_vec_of_mem_coordSet [FiniteDimensional ℝ E] [Finite ι] [DecidableEq ι]
    (hi : i ∈ CubeSection.coordSet φ) : ∃ u : E, ∀ j, φ j u = (Pi.single i 1 : ι → ℝ) j := by
  let := Fintype.ofFinite ι
  obtain ⟨Φ, hΦ⟩ := CubeSection.mem_coordSet_iff_exists_dual.1 hi
  exact ⟨(Module.evalEquiv ℝ E).symm Φ, fun j => by
    rw [Module.apply_evalEquiv_symm_apply, hΦ]⟩

variable [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- The data shared by all of (c): a vector `u` with `φ j u = δᵢⱼ`, `φ i u = 1`, and
`Ψ (R × [-1, 1]) = P`. -/
private theorem exists_normalFormEquiv_image_eq [Finite ι] (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (hφ : IsAntipodalReps (polar P) φ) (hi : i ∈ CubeSection.coordSet φ) :
    ∃ (u : E) (hp : φ i u = 1),
      normalFormEquiv hp '' (((LinearMap.ker (φ i)).subtype ⁻¹' P) ×ˢ Icc (-1 : ℝ) 1) = P := by
  let := Fintype.ofFinite ι
  obtain ⟨u, hu⟩ := exists_vec_of_mem_coordSet hi
  have hp : φ i u = 1 := by simpa using hu i
  exact ⟨u, hp, image_normalFormEquiv_prod_Icc (hc.eq_setOf_forall_abs_le hP hfull hφ) hu hp⟩

omit [Fintype ι] in
/-- Part (c): the slice `R = P ∩ ker φ i` is a polytope in `ker φ i`: it is the image
of `P` under the first component of `Ψ⁻¹`, `x ↦ x - φ i x • u`. -/
theorem CentralAt.polytopeSet_preimage_ker_of_mem_coordSet_polar [Finite ι] (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (hφ : IsAntipodalReps (polar P) φ)
    (hi : i ∈ CubeSection.coordSet φ) :
    PolytopeSet ((LinearMap.ker (φ i)).subtype ⁻¹' P) := by
  let := Fintype.ofFinite ι
  obtain ⟨u, hp, himg⟩ := exists_normalFormEquiv_image_eq hP hfull hc hφ hi
  let π : E →ₗ[ℝ] LinearMap.ker (φ i) :=
    LinearMap.fst ℝ _ ℝ ∘ₗ (normalFormEquiv hp).symm.toLinearMap
  have hπ : ∀ x, π (normalFormEquiv hp x) = x.1 := fun x =>
    congrArg Prod.fst ((normalFormEquiv hp).symm_apply_apply x)
  have heq : (LinearMap.ker (φ i)).subtype ⁻¹' P = π.toAffineMap '' P := by
    conv_rhs => rw [← himg]
    rw [LinearMap.coe_toAffineMap, image_image]
    ext y
    constructor
    · intro hy
      exact ⟨(y, 0), ⟨hy, by norm_num⟩, hπ _⟩
    · rintro ⟨x, ⟨hx, -⟩, rfl⟩
      change π (normalFormEquiv hp x) ∈ (LinearMap.ker (φ i)).subtype ⁻¹' P
      rw [hπ]
      exact hx
  rw [heq]
  exact hP.image _

omit [Fintype ι] in
/-- Part (c): `dim ker φ i + 1 = dim E`, since `Ψ : ker φ i × ℝ ≃ E`. -/
theorem CentralAt.finrank_ker_add_one_of_mem_coordSet_polar [Finite ι] (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (hφ : IsAntipodalReps (polar P) φ)
    (hi : i ∈ CubeSection.coordSet φ) :
    finrank ℝ (LinearMap.ker (φ i)) + 1 = finrank ℝ E := by
  let := Fintype.ofFinite ι
  obtain ⟨u, hp, -⟩ := exists_normalFormEquiv_image_eq hP hfull hc hφ hi
  have := (normalFormEquiv hp).finrank_eq
  rwa [Module.finrank_prod, Module.finrank_self] at this

omit [Fintype ι] in
/-- Part (c): `s(P) = 3 s(R)` for the slice `R = P ∩ ker φ i`. -/
theorem CentralAt.faceCount_eq_three_mul_of_mem_coordSet_polar [Finite ι] (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (hφ : IsAntipodalReps (polar P) φ)
    (hi : i ∈ CubeSection.coordSet φ) :
    faceCount P = 3 * faceCount ((LinearMap.ker (φ i)).subtype ⁻¹' P) := by
  let := Fintype.ofFinite ι
  obtain ⟨u, hp, himg⟩ := exists_normalFormEquiv_image_eq hP hfull hc hφ hi
  conv_lhs => rw [← himg]
  rw [show (normalFormEquiv hp : LinearMap.ker (φ i) × ℝ → E) =
      (normalFormEquiv hp).toLinearMap.toAffineMap from rfl,
    faceCount_image_of_injective _ (normalFormEquiv hp).injective, faceCount_prod,
    faceCount_Icc (by norm_num), mul_comm]

omit [Fintype ι] in
/-- Part (c): if the slice `R = P ∩ ker φ i` is a Hanner polytope in
`ker φ i`, then `P` is a Hanner polytope. -/
theorem CentralAt.hanner_of_mem_coordSet_polar [Finite ι] (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (hφ : IsAntipodalReps (polar P) φ)
    (hi : i ∈ CubeSection.coordSet φ)
    (hH : Hanner ((LinearMap.ker (φ i)).subtype ⁻¹' P)) : Hanner P := by
  let := Fintype.ofFinite ι
  obtain ⟨u, hp, himg⟩ := exists_normalFormEquiv_image_eq hP hfull hc hφ hi
  have hu0 : u ≠ 0 := fun h => by simp [h] at hp
  have hR := hH.map (LinearMap.ker (φ i)).subtype (LinearMap.ker (φ i)).injective_subtype
  have hdisj : Disjoint ((⊤ : Submodule ℝ (LinearMap.ker (φ i))).map (LinearMap.ker (φ i)).subtype)
      (ℝ ∙ u) := by
    rw [Submodule.disjoint_def]
    intro x hx hxu
    obtain ⟨y, -, rfl⟩ := hx
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hxu
    have h0 : φ i y = 0 := y.property
    have : φ i (a • u) = a := by simp [hp]
    rw [ha] at this
    have ha0 : a = 0 := by rw [← this]; exact h0
    rw [← ha, ha0, zero_smul]
  have hprod := hR.prod (HannerIn.interval hu0) hdisj
  have hsup : (⊤ : Submodule ℝ (LinearMap.ker (φ i))).map (LinearMap.ker (φ i)).subtype ⊔
      ℝ ∙ u = ⊤ := by
    rw [Submodule.map_top, Submodule.range_subtype, eq_top_iff]
    intro x _
    rw [Submodule.mem_sup]
    exact ⟨x - φ i x • u, by simp [hp], φ i x • u, Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self u), sub_add_cancel _ _⟩
  have hset : (LinearMap.ker (φ i)).subtype '' ((LinearMap.ker (φ i)).subtype ⁻¹' P) +
      segment ℝ (-u) u = P := by
    conv_rhs => rw [← himg]
    rw [segment_neg_eq_image, ← image2_add]
    ext x
    constructor
    · rintro ⟨h, hh, _, ⟨t, ht, rfl⟩, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hh
      exact ⟨(y, t), ⟨hy, ht⟩, rfl⟩
    · rintro ⟨⟨h, t⟩, ⟨hh, ht⟩, rfl⟩
      exact ⟨h, ⟨h, hh, rfl⟩, t • u, ⟨t, ht, rfl⟩, rfl⟩
  rw [hsup, hset] at hprod
  exact hprod

end Slice

end KalaiD5
