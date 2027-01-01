/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.FullNormalForm
public import LeanPool.KalaiD5.LocalGeometry.PolarCubeSection
public import LeanPool.KalaiD5.Hanner.Count

/-!
# A coordinate vector splits off a segment

Let `v` be antipodal representatives of a centred, centrally symmetric, full-dimensional polytope
`Q`, and let `φ (v j) = δᵢⱼ` for all `j` (so `i ∈ J_v` by
`CubeSection.mem_coordSet_iff_exists_dual`). The set `R = conv ({0} ∪ {±vⱼ : j ≠ i})` is
written here as the slice `R = Q ∩ ker φ`, as a subset `(ker φ).subtype ⁻¹' Q` of `ker φ`; part (c)
identifies the two.

* (a) `ker_eq_span`: `ker φ = span {vⱼ : j ≠ i}`; `finrank_ker_add_one`: `dim ker φ + 1 = d`.
* (b) `normalFormEquiv_image_freeSum`: with `Ψ (h, t) = h + t • vᵢ` (`normalFormEquiv`),
  `Ψ (R ⊕ [-1, 1]) = Q`. The factors are in the order `ker φ × ℝ` fixed by `normalFormEquiv`.
* (c) `image_coe_preimage_ker`: `R = conv ({0} ∪ {±vⱼ : j ≠ i})`; `R` is a centred, centrally
  symmetric, full-dimensional polytope in `ker φ` (`polytopeSet_preimage_ker`,
  `centralAt_preimage_ker`, `fullDim_preimage_ker`); its vertices are `±vⱼ`, `j ≠ i`, when
  `d ≥ 2` (`extremePoints_image_coe_preimage_ker`), and `R = {0}` with `i` the only index when
  `d = 1` (`preimage_ker_of_finrank_eq_one`).
* (d) `exists_mem_coordSet_of_image_freeSum`: conversely, if `Ψ' (R' ⊕ [-1, 1]) = Q` for a linear
  isomorphism `Ψ'`, then `Ψ' (0, 1) = ±v k` for some `k ∈ J_v`. No hypothesis on `R'` is needed:
  `(0, 1)` is the unique maximiser of the last coordinate on the free sum, and every vertex of the
  free sum lies in its generating set.
* (e) `faceCount_eq_three_mul`: `s(Q) = 3 s(R)`. This holds also for
  `d = 1`, where `R = {0}`, so no hypothesis `d ≥ 2` is made.

Everything here is general: no reference to the dimension-five ambient space.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

namespace IsAntipodalReps

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} [DecidableEq ι]
  {Q : Set E} {v : ι → E} {i : ι} {φ : Module.Dual ℝ E}

/-! ### Auxiliary facts -/

omit [DecidableEq ι] in
/-- `0 ∈ Q`: it is the midpoint of `v i` and `-v i`. -/
private theorem zero_mem (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q) (i : ι) : (0 : E) ∈ Q := by
  have := hQ.convex (h.mem i) (h.neg_mem i) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  simpa using this

/-- `φ (v j) = 0` for `j ≠ i`. -/
private theorem apply_eq_zero (hφ : ∀ j, φ (v j) = (Pi.single i 1 : ι → ℝ) j) {j : ι}
    (hj : j ≠ i) : φ (v j) = 0 := by
  simp [hφ, hj]

/-- `φ (v i) = 1`. -/
private theorem apply_self (hφ : ∀ j, φ (v j) = (Pi.single i 1 : ι → ℝ) j) : φ (v i) = 1 := by
  simp [hφ]

omit [DecidableEq ι] in
/-- A representative `v j` that is a multiple `u • v k` with `|u| ≤ 1` is `v k` itself. -/
private theorem eq_of_eq_smul (h : IsAntipodalReps Q v) {j k : ι} {u : ℝ} (hu : u ∈ Icc (-1) 1)
    (hjk : v j = u • v k) : j = k := by
  rcases hu.1.eq_or_lt with rfl | hu1
  · exact absurd (Set.disjoint_left.1 h.disjoint (mem_range_self j) ⟨k, by simp [hjk]⟩) id
  rcases hu.2.eq_or_lt with rfl | hu2
  · exact h.injective (by simpa using hjk)
  have hj : v j ∈ extremePoints ℝ Q := by
    rw [h.extremePoints_eq]; exact Or.inl (mem_range_self j)
  have hseg : v j ∈ openSegment ℝ (-v k) (v k) :=
    ⟨(1 - u) / 2, (1 + u) / 2, by linarith, by linarith, by ring, by rw [hjk]; module⟩
  have h1 := ((mem_extremePoints.1 hj).2 _ (h.neg_mem k) _ (h.mem k) hseg)
  have h2 : (2 : ℝ) • v k = 0 := by
    rw [two_smul]; nth_rw 1 [← neg_neg (v k), h1.1, h1.2, neg_add_cancel]
  exact absurd ((smul_eq_zero.1 h2).resolve_left two_ne_zero) (h.ne_zero k)

/-- The slice `R = Q ∩ ker φ`, seen in `E`. -/
private theorem image_coe_eq_inter :
    Subtype.val '' ((LinearMap.ker φ).subtype ⁻¹' Q) = Q ∩ LinearMap.ker φ := by
  ext x
  simp [and_comm]

omit [DecidableEq ι] in
/-- The projection `x ↦ x - φ x • p` along `p`. -/
private noncomputable def proj (φ : Module.Dual ℝ E) (p : E) : E →ₗ[ℝ] E :=
  LinearMap.id - φ.smulRight p

omit [DecidableEq ι] in
@[simp]
private theorem proj_apply (φ : Module.Dual ℝ E) (p x : E) : proj φ p x = x - φ x • p :=
  rfl

/-- The projection `x ↦ x - φ x • v i` along `v i` maps `Q` into `conv ({0} ∪ {±vⱼ : j ≠ i})`. -/
private theorem image_proj_subset (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q)
    (hφ : ∀ j, φ (v j) = (Pi.single i 1 : ι → ℝ) j) :
    proj φ (v i) '' Q ⊆
      convexHull ℝ (insert 0 (v '' {j | j ≠ i} ∪ -(v '' {j | j ≠ i}))) := by
  rw [h.convexHull_eq hQ, LinearMap.image_convexHull]
  refine convexHull_mono ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨j, rfl | rfl⟩ : ∃ j, x = v j ∨ x = -v j := by
    rcases hx with ⟨j, rfl⟩ | ⟨j, hj⟩
    · exact ⟨j, Or.inl rfl⟩
    · exact ⟨j, Or.inr (by rw [hj, neg_neg])⟩
  all_goals
    by_cases hji : j = i
    · subst hji; left; simp [apply_self hφ]
    · right
      simp only [proj_apply, apply_eq_zero hφ hji, zero_smul, sub_zero, map_neg]
      first
        | exact Or.inl ⟨j, hji, rfl⟩
        | exact Or.inr ⟨j, hji, by rw [neg_neg]⟩

/-- `conv ({0} ∪ {±vⱼ : j ≠ i}) ⊆ Q ∩ ker φ`. -/
private theorem convexHull_subset (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q)
    (hφ : ∀ j, φ (v j) = (Pi.single i 1 : ι → ℝ) j) :
    convexHull ℝ (insert 0 (v '' {j | j ≠ i} ∪ -(v '' {j | j ≠ i}))) ⊆
      Q ∩ LinearMap.ker φ := by
  refine convexHull_min ?_ (hQ.convex.inter (LinearMap.ker φ).convex)
  rintro x (rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, hx⟩)
  · exact ⟨h.zero_mem hQ i, by simp⟩
  · exact ⟨h.mem j, apply_eq_zero hφ hj⟩
  · obtain rfl : x = -v j := by rw [hx, neg_neg]
    exact ⟨h.neg_mem j, by simp [apply_eq_zero hφ hj]⟩

/-! ### (a) The kernel of `φ` -/

/-- Part (a): `ker φ = span {vⱼ : j ≠ i}`. -/
theorem ker_eq_span (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q) (hfull : FullDim Q)
    (hφ : ∀ j, φ (v j) = (Pi.single i 1 : ι → ℝ) j) :
    LinearMap.ker φ = Submodule.span ℝ (v '' {j | j ≠ i}) := by
  have hle : Submodule.span ℝ (v '' {j | j ≠ i}) ≤ LinearMap.ker φ :=
    Submodule.span_le.2 (by rintro _ ⟨j, hj, rfl⟩; exact apply_eq_zero hφ hj)
  refine le_antisymm (fun x hx ↦ ?_) hle
  have hr : range v = insert (v i) (v '' {j | j ≠ i}) := by
    ext y
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : j = i
      · left; rw [hj]
      · right; exact ⟨j, hj, rfl⟩
    · rintro (rfl | ⟨j, -, rfl⟩) <;> exact mem_range_self _
  have hx' : x ∈ Submodule.span ℝ (range v) := by
    rw [h.span_eq_top hQ hfull]; exact Submodule.mem_top
  rw [hr, Submodule.mem_span_insert] at hx'
  obtain ⟨a, z, hz, rfl⟩ := hx'
  have hφz : φ z = 0 := hle hz
  have ha : a = 0 := by
    have := LinearMap.mem_ker.1 hx
    simpa [hφz, apply_self hφ] using this
  simpa [ha] using hz

omit [DecidableEq ι] in
/-- Part (a): `dim ker φ + 1 = d`, since `φ (v i) = 1` makes `φ` surjective. -/
theorem finrank_ker_add_one [FiniteDimensional ℝ E] (hp : φ (v i) = 1) :
    finrank ℝ (LinearMap.ker φ) + 1 = finrank ℝ E := by
  have hrange : LinearMap.range φ = ⊤ :=
    LinearMap.range_eq_top.2 fun r ↦ ⟨r • v i, by simp [hp]⟩
  have := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, Module.finrank_self] at this
  omega

/-! ### (b) `Q` is the free sum `R ⊕ [-1, 1]` -/

/-- Part (b): `Ψ (R ⊕ [-1, 1]) = Q` for `Ψ (h, t) = h + t • v i` and the slice
`R = Q ∩ ker φ`. -/
theorem normalFormEquiv_image_freeSum (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q)
    (hφ : ∀ j, φ (v j) = (Pi.single i 1 : ι → ℝ) j) (hp : φ (v i) = 1) :
    normalFormEquiv hp '' convexHull ℝ
        ((((LinearMap.ker φ).subtype ⁻¹' Q) ×ˢ {0}) ∪ ({0} ×ˢ Set.Icc (-1 : ℝ) 1)) = Q := by
  rw [show (normalFormEquiv hp : LinearMap.ker φ × ℝ → E) = (normalFormEquiv hp).toLinearMap
      from rfl, LinearMap.image_convexHull, image_union]
  refine Subset.antisymm (convexHull_min (union_subset ?_ ?_) hQ.convex) ?_
  · rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
    obtain rfl : t = 0 := ht
    simpa using hy
  · rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
    obtain rfl : y = 0 := hy
    have := hQ.convex (h.neg_mem i) (h.mem i) (a := (1 - t) / 2) (b := (1 + t) / 2)
      (by linarith [ht.2]) (by linarith [ht.1]) (by ring)
    convert this using 1
    simp only [LinearEquiv.coe_toLinearMap, normalFormEquiv_apply, ZeroMemClass.coe_zero, zero_add]
    module
  · refine (h.convexHull_eq hQ).trans_subset (convexHull_mono ?_)
    obtain hmem : ∀ j, ∀ s : ℝ, (s = 1 ∨ s = -1) → s • v j ∈ (normalFormEquiv hp).toLinearMap ''
        (((LinearMap.ker φ).subtype ⁻¹' Q) ×ˢ {0}) ∪
        (normalFormEquiv hp).toLinearMap '' ({0} ×ˢ Set.Icc (-1 : ℝ) 1) := by
      intro j s hs
      by_cases hji : j = i
      · subst hji
        refine Or.inr ⟨(0, s), ⟨rfl, ?_⟩, by simp⟩
        rcases hs with rfl | rfl <;> norm_num
      · refine Or.inl ⟨(⟨s • v j, by simp [apply_eq_zero hφ hji]⟩, 0), ⟨h.smul_mem hs j, rfl⟩,
          by simp⟩
    rintro x (⟨j, rfl⟩ | ⟨j, hj⟩)
    · simpa using hmem j 1 (Or.inl rfl)
    · obtain rfl : x = -v j := by rw [hj, neg_neg]
      simpa using hmem j (-1) (Or.inr rfl)

/-! ### (c) The slice `R` -/

/-- Part (c): the slice `R = Q ∩ ker φ` is `conv ({0} ∪ {±vⱼ : j ≠ i})`. -/
theorem image_coe_preimage_ker (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q)
    (hφ : ∀ j, φ (v j) = (Pi.single i 1 : ι → ℝ) j) :
    Subtype.val '' ((LinearMap.ker φ).subtype ⁻¹' Q) =
      convexHull ℝ (insert 0 (v '' {j | j ≠ i} ∪ -(v '' {j | j ≠ i}))) := by
  rw [image_coe_eq_inter]
  refine Subset.antisymm (fun x hx ↦ ?_) (h.convexHull_subset hQ hφ)
  have hx0 : φ x = 0 := hx.2
  have : proj φ (v i) x = x := by simp [hx0]
  exact this ▸ h.image_proj_subset hQ hφ ⟨x, hx.1, rfl⟩

/-- Part (c): the slice `R = Q ∩ ker φ` is a polytope in `ker φ`: it is the image of
`Q` under the projection `x ↦ x - φ x • v i` onto `ker φ`. -/
theorem polytopeSet_preimage_ker (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q)
    (hφ : ∀ j, φ (v j) = (Pi.single i 1 : ι → ℝ) j) :
    PolytopeSet ((LinearMap.ker φ).subtype ⁻¹' Q) := by
  let π : E →ₗ[ℝ] LinearMap.ker φ := LinearMap.codRestrict (LinearMap.ker φ)
    (proj φ (v i)) fun x ↦ by simp [apply_self hφ]
  have hπ : ∀ x, (π x : E) = x - φ x • v i := fun x ↦ rfl
  have heq : (LinearMap.ker φ).subtype ⁻¹' Q = π.toAffineMap '' Q := by
    ext y
    constructor
    · intro hy
      have hy0 : φ y = 0 := y.property
      exact ⟨y, hy, Subtype.ext (by rw [LinearMap.coe_toAffineMap, hπ, hy0, zero_smul, sub_zero])⟩
    · rintro ⟨x, hx, rfl⟩
      have := (h.convexHull_subset hQ hφ (h.image_proj_subset hQ hφ ⟨x, hx, rfl⟩)).1
      change ((π x : LinearMap.ker φ) : E) ∈ Q
      rw [hπ]
      simpa using this
  rw [heq]
  exact hQ.image _

omit [DecidableEq ι] in
/-- Part (c): the slice `R = Q ∩ ker φ` is centrally symmetric about `0`. -/
theorem centralAt_preimage_ker (hc : CentralAt 0 Q) :
    CentralAt 0 ((LinearMap.ker φ).subtype ⁻¹' Q) := by
  intro y hy
  have hy' : -(y : E) ∈ Q := by simpa [Equiv.pointReflection_apply] using hc _ hy
  rw [mem_preimage]
  convert hy' using 1
  simp [Equiv.pointReflection_apply]

omit [DecidableEq ι] in
/-- Part (c): the slice `R = Q ∩ ker φ` is full-dimensional in `ker φ`, since `0` is
a core point of `Q`. -/
theorem fullDim_preimage_ker (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q) :
    FullDim ((LinearMap.ker φ).subtype ⁻¹' Q) := by
  refine fullDim_of_core fun y ↦ ?_
  obtain ⟨t, ht, hy⟩ := hc.core_zero hQ hfull (y : E)
  exact ⟨t, ht, by simpa using hy⟩

/-- Part (c): for `d ≥ 2` the vertices of the slice `R = Q ∩ ker φ` are the points
`±vⱼ`, `j ≠ i`. -/
theorem extremePoints_image_coe_preimage_ker [FiniteDimensional ℝ E]
    (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q) (hfull : FullDim Q)
    (hφ : ∀ j, φ (v j) = (Pi.single i 1 : ι → ℝ) j) (h2 : 2 ≤ finrank ℝ E) :
    Set.extremePoints ℝ (Subtype.val '' ((LinearMap.ker φ).subtype ⁻¹' Q)) =
      v '' {j | j ≠ i} ∪ -(v '' {j | j ≠ i}) := by
  rw [h.image_coe_preimage_ker hQ hφ]
  obtain ⟨j, hj⟩ : ∃ j, j ≠ i := by
    by_contra hne
    push Not at hne
    have hker := h.ker_eq_span hQ hfull hφ
    have hemp : v '' {j | j ≠ i} = ∅ := by simp [hne]
    rw [hemp, Submodule.span_empty] at hker
    have := finrank_ker_add_one (apply_self hφ)
    rw [hker, finrank_bot] at this
    omega
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rcases extremePoints_convexHull_subset hx with rfl | hx'
    · have hseg : (0 : E) ∈ openSegment ℝ (v j) (-v j) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp⟩
      have := ((mem_extremePoints.1 hx).2 _
        (subset_convexHull ℝ _ (mem_insert_of_mem _ (Or.inl ⟨j, hj, rfl⟩))) _
        (subset_convexHull ℝ _ (mem_insert_of_mem _ (Or.inr ⟨j, hj, by simp⟩))) hseg).1
      exact absurd this (h.ne_zero j)
    · exact hx'
  · refine inter_extremePoints_subset_extremePoints_of_subset
      ((h.convexHull_subset hQ hφ).trans inter_subset_left)
      ⟨subset_convexHull ℝ _ (mem_insert_of_mem _ hx), ?_⟩
    rw [h.extremePoints_eq]
    exact union_subset_union (image_subset_range _ _) (neg_subset_neg.2 (image_subset_range _ _)) hx

/-- Part (c): for `d = 1` the index `i` is the only index and `R = {0}`. -/
theorem preimage_ker_of_finrank_eq_one [FiniteDimensional ℝ E] (h : IsAntipodalReps Q v)
    (hQ : PolytopeSet Q) (hφ : ∀ j, φ (v j) = (Pi.single i 1 : ι → ℝ) j)
    (h1 : finrank ℝ E = 1) :
    (∀ j, j = i) ∧ Subtype.val '' ((LinearMap.ker φ).subtype ⁻¹' Q) = {0} := by
  have hk := finrank_ker_add_one (apply_self hφ)
  rw [h1] at hk
  have hbot : LinearMap.ker φ = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  refine ⟨fun j ↦ by_contra fun hj ↦ ?_, ?_⟩
  · have : v j ∈ LinearMap.ker φ := apply_eq_zero hφ hj
    rw [hbot, Submodule.mem_bot] at this
    exact h.ne_zero j this
  · rw [image_coe_eq_inter, hbot, Submodule.bot_coe, inter_singleton_of_mem (h.zero_mem hQ i)]

/-! ### (d) The converse -/

omit [DecidableEq ι] in
/-- On the free sum `S' = R' ⊕ [-1, 1]`, the last coordinate is at most `1`, with equality only at
`(0, 1)`. -/
private theorem snd_le_one_of_mem_freeSum {U' : Type*} [AddCommGroup U'] [Module ℝ U'] {R' : Set U'}
    {x : U' × ℝ} (hx : x ∈ convexHull ℝ ((R' ×ˢ {0}) ∪ ({0} ×ˢ Set.Icc (-1 : ℝ) 1))) :
    x.2 ≤ 1 ∧ (x.2 = 1 → x = (0, 1)) := by
  refine (convexHull_min (t := {x : U' × ℝ | x.2 ≤ 1 ∧ (x.2 = 1 → x = (0, 1))}) ?_ ?_) hx
  · rintro ⟨y, t⟩ (⟨-, ht⟩ | ⟨hy, ht⟩)
    · obtain rfl : t = 0 := ht
      norm_num
    · obtain rfl : y = 0 := hy
      exact ⟨ht.2, fun h1 ↦ by simp only at h1; rw [h1]⟩
  · intro x hx y hy a b ha hb hab
    have hx1 := hx.1
    have hy1 := hy.1
    simp only [mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    refine ⟨by nlinarith, fun h1 ↦ ?_⟩
    rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simpa using hy.2 (by linarith)
    rcases hb.eq_or_lt with rfl | hb'
    · obtain rfl : a = 1 := by linarith
      simpa using hx.2 (by linarith)
    have hx1' : x.2 = 1 := by nlinarith
    have hy1' : y.2 = 1 := by nlinarith
    rw [hx.2 hx1', hy.2 hy1', ← add_smul, hab, one_smul]

/-- Part (d): if a linear isomorphism `Ψ'` maps the free sum `R' ⊕ [-1, 1]` onto `Q`,
then `Ψ' (0, 1) = ±v k` for some `k ∈ J_v`. No hypothesis on `R'` is needed. -/
theorem exists_mem_coordSet_of_image_freeSum (h : IsAntipodalReps Q v) {U' : Type*}
    [AddCommGroup U'] [Module ℝ U'] (Ψ' : (U' × ℝ) ≃ₗ[ℝ] E) (R' : Set U')
    (himg : Ψ' '' convexHull ℝ ((R' ×ˢ {0}) ∪ ({0} ×ˢ Set.Icc (-1 : ℝ) 1)) = Q) :
    ∃ k ∈ CubeSection.coordSet v, Ψ' (0, 1) = v k ∨ Ψ' (0, 1) = -v k := by
  set G : Set (U' × ℝ) := (R' ×ˢ {0}) ∪ ({0} ×ˢ Set.Icc (-1 : ℝ) 1) with hG
  -- `(0, 1)` is a vertex of the free sum
  have hS' : ((0 : U'), (1 : ℝ)) ∈ extremePoints ℝ (convexHull ℝ G) := by
    refine ⟨subset_convexHull ℝ G (Or.inr ⟨rfl, by norm_num⟩), fun x₁ hx₁ x₂ hx₂ hx ↦ ?_⟩
    obtain ⟨a, b, ha, hb, hab, hx⟩ := hx
    have h2 := congrArg Prod.snd hx
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h2
    have h₁ := snd_le_one_of_mem_freeSum hx₁
    have h₂ := snd_le_one_of_mem_freeSum hx₂
    exact h₁.2 (by nlinarith [h₁.1, h₂.1])
  -- vertices of `Q` are images of vertices of the free sum
  have hext : extremePoints ℝ Q = Ψ' '' extremePoints ℝ (convexHull ℝ G) := by
    rw [← himg, image_extremePoints]
  have hmemQ : Ψ' (0, 1) ∈ extremePoints ℝ Q := hext ▸ mem_image_of_mem _ hS'
  rw [h.extremePoints_eq] at hmemQ
  obtain ⟨k, s, hs, hk⟩ : ∃ k, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ Ψ' (0, 1) = s • v k := by
    rcases hmemQ with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k, 1, Or.inl rfl, by simp [hk]⟩
    · exact ⟨k, -1, Or.inr rfl, by rw [neg_one_smul, hk, neg_neg]⟩
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hvk : Ψ' (0, s) = v k := by
    have : ((0 : U'), s) = s • ((0 : U'), (1 : ℝ)) := by simp
    rw [this, map_smul, hk, smul_smul, hss, one_smul]
  refine ⟨k, ?_, ?_⟩
  · rw [CubeSection.mem_coordSet_iff_exists_dual]
    refine ⟨s • ((LinearMap.snd ℝ U' ℝ) ∘ₗ Ψ'.symm.toLinearMap), fun j ↦ ?_⟩
    by_cases hjk : j = k
    · rw [hjk, ← hvk]
      simp [hss]
    · have hj : v j ∈ extremePoints ℝ Q := by
        rw [h.extremePoints_eq]; exact Or.inl (mem_range_self j)
      rw [hext] at hj
      obtain ⟨y, hy, hyj⟩ := hj
      rcases extremePoints_convexHull_subset hy with ⟨-, hy2⟩ | ⟨hy1, hy2⟩
      · have hy2' : y.2 = 0 := hy2
        simp [← hyj, hy2', hjk]
      · have hy1' : y.1 = 0 := hy1
        have hyy : y = y.2 • ((0 : U'), (1 : ℝ)) := by ext <;> simp [hy1']
        have : v j = (y.2 * s) • v k := by
          rw [← hyj]
          conv_lhs => rw [hyy]
          rw [map_smul, hk, smul_smul]
        refine absurd (h.eq_of_eq_smul ⟨?_, ?_⟩ this) hjk <;>
          rcases hs with rfl | rfl <;> simp <;> linarith [hy2.1, hy2.2]
  · rcases hs with rfl | rfl
    · left; simpa using hk
    · right; simpa using hk

/-! ### (e) The face count -/

/-- The segment count: `s(Q) = 3 s(R)` for the slice `R = Q ∩ ker φ`. This needs no
hypothesis `d ≥ 2`: for `d = 1`, `R = {0}` and both sides are `3`. -/
theorem faceCount_eq_three_mul [FiniteDimensional ℝ E] (h : IsAntipodalReps Q v)
    (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q)
    (hφ : ∀ j, φ (v j) = (Pi.single i 1 : ι → ℝ) j) (hp : φ (v i) = 1) :
    faceCount Q = 3 * faceCount ((LinearMap.ker φ).subtype ⁻¹' Q) := by
  have hR := h.polytopeSet_preimage_ker hQ hφ
  have hR0 := (centralAt_preimage_ker hc).core_zero hR (fullDim_preimage_ker hQ hc hfull)
  have hI0 : ∀ y : ℝ, ∃ t : ℝ, 0 < t ∧ t • y ∈ Set.Icc (-1 : ℝ) 1 := fun y ↦
    ⟨1 / (1 + |y|), by positivity, by
      rw [smul_eq_mul, mem_Icc, ← abs_le, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 /
        (1 + |y|))]
      rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith⟩
  conv_lhs => rw [← h.normalFormEquiv_image_freeSum hQ hφ hp]
  rw [show (normalFormEquiv hp : LinearMap.ker φ × ℝ → E) =
      (normalFormEquiv hp).toLinearMap.toAffineMap from rfl,
    faceCount_image_of_injective _ (normalFormEquiv hp).injective,
    faceCount_freeSum hR (polytopeSet_Icc _ _) hR0 hI0, faceCount_Icc (by norm_num), mul_comm]

end IsAntipodalReps

end KalaiD5
