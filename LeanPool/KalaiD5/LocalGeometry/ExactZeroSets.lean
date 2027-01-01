/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.DependencyBodyFacets
public import LeanPool.KalaiD5.LocalGeometry.DifferenceBody
public import LeanPool.KalaiD5.LocalGeometry.FullDifference

/-!
# Exact zero sets and strictly antipodal pairs

Setting (S): `F` is a polytope with core point `0` in a finite-dimensional real vector space `W`,
and `e : ι ≃ {G : Face F // G.rank = finrank ℝ W}` indexes its facets by a finite type. We write
`G i` for `((e i : Face F) : Set W)` and `ν i` for `facetNormal F (G i)`. For a face `A`, the
missing set is `{i | ¬ A ⊆ G i}`; the exact zero set of `z : ι → ℝ` is `{i | z i = 0}`. Support
sets are written inline: `F^ℓ = {x ∈ F | ∀ y ∈ F, ℓ y ≤ ℓ x}` and
`F^(-ℓ) = {x ∈ F | ∀ y ∈ F, ℓ x ≤ ℓ y}`.

* `exists_mem_depBody_of_ne_zero` (part (a)): for `ℓ ≠ 0`, the dependency body has a point whose
  exact zero set is the intersection of the missing sets of `F^ℓ` and `F^(-ℓ)`.
* `exists_argmax_eq_of_mem_depBody` (part (b)): conversely, two nonempty proper faces `A`, `B` whose
  missing sets meet in an exact zero set are `F^ℓ` and `F^(-ℓ)` for some `ℓ ≠ 0`.
* `isStrictlyAntipodal_iff_exists_mem_depBody`, `isStrictlyAntipodal_of_forall_mem_or_mem`
  (parts (c), (d)): the vertex case; disjoint missing sets give a strict pair.
* `faceCount_sub_self_eq_one_add_natCard_exists_mem_depBody`,
  `natCard_isStrictlyAntipodal_eq_natCard_exists_mem_depBody`: the
  nonempty faces of `F - F` other than `F - F` correspond to the ordered pairs of (b), and the
  ordered strict pairs to the vertex pairs of (c).
* `faceCount_sub_self_eq_one_add_finsum_depBodyFace`,
  `natCard_isStrictlyAntipodal_eq_finsum_depBodyFace` (part (c) of the dependency body faces
  lemma): the same counts as sums over the nonempty faces `L` of the dependency
  body, reindexed by `depBodyFaceEquiv`; the exact zero set of `L` is
  `z(L) = {i | z i = 0 for all z ∈ L}`.

All faces are geometric (`IsFaceOf`, `Face`); no incidence certificate or numerical condition is
assumed. The nonvanishing of `ℓ` comes from `F^ℓ ≠ F`, not from C's pointed cones.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

namespace PolytopeSet

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {F : Set W}

/-- The minimizers of `ℓ` are the maximizers of `-ℓ`. -/
private theorem setOf_le_eq_argmax_neg (ℓ : Module.Dual ℝ W) :
    {x ∈ F | ∀ y ∈ F, ℓ x ≤ ℓ y} = {x ∈ F | ∀ y ∈ F, (-ℓ) y ≤ (-ℓ) x} := by
  simp only [LinearMap.neg_apply, neg_le_neg_iff]

/-- Every point of `F` maximizes the zero functional. -/
private theorem argmax_zero :
    {x ∈ F | ∀ y ∈ F, (0 : Module.Dual ℝ W) y ≤ (0 : Module.Dual ℝ W) x} = F := by
  simp

/-- A nonzero functional is not constant on a set with core point `0`: `F^ℓ ≠ F`. -/
private theorem argmax_ne_of_ne_zero (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    {ℓ : Module.Dual ℝ W} (hℓ : ℓ ≠ 0) : {x ∈ F | ∀ y ∈ F, ℓ y ≤ ℓ x} ≠ F := by
  intro h
  have hmax : ∀ x ∈ F, ∀ y ∈ F, ℓ y ≤ ℓ x := fun x hx ↦
    (by rw [h]; exact hx : x ∈ {x ∈ F | ∀ y ∈ F, ℓ y ≤ ℓ x}).2
  have hF0 := zero_mem_of_core h0
  refine hℓ (LinearMap.ext fun x ↦ ?_)
  obtain ⟨t, ht, htx⟩ := h0 x
  have h1 := hmax 0 hF0 _ htx
  have h2 := hmax _ htx 0 hF0
  rw [map_zero, map_smul, smul_eq_mul] at h1 h2
  simpa [ht.ne'] using le_antisymm h1 h2

/-- A singleton support set consists of a vertex. -/
private theorem mem_extremePoints_of_argmax_eq (hF : Convex ℝ F) {ℓ : Module.Dual ℝ W} {a : W}
    (h : {x ∈ F | ∀ y ∈ F, ℓ y ≤ ℓ x} = {a}) : a ∈ extremePoints ℝ F :=
  isExtreme_singleton.1 (h ▸ (isFaceOf_argmax hF ℓ).isExtreme)

/-- If `A = F^ℓ` and `B = F^(-ℓ)`, then `A - B` is the support set `(F - F)^ℓ`. -/
private theorem sub_eq_argmax_sub {A B : Set W} {ℓ : Module.Dual ℝ W}
    (hA : {x ∈ F | ∀ y ∈ F, ℓ y ≤ ℓ x} = A) (hB : {x ∈ F | ∀ y ∈ F, ℓ x ≤ ℓ y} = B) :
    A - B = {x ∈ F - F | ∀ y ∈ F - F, ℓ y ≤ ℓ x} := by
  rw [argmax_sub, ← setOf_le_eq_argmax_neg, hA, hB]

/-- If `A = F^ℓ` and `B = F^(-ℓ)`, then `A` and `B` are recovered from `A - B` as `α(A - B)` and
`β(A - B)`. -/
private theorem setOf_exists_sub_mem_sub (hF : PolytopeSet F) {A B : Set W}
    (h : ∃ ℓ : Module.Dual ℝ W,
      {x ∈ F | ∀ y ∈ F, ℓ y ≤ ℓ x} = A ∧ {x ∈ F | ∀ y ∈ F, ℓ x ≤ ℓ y} = B) :
    {a ∈ F | ∃ b ∈ F, a - b ∈ A - B} = A ∧ {b ∈ F | ∃ a ∈ F, a - b ∈ A - B} = B := by
  obtain ⟨ℓ, hA, hB⟩ := h
  rw [sub_eq_argmax_sub hA hB, hF.setOf_exists_sub_mem_argmax_left,
    hF.setOf_exists_sub_mem_argmax_right, ← setOf_le_eq_argmax_neg]
  exact ⟨hA, hB⟩

variable [FiniteDimensional ℝ W] {ι : Type*} [Fintype ι]
  (e : ι ≃ {G : Face F // G.rank = finrank ℝ W})

/-- Part (a): for a nonzero functional `ℓ`, the dependency body of the facet
normals has a point whose exact zero set is `Z_A ∩ Z_B`, the facets missing both `A = F^ℓ` and
`B = F^(-ℓ)`. The positive cone expressions of `ℓ` at `A` and of `-ℓ` at `B`
(`argmax_eq_iff_exists_pos`) are added and normalized; their coefficient sum is positive, since
otherwise `ℓ = 0`. -/
theorem exists_mem_depBody_of_ne_zero (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) (ℓ : Module.Dual ℝ W) (hℓ : ℓ ≠ 0) :
    ∃ z ∈ depBody fun i ↦ facetNormal F ((e i : Face F) : Set W),
      {i | z i = 0} = {i | ¬ {x ∈ F | ∀ y ∈ F, ℓ y ≤ ℓ x} ⊆ ((e i : Face F) : Set W)} ∩
        {i | ¬ {x ∈ F | ∀ y ∈ F, ℓ x ≤ ℓ y} ⊆ ((e i : Face F) : Set W)} := by
  classical
  have hne : F.Nonempty := ⟨0, zero_mem_of_core h0⟩
  obtain ⟨a, ha_pos, ha_zero, ha⟩ := (argmax_eq_iff_exists_pos hF h0 e
    (isFaceOf_argmax hF.convex ℓ) (hF.argmax_nonempty hne ℓ) (argmax_ne_of_ne_zero h0 hℓ) ℓ).1 rfl
  obtain ⟨b, hb_pos, hb_zero, hb⟩ := (argmax_eq_iff_exists_pos hF h0 e
    (isFaceOf_argmax hF.convex (-ℓ)) (hF.argmax_nonempty hne (-ℓ))
    (argmax_ne_of_ne_zero h0 (neg_ne_zero.2 hℓ)) (-ℓ)).1 rfl
  rw [← setOf_le_eq_argmax_neg] at hb_pos hb_zero
  set A := {x ∈ F | ∀ y ∈ F, ℓ y ≤ ℓ x}
  set B := {x ∈ F | ∀ y ∈ F, ℓ x ≤ ℓ y}
  have ha0 : ∀ i, 0 ≤ a i := fun i ↦ by
    by_cases h : A ⊆ ((e i : Face F) : Set W)
    · exact (ha_pos i h).le
    · exact (ha_zero i h).ge
  have hb0 : ∀ i, 0 ≤ b i := fun i ↦ by
    by_cases h : B ⊆ ((e i : Face F) : Set W)
    · exact (hb_pos i h).le
    · exact (hb_zero i h).ge
  have hab0 : ∀ i, 0 ≤ a i + b i := fun i ↦ add_nonneg (ha0 i) (hb0 i)
  set s := ∑ i, (a i + b i) with hs
  -- the coefficient sum is positive: otherwise every `a i` vanishes and `ℓ = 0`
  have hspos : 0 < s := by
    refine (Finset.sum_nonneg fun i _ ↦ hab0 i).lt_of_ne fun hs0 ↦ hℓ ?_
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hab0 i).1 hs0.symm
    rw [ha]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [le_antisymm (by linarith [hzero i hi, hb0 i]) (ha0 i), zero_smul]
  refine ⟨fun i ↦ (a i + b i) / s, ⟨fun i ↦ div_nonneg (hab0 i) hspos.le, ?_, ?_⟩, ?_⟩
  · simp only [div_eq_inv_mul, mul_smul, ← Finset.smul_sum, add_smul, Finset.sum_add_distrib, ← ha,
      ← hb, add_neg_cancel, smul_zero]
  · rw [← Finset.sum_div, div_self hspos.ne']
  · ext i
    simp only [mem_ofPred_eq, mem_inter_iff, div_eq_zero_iff, hspos.ne', or_false]
    by_cases hA : A ⊆ ((e i : Face F) : Set W)
    · simp only [hA, not_true_eq_false, false_and, iff_false]
      exact (add_pos_of_pos_of_nonneg (ha_pos i hA) (hb0 i)).ne'
    · by_cases hB : B ⊆ ((e i : Face F) : Set W)
      · simp only [hB, not_true_eq_false, and_false, iff_false]
        exact (add_pos_of_nonneg_of_pos (ha0 i) (hb_pos i hB)).ne'
      · simp [hA, hB, ha_zero i hA, hb_zero i hB]

/-- Part (b): if `A` and `B` are nonempty faces of `F` different from `F`
and some point `z` of the dependency body has exact zero set `Z_A ∩ Z_B`, then `A = F^ℓ` and
`B = F^(-ℓ)` for some `ℓ ≠ 0`. The point `z` is split as `a + b`, halving it on the facets
containing both faces, and `ℓ = ∑ a i • ν i`; then `-ℓ = ∑ b i • ν i` and
`argmax_eq_iff_exists_pos` applies to both. `ℓ ≠ 0` since `F^0 = F ≠ A`. -/
theorem exists_argmax_eq_of_mem_depBody (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {A B : Set W} (hA : IsFaceOf A F)
    (hAne : A.Nonempty) (hAF : A ≠ F) (hB : IsFaceOf B F) (hBne : B.Nonempty) (hBF : B ≠ F)
    {z : ι → ℝ} (hz : z ∈ depBody fun i ↦ facetNormal F ((e i : Face F) : Set W))
    (hzA : {i | z i = 0} =
      {i | ¬ A ⊆ ((e i : Face F) : Set W)} ∩ {i | ¬ B ⊆ ((e i : Face F) : Set W)}) :
    ∃ ℓ : Module.Dual ℝ W, ℓ ≠ 0 ∧ {x ∈ F | ∀ y ∈ F, ℓ y ≤ ℓ x} = A ∧
      {x ∈ F | ∀ y ∈ F, ℓ x ≤ ℓ y} = B := by
  classical
  have hzi : ∀ i, z i = 0 ↔ ¬ A ⊆ ((e i : Face F) : Set W) ∧ ¬ B ⊆ ((e i : Face F) : Set W) :=
    fun i ↦ Set.ext_iff.1 hzA i
  have hzpos : ∀ i, (A ⊆ ((e i : Face F) : Set W) ∨ B ⊆ ((e i : Face F) : Set W)) → 0 < z i :=
    fun i hi ↦ (hz.1 i).lt_of_ne fun h ↦ by
      rcases hi with hi | hi
      · exact ((hzi i).1 h.symm).1 hi
      · exact ((hzi i).1 h.symm).2 hi
  set a : ι → ℝ := fun i ↦ if A ⊆ ((e i : Face F) : Set W) then
    (if B ⊆ ((e i : Face F) : Set W) then z i / 2 else z i) else 0 with ha
  set ℓ : Module.Dual ℝ W := ∑ i, a i • facetNormal F ((e i : Face F) : Set W) with hℓ
  have hb : -ℓ = ∑ i, (z i - a i) • facetNormal F ((e i : Face F) : Set W) := by
    simp only [sub_smul, Finset.sum_sub_distrib, hz.2.1, ← hℓ, zero_sub]
  have hℓA : {x ∈ F | ∀ y ∈ F, ℓ y ≤ ℓ x} = A := by
    refine (argmax_eq_iff_exists_pos hF h0 e hA hAne hAF ℓ).2 ⟨a, fun i hi ↦ ?_, fun i hi ↦ ?_, hℓ⟩
    · have := hzpos i (Or.inl hi)
      simp only [ha, hi, ite_true]
      split_ifs <;> linarith
    · simp [ha, hi]
  have hℓB : {x ∈ F | ∀ y ∈ F, (-ℓ) y ≤ (-ℓ) x} = B := by
    refine (argmax_eq_iff_exists_pos hF h0 e hB hBne hBF (-ℓ)).2
      ⟨fun i ↦ z i - a i, fun i hi ↦ ?_, fun i hi ↦ ?_, hb⟩
    · have := hzpos i (Or.inr hi)
      simp only [ha, hi, ite_true]
      split_ifs <;> linarith
    · by_cases hiA : A ⊆ ((e i : Face F) : Set W)
      · simp [ha, hi, hiA]
      · simp [ha, hiA, (hzi i).2 ⟨hiA, hi⟩]
  refine ⟨ℓ, fun h ↦ hAF ?_, hℓA, by rw [setOf_le_eq_argmax_neg]; exact hℓB⟩
  rw [← hℓA, h, argmax_zero]

/-- Part (c): distinct vertices `v`, `w` of `F` are strictly antipodal iff
the dependency body of the facet normals has a point with exact zero set `Z_v ∩ Z_w`, the facets
containing neither `v` nor `w`. -/
theorem isStrictlyAntipodal_iff_exists_mem_depBody (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {v w : W} (hv : v ∈ extremePoints ℝ F)
    (hw : w ∈ extremePoints ℝ F) (hvw : v ≠ w) :
    IsStrictlyAntipodal F v w ↔ ∃ z ∈ depBody fun i ↦ facetNormal F ((e i : Face F) : Set W),
      {i | z i = 0} = {i | v ∉ ((e i : Face F) : Set W)} ∩ {i | w ∉ ((e i : Face F) : Set W)} := by
  rw [show {i | v ∉ ((e i : Face F) : Set W)} = {i | ¬ ({v} : Set W) ⊆ ((e i : Face F) : Set W)} by
      simp only [singleton_subset_iff],
    show {i | w ∉ ((e i : Face F) : Set W)} = {i | ¬ ({w} : Set W) ⊆ ((e i : Face F) : Set W)} by
      simp only [singleton_subset_iff]]
  constructor
  · rintro ⟨-, ℓ, hℓv, hℓw⟩
    -- `ℓ ≠ 0`, since otherwise `F = {v} = {w}`
    have hℓ : ℓ ≠ 0 := by
      rintro rfl
      rw [argmax_zero] at hℓv
      simp only [LinearMap.zero_apply, le_refl, implies_true, and_true, ofPred_mem_eq] at hℓw
      exact hvw (singleton_injective (hℓv.symm.trans hℓw))
    obtain ⟨z, hz, hzZ⟩ := exists_mem_depBody_of_ne_zero e hF h0 ℓ hℓ
    rw [hℓv, hℓw] at hzZ
    exact ⟨z, hz, hzZ⟩
  · rintro ⟨z, hz, hzZ⟩
    have hvF : ({v} : Set W) ≠ F := fun h ↦ hvw.symm (by
      have := extremePoints_subset hw
      rw [← h] at this
      exact this)
    have hwF : ({w} : Set W) ≠ F := fun h ↦ hvw (by
      have := extremePoints_subset hv
      rw [← h] at this
      exact this)
    obtain ⟨ℓ, -, hℓv, hℓw⟩ := exists_argmax_eq_of_mem_depBody e hF h0
      ⟨convex_singleton v, isExtreme_singleton.2 hv⟩ (singleton_nonempty v) hvF
      ⟨convex_singleton w, isExtreme_singleton.2 hw⟩ (singleton_nonempty w) hwF hz hzZ
    exact ⟨hvw, ℓ, hℓv, hℓw⟩

omit [Fintype ι] in
/-- Part (d): distinct vertices `v`, `w` of `F` such that every facet
contains `v` or `w` (disjoint missing sets) are strictly antipodal. The exact zero set `∅` is
realized by
the strictly positive point of `exists_pos_mem_depBody`. -/
theorem isStrictlyAntipodal_of_forall_mem_or_mem [Finite ι] (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {v w : W} (hv : v ∈ extremePoints ℝ F)
    (hw : w ∈ extremePoints ℝ F) (hvw : v ≠ w)
    (h : ∀ i, v ∈ ((e i : Face F) : Set W) ∨ w ∈ ((e i : Face F) : Set W)) :
    IsStrictlyAntipodal F v w := by
  let := Fintype.ofFinite ι
  obtain ⟨p, hp, hpos⟩ := exists_pos_mem_depBody e hF h0
  refine (isStrictlyAntipodal_iff_exists_mem_depBody e hF h0 hv hw hvw).2 ⟨p, hp, ?_⟩
  ext i
  simp only [mem_ofPred_eq, mem_inter_iff, (hpos i).ne', false_iff, not_and_or, not_not]
  exact h i

/-- Part (a): `s(F - F) = 1 + |𝒫|`, where `𝒫` is the set of ordered pairs
`(A, B)` of nonempty faces of `F` different from `F` whose missing sets meet in an exact zero set of
the dependency body. The bijection sends `none` to `F - F` and `(A, B) ∈ 𝒫` to `A - B`; it is
injective since `A` and `B` are recovered from `A - B`, and
onto since every nonempty face of `F - F` is `(F - F)^ℓ = F^ℓ - F^(-ℓ)`, which is `F - F` for
`ℓ = 0` and comes from `𝒫` otherwise (part (a)). -/
theorem faceCount_sub_self_eq_one_add_natCard_exists_mem_depBody (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) :
    faceCount (F - F) = 1 + Nat.card {AB : Face F × Face F //
      ((AB.1 : Set W).Nonempty ∧ (AB.1 : Set W) ≠ F) ∧
      ((AB.2 : Set W).Nonempty ∧ (AB.2 : Set W) ≠ F) ∧
      ∃ z ∈ depBody fun i ↦ facetNormal F ((e i : Face F) : Set W),
        {i | z i = 0} = {i | ¬ (AB.1 : Set W) ⊆ ((e i : Face F) : Set W)} ∩
          {i | ¬ (AB.2 : Set W) ⊆ ((e i : Face F) : Set W)}} := by
  classical
  have := hF.finite_face
  set P := {AB : Face F × Face F //
      ((AB.1 : Set W).Nonempty ∧ (AB.1 : Set W) ≠ F) ∧
      ((AB.2 : Set W).Nonempty ∧ (AB.2 : Set W) ≠ F) ∧
      ∃ z ∈ depBody fun i ↦ facetNormal F ((e i : Face F) : Set W),
        {i | z i = 0} = {i | ¬ (AB.1 : Set W) ⊆ ((e i : Face F) : Set W)} ∩
          {i | ¬ (AB.2 : Set W) ⊆ ((e i : Face F) : Set W)}} with hP
  have hD := hF.sub hF
  have hne : F.Nonempty := ⟨0, zero_mem_of_core h0⟩
  -- the pair `(A, B)` underlying an element of `Option 𝒫`, with `(F, F)` for `none`
  let pr : Option P → Set W × Set W := fun o ↦ o.elim (F, F) fun AB ↦ (AB.val.1, AB.val.2)
  have hpr : ∀ o, ∃ ℓ : Module.Dual ℝ W,
      {x ∈ F | ∀ y ∈ F, ℓ y ≤ ℓ x} = (pr o).1 ∧ {x ∈ F | ∀ y ∈ F, ℓ x ≤ ℓ y} = (pr o).2 := by
    rintro (_ | ⟨AB, ⟨hAne, hAF⟩, ⟨hBne, hBF⟩, z, hz, hzZ⟩)
    · refine ⟨0, argmax_zero, ?_⟩
      simp only [LinearMap.zero_apply, le_refl, implies_true, and_true, ofPred_mem_eq]
      rfl
    · obtain ⟨ℓ, -, hℓ⟩ := exists_argmax_eq_of_mem_depBody e hF h0 AB.1.isFaceOf hAne hAF
        AB.2.isFaceOf hBne hBF hz hzZ
      exact ⟨ℓ, hℓ⟩
  have hpr_ne : ∀ o, ((pr o).1 - (pr o).2).Nonempty := by
    rintro (_ | AB)
    · exact hne.sub hne
    · exact AB.property.1.1.sub AB.property.2.1.1
  let Ψ : Option P → {X : Face (F - F) // (X : Set W).Nonempty} := fun o ↦
    ⟨⟨(pr o).1 - (pr o).2, by
      obtain ⟨ℓ, hA, hB⟩ := hpr o
      rw [sub_eq_argmax_sub hA hB]
      exact isFaceOf_argmax hD.convex ℓ⟩, hpr_ne o⟩
  have hΨinj : Function.Injective Ψ := by
    have hpr_inj : Function.Injective pr := by
      rintro (_ | ⟨AB, hAB⟩) (_ | ⟨AB', hAB'⟩) h
      · rfl
      · exact absurd (congrArg Prod.fst h).symm hAB'.1.2
      · exact absurd (congrArg Prod.fst h) hAB.1.2
      · simp only [Option.elim, Prod.mk.injEq, pr] at h
        rw [Option.some_inj, Subtype.mk.injEq]
        exact Prod.ext (SetLike.coe_injective h.1) (SetLike.coe_injective h.2)
    intro o o' h
    have h' : (pr o).1 - (pr o).2 = (pr o').1 - (pr o').2 :=
      congrArg (fun X : {X : Face (F - F) // (X : Set W).Nonempty} ↦ (X.val : Set W)) h
    refine hpr_inj (Prod.ext ?_ ?_)
    · rw [← (setOf_exists_sub_mem_sub hF (hpr o)).1, ← (setOf_exists_sub_mem_sub hF (hpr o')).1, h']
    · rw [← (setOf_exists_sub_mem_sub hF (hpr o)).2, ← (setOf_exists_sub_mem_sub hF (hpr o')).2, h']
  have hΨsurj : Function.Surjective Ψ := by
    rintro ⟨X, hXne⟩
    obtain ⟨ℓ, hX⟩ := X.isFaceOf.exists_eq_argmax hD hXne
    by_cases hℓ : ℓ = 0
    · refine ⟨none, Subtype.ext (SetLike.coe_injective ?_)⟩
      change F - F = X.carrier
      rw [hX, hℓ, argmax_zero]
    · have hBface : IsFaceOf {x ∈ F | ∀ y ∈ F, ℓ x ≤ ℓ y} F := by
        rw [setOf_le_eq_argmax_neg]
        exact isFaceOf_argmax hF.convex (-ℓ)
      have hBne : {x ∈ F | ∀ y ∈ F, ℓ x ≤ ℓ y}.Nonempty := by
        rw [setOf_le_eq_argmax_neg]
        exact hF.argmax_nonempty hne (-ℓ)
      have hBF : {x ∈ F | ∀ y ∈ F, ℓ x ≤ ℓ y} ≠ F := by
        rw [setOf_le_eq_argmax_neg]
        exact argmax_ne_of_ne_zero h0 (neg_ne_zero.2 hℓ)
      refine ⟨some ⟨(⟨_, isFaceOf_argmax hF.convex ℓ⟩, ⟨_, hBface⟩),
        ⟨hF.argmax_nonempty hne ℓ, argmax_ne_of_ne_zero h0 hℓ⟩, ⟨hBne, hBF⟩,
        exists_mem_depBody_of_ne_zero e hF h0 ℓ hℓ⟩, Subtype.ext (SetLike.coe_injective ?_)⟩
      change {x ∈ F | ∀ y ∈ F, ℓ y ≤ ℓ x} - {x ∈ F | ∀ y ∈ F, ℓ x ≤ ℓ y} = X.carrier
      rw [hX, sub_eq_argmax_sub rfl rfl]
  rw [faceCount, ← Nat.card_congr (Equiv.ofBijective Ψ ⟨hΨinj, hΨsurj⟩), Finite.card_option,
    add_comm]

/-- Part (b): the ordered strictly antipodal pairs of `F` are exactly the
ordered pairs of distinct vertices `(v, w)` such that `Z_v ∩ Z_w` is an exact zero set of the
dependency body (part (c)); the members of a strict pair are vertices. -/
theorem natCard_isStrictlyAntipodal_eq_natCard_exists_mem_depBody (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) :
    Nat.card {p : W × W // IsStrictlyAntipodal F p.1 p.2} =
      Nat.card {p : W × W // p.1 ∈ extremePoints ℝ F ∧ p.2 ∈ extremePoints ℝ F ∧ p.1 ≠ p.2 ∧
        ∃ z ∈ depBody fun i ↦ facetNormal F ((e i : Face F) : Set W),
          {i | z i = 0} = {i | p.1 ∉ ((e i : Face F) : Set W)} ∩
            {i | p.2 ∉ ((e i : Face F) : Set W)}} := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun p ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
  · obtain ⟨hne, ℓ, hℓv, hℓw⟩ := h
    have hv := mem_extremePoints_of_argmax_eq hF.convex hℓv
    rw [setOf_le_eq_argmax_neg] at hℓw
    have hw := mem_extremePoints_of_argmax_eq hF.convex hℓw
    exact ⟨hv, hw, hne, (isStrictlyAntipodal_iff_exists_mem_depBody e hF h0 hv hw hne).1
      ⟨hne, ℓ, hℓv, by rwa [setOf_le_eq_argmax_neg]⟩⟩
  · obtain ⟨hv, hw, hne, hz⟩ := h
    exact (isStrictlyAntipodal_iff_exists_mem_depBody e hF h0 hv hw hne).2 hz

/-- Counting `{a // Q a}` fibrewise, when each `a` with `Q a` has exactly one `b` with `R a b`. -/
private theorem natCard_eq_finsum_of_unique {α β : Type*} [Finite β] {Q : α → Prop}
    {R : α → β → Prop} (hfin : Finite {a // Q a}) (hQ : ∀ a, Q a ↔ ∃ b, R a b)
    (hR : ∀ a b b', R a b → R a b' → b = b') :
    Nat.card {a // Q a} = ∑ᶠ b, Nat.card {a // R a b} := by
  have := Fintype.ofFinite β
  have : ∀ b, Finite {a // R a b} := fun b ↦
    Finite.of_injective (fun a : {a // R a b} ↦ (⟨a.val, (hQ a.val).2 ⟨b,
        a.property⟩⟩ : {a // Q a}))
      fun x y h ↦ Subtype.ext (by simpa using h)
  rw [finsum_eq_sum_of_fintype, ← Nat.card_sigma]
  exact Nat.card_congr
    { toFun := fun a ↦ ⟨((hQ a.val).1 a.property).choose, a.val,
        ((hQ a.val).1 a.property).choose_spec⟩
      invFun := fun x ↦ ⟨x.2.val, (hQ _).2 ⟨x.1, x.2.property⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Sigma.subtype_ext
        (hR _ _ _ ((hQ x.2.val).1 ((hQ _).2 ⟨x.1, x.2.property⟩)).choose_spec x.2.property) rfl }

/-- A set `Z` is a realized exact zero set iff it is `z(L)` for a nonempty face `L` of the
dependency body (`depBodyFaceEquiv`). -/
private theorem exists_mem_depBody_iff_exists_face {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ν : ι → V) (Z : Set ι) :
    (∃ z ∈ depBody ν, {i | z i = 0} = Z) ↔
      ∃ L : {L : Face (depBody ν) // (L : Set (ι → ℝ)).Nonempty},
        Z = {i | ∀ z ∈ (L.val : Set (ι → ℝ)), z i = 0} := by
  refine ⟨fun h ↦ ⟨(depBodyFaceEquiv ν).symm ⟨Z, h⟩, ?_⟩, ?_⟩
  · rw [← coe_depBodyFaceEquiv, Equiv.apply_symm_apply]
  · rintro ⟨L, rfl⟩
    exact (depBodyFaceEquiv ν L).property

/-- `z(L)` determines the nonempty face `L` of the dependency body (`depBodyFaceEquiv`). -/
private theorem eq_of_setOf_forall_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ν : ι → V} {L L' : {L : Face (depBody ν) // (L : Set (ι → ℝ)).Nonempty}}
    (h : {i | ∀ z ∈ (L.val : Set (ι → ℝ)), z i = 0} =
      {i | ∀ z ∈ (L'.val : Set (ι → ℝ)), z i = 0}) : L = L' :=
  (depBodyFaceEquiv ν).injective (Subtype.ext h)

/-- The nonempty faces of the dependency body of the facet normals form a finite type, since the
body is a polytope (`polytopeSet_depBody`). -/
private theorem finite_depBodyFace (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) :
    Finite {L : Face (depBody fun i ↦ facetNormal F ((e i : Face F) : Set W)) //
      (L : Set (ι → ℝ)).Nonempty} := by
  obtain ⟨p, hp, hpos⟩ := exists_pos_mem_depBody e hF h0
  have := (polytopeSet_depBody hp hpos).finite_face
  infer_instance

/-- Part (c): `s(F - F) = 1 + ∑_L P_{z(L)}`, the sum over the nonempty faces
`L` of the dependency body `K`, where `P_Z` is the number of ordered pairs `(A, B)` of nonempty
faces of `F` different from `F` whose missing sets meet in `Z`. This reindexes
`faceCount_sub_self_eq_one_add_natCard_exists_mem_depBody` by `depBodyFaceEquiv`. -/
theorem faceCount_sub_self_eq_one_add_finsum_depBodyFace (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) :
    faceCount (F - F) = 1 +
      ∑ᶠ L : {L : Face (depBody fun i ↦ facetNormal F ((e i : Face F) : Set W)) //
          (L : Set (ι → ℝ)).Nonempty},
      Nat.card {AB : Face F × Face F //
        ((AB.1 : Set W).Nonempty ∧ (AB.1 : Set W) ≠ F) ∧
        ((AB.2 : Set W).Nonempty ∧ (AB.2 : Set W) ≠ F) ∧
        {i | ¬ (AB.1 : Set W) ⊆ ((e i : Face F) : Set W)} ∩
          {i | ¬ (AB.2 : Set W) ⊆ ((e i : Face F) : Set W)} =
          {i | ∀ z ∈ (L.val : Set (ι → ℝ)), z i = 0}} := by
  have := hF.finite_face
  have := finite_depBodyFace e hF h0
  rw [faceCount_sub_self_eq_one_add_natCard_exists_mem_depBody e hF h0]
  congr 1
  refine natCard_eq_finsum_of_unique inferInstance (fun AB ↦ ?_)
    fun AB L L' h h' ↦ eq_of_setOf_forall_eq_zero (h.2.2.symm.trans h'.2.2)
  rw [exists_mem_depBody_iff_exists_face]
  exact ⟨fun ⟨h1, h2, L, hL⟩ ↦ ⟨L, h1, h2, hL⟩, fun ⟨L, h1, h2, hL⟩ ↦ ⟨h1, h2, L, hL⟩⟩

/-- Part (c): `2 a(F) = ∑_L N_{z(L)}`, the sum over the nonempty faces `L`
of the dependency body `K`, where `N_Z` is the number of ordered pairs of distinct vertices whose
missing sets meet in `Z`. This reindexes `natCard_isStrictlyAntipodal_eq_natCard_exists_mem_depBody`
by `depBodyFaceEquiv`. -/
theorem natCard_isStrictlyAntipodal_eq_finsum_depBodyFace (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) :
    Nat.card {p : W × W // IsStrictlyAntipodal F p.1 p.2} =
      ∑ᶠ L : {L : Face (depBody fun i ↦ facetNormal F ((e i : Face F) : Set W)) //
          (L : Set (ι → ℝ)).Nonempty},
        Nat.card {p : W × W // p.1 ∈ extremePoints ℝ F ∧ p.2 ∈ extremePoints ℝ F ∧ p.1 ≠ p.2 ∧
          {i | p.1 ∉ ((e i : Face F) : Set W)} ∩ {i | p.2 ∉ ((e i : Face F) : Set W)} =
            {i | ∀ z ∈ (L.val : Set (ι → ℝ)), z i = 0}} := by
  have := finite_depBodyFace e hF h0
  have := hF.extremePoints_finite.to_subtype
  rw [natCard_isStrictlyAntipodal_eq_natCard_exists_mem_depBody e hF h0]
  refine natCard_eq_finsum_of_unique ?_ (fun p ↦ ?_)
    fun p L L' h h' ↦ eq_of_setOf_forall_eq_zero (h.2.2.2.symm.trans h'.2.2.2)
  · exact Finite.of_injective
      (fun p ↦ ((⟨p.val.1, p.property.1⟩ : extremePoints ℝ F), (⟨p.val.2,
          p.property.2.1⟩ : extremePoints ℝ F)))
      fun p q h ↦ Subtype.ext (Prod.ext (congrArg (fun x ↦ (x.1 : W)) h)
        (congrArg (fun x ↦ (x.2 : W)) h))
  · rw [exists_mem_depBody_iff_exists_face]
    exact ⟨fun ⟨h1, h2, h3, L, hL⟩ ↦ ⟨L, h1, h2, h3, hL⟩,
      fun ⟨L, h1, h2, h3, hL⟩ ↦ ⟨h1, h2, h3, L, hL⟩⟩

end PolytopeSet

end KalaiD5
