/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.DependencyBody
public import LeanPool.KalaiD5.Geometry.CombIncidence
public import LeanPool.KalaiD5.Geometry.SupportFunctionals

/-!
# Facet normals of a polytope with core point `0`

Setting (S): `F` is a polytope with core point `0` in a finite-dimensional real vector space `W`
of positive dimension, and `e : ι ≃ {G : Face F // G.rank = finrank ℝ W}` indexes its facets by a
finite type. We write `G i` for `((e i : Face F) : Set W)` and `ν i` for `facetNormal F (G i)`.

* `facetNormal_le_one`, `coe_eq_setOf_facetNormal`, `facetNormal_eq_of_level`,
  `facetNormal_ne_zero`: a facet `G` is `{y ∈ F | ν y = 1}` with `ν ≤ 1` on `F`, `ν` is the only
  functional with this level set, and `ν ≠ 0`.
* `injective_facetNormal`, `mem_iff_forall_facetNormal_le`, `span_range_facetNormal`: the
  normals are pairwise distinct, cut out `F`, and span the dual space.
* `polar_eq_convexHull_facetNormal`: `F° = conv {ν i}`.
* `exists_nonneg_of_subset_argmax`: normal cones. A functional attaining its maximum over `F` on a
  nonempty `A ⊆ F` is a nonnegative combination of the normals of the facets containing `A`
  (the convex-combination step (c) is inside the proof).
* `argmax_eq_iff_exists_pos` (the dependency normal cones lemma): for a nonempty face `A`, the
  maximizers of `ℓ` on `F` are exactly `A`
  iff `ℓ` is a combination of the normals `ν i` with `c i > 0` precisely when `A ⊆ G i`.
* `IsFaceOf.eq_setOf_facetNormal`, `PolytopeSet.eq_of_missing_eq`: every face `A` (including `∅` and
  `F`) is `{x ∈ F | ν i x = 1 whenever A ⊆ G i}`, so it is determined by the set of facets
  it is not contained in.

Everything here is general: no reference to the dimension-five ambient space.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {F : Set W}

namespace PolytopeSet

section Single

variable [FiniteDimensional ℝ W]

/-- A facet of a polytope with core point `0` is exposed at level `1` by some functional that is
`≤ 1` on `F`. If the facet is empty, the space is trivial and `0` does it. -/
private theorem exists_level (hF : PolytopeSet F) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    {G : Face F} (hG : G.rank = finrank ℝ W) :
    ∃ φ : Module.Dual ℝ W, (∀ y ∈ F, φ y ≤ 1) ∧ (G : Set W) = {y ∈ F | φ y = 1} := by
  rcases (G : Set W).eq_empty_or_nonempty with hemp | hne
  · have h : finrank ℝ W = 0 := by rw [← hG]; exact (Face.rank_eq_zero_iff G).2 hemp
    have : Subsingleton W := Module.finrank_zero_iff.1 h
    refine ⟨0, fun y _ ↦ by simp, ?_⟩
    rw [hemp]
    ext y
    simp
  · refine hF.exists_dual_eq_level h0 G.isFaceOf hne fun hGF ↦ ?_
    have h := Face.rank_eq_finrank_vectorSpan_add_one G hne
    rw [hGF, vectorSpan_eq_top_of_core h0, finrank_top] at h
    omega

/-- The facet normal of a facet is `≤ 1` on `F`. -/
theorem facetNormal_le_one (hF : PolytopeSet F) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    {G : Face F} (hG : G.rank = finrank ℝ W) : ∀ y ∈ F, facetNormal F G y ≤ 1 :=
  (facetNormal_spec (exists_level hF h0 hG)).1

/-- A facet is the level set `{y ∈ F | ν y = 1}` of its facet normal. -/
theorem coe_eq_setOf_facetNormal (hF : PolytopeSet F) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    {G : Face F} (hG : G.rank = finrank ℝ W) :
    (G : Set W) = {y ∈ F | facetNormal F G y = 1} :=
  (facetNormal_spec (exists_level hF h0 hG)).2

/-- Uniqueness of the facet normal: any functional whose level set `{y ∈ F | φ y = 1}` is the facet
`G` is `facetNormal F G`. -/
theorem facetNormal_eq_of_level (hF : PolytopeSet F) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    {G : Face F} (hG : G.rank = finrank ℝ W) {φ : Module.Dual ℝ W}
    (hφ : (G : Set W) = {y ∈ F | φ y = 1}) : facetNormal F G = φ :=
  eq_of_facet_level G hG (coe_eq_setOf_facetNormal hF h0 hG) hφ

/-- The facet normal of a facet of a polytope with core point `0` is nonzero, as the space has
positive dimension. -/
theorem facetNormal_ne_zero (hF : PolytopeSet F) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    (hd : 1 ≤ finrank ℝ W) {G : Face F} (hG : G.rank = finrank ℝ W) : facetNormal F G ≠ 0 := by
  intro h
  have hne : (G : Set W).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro hemp
    have := (Face.rank_eq_zero_iff G).2 hemp
    omega
  obtain ⟨g, hg⟩ := hne
  have := (coe_eq_setOf_facetNormal hF h0 hG ▸ hg : g ∈ {y ∈ F | facetNormal F G y = 1}).2
  simp [h] at this

end Single

section Indexed

variable [FiniteDimensional ℝ W] {ι : Type*} (e : ι ≃ {G : Face F // G.rank = finrank ℝ W})

omit [FiniteDimensional ℝ W] in
private theorem exists_index {G : Face F} (hG : G.rank = finrank ℝ W) : ∃ i, (e i : Face F) = G :=
  ⟨e.symm ⟨G, hG⟩, congrArg Subtype.val (e.apply_symm_apply ⟨G, hG⟩)⟩

/-- The facet normals are pairwise distinct. -/
theorem injective_facetNormal (hF : PolytopeSet F) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) :
    Function.Injective fun i ↦ facetNormal F ((e i : Face F) : Set W) := by
  intro i j hij
  apply e.injective
  apply Subtype.ext
  apply SetLike.coe_injective
  rw [coe_eq_setOf_facetNormal hF h0 (e i).property, coe_eq_setOf_facetNormal hF h0 (e j).property]
  simp only at hij
  rw [hij]

/-- The facet description: `F` is cut out by the
inequalities `ν i x ≤ 1`. This restates `PolytopeSet.mem_iff_forall_facet_level`. -/
theorem mem_iff_forall_facetNormal_le (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {x : W} :
    x ∈ F ↔ ∀ i, facetNormal F ((e i : Face F) : Set W) x ≤ 1 := by
  refine ⟨fun hx i ↦ facetNormal_le_one hF h0 (e i).property x hx, fun h ↦ ?_⟩
  rw [hF.mem_iff_forall_facet_level h0]
  intro G φ hG _ hφ
  obtain ⟨i, rfl⟩ := exists_index e hG
  rw [← facetNormal_eq_of_level hF h0 hG hφ]
  exact h i

/-- The facet normals span the dual space. This
restates `PolytopeSet.span_facet_level`. -/
theorem span_range_facetNormal (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) :
    Submodule.span ℝ (Set.range fun i ↦ facetNormal F ((e i : Face F) : Set W)) = ⊤ := by
  refine eq_top_iff.2 (le_trans (hF.span_facet_level h0).ge (Submodule.span_mono ?_))
  rintro φ ⟨G, hG, -, hφ⟩
  obtain ⟨i, rfl⟩ := exists_index e hG
  exact ⟨i, facetNormal_eq_of_level hF h0 hG hφ⟩

/-- The polar of a polytope with core point `0` is the convex hull of its facet normals: every
vertex of the polar is a facet level, by
`PolytopeSet.exists_facet_level_of_mem_extremePoints_polar`. -/
theorem polar_eq_convexHull_facetNormal (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) :
    polar F = convexHull ℝ (Set.range fun i ↦ facetNormal F ((e i : Face F) : Set W)) := by
  refine Subset.antisymm ?_ (convexHull_min ?_ (convex_polar F))
  · rw [← (hF.polytopeSet_polar h0).convexHull_extremePoints]
    refine convexHull_mono fun ℓ hℓ ↦ ?_
    obtain ⟨G, hG, -, hℓG⟩ := hF.exists_facet_level_of_mem_extremePoints_polar h0 hℓ
    obtain ⟨i, rfl⟩ := exists_index e hG
    exact ⟨i, facetNormal_eq_of_level hF h0 hG hℓG⟩
  · rintro _ ⟨i, rfl⟩ y hy
    exact facetNormal_le_one hF h0 (e i).property y hy

/-- Normal cones (with the convex-combination step
inside): if a functional `ℓ` attains its maximum over `F` at every point of a nonempty `A ⊆ F`,
then `ℓ` is a nonnegative combination of the normals of the facets containing `A`. -/
theorem exists_nonneg_of_subset_argmax [Fintype ι] (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {A : Set W} (hA : A.Nonempty) (hAF : A ⊆ F)
    (ℓ : Module.Dual ℝ W) (hℓ : ∀ a ∈ A, ∀ y ∈ F, ℓ y ≤ ℓ a) :
    ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, ¬ A ⊆ ((e i : Face F) : Set W) → c i = 0) ∧
      ℓ = ∑ i, c i • facetNormal F ((e i : Face F) : Set W) := by
  obtain ⟨a₀, ha₀⟩ := hA
  set h : ℝ := ℓ a₀
  have hval : ∀ a ∈ A, ℓ a = h := fun a ha ↦
    le_antisymm (hℓ a₀ ha₀ a (hAF ha)) (hℓ a ha a₀ (hAF ha₀))
  have hh : 0 ≤ h := by simpa using hℓ a₀ ha₀ 0 (zero_mem_of_core h0)
  rcases hh.eq_or_lt with hh0 | hhpos
  · -- `ℓ ≤ 0` on `F`, and `F` absorbs every vector in both directions, so `ℓ = 0`.
    have hle : ∀ x : W, ℓ x ≤ 0 := fun x ↦ by
      obtain ⟨t, ht, htx⟩ := h0 x
      have := hℓ a₀ ha₀ _ htx
      rw [map_smul, smul_eq_mul] at this
      change t * ℓ x ≤ h at this
      rw [← hh0] at this
      exact nonpos_of_mul_nonpos_right this ht
    have hℓ0 : ℓ = 0 := by
      ext x
      have := hle (-x)
      simp only [map_neg] at this
      simpa using le_antisymm (hle x) (by linarith)
    exact ⟨0, fun _ ↦ le_rfl, fun _ _ ↦ rfl, by simp [hℓ0]⟩
  · -- `h⁻¹ • ℓ` lies in the polar, hence in the hull of the normals; the weights are supported on
    -- the facets through `A`, since `h⁻¹ • ℓ = 1` on `A`.
    have hpolar : h⁻¹ • ℓ ∈ polar F := fun y hy ↦ by
      simp only [LinearMap.smul_apply, smul_eq_mul]
      rw [inv_mul_le_iff₀ hhpos, mul_one]
      exact hℓ a₀ ha₀ y hy
    rw [polar_eq_convexHull_facetNormal e hF h0, convexHull_range_eq_exists_affineCombination]
      at hpolar
    obtain ⟨s, w, hw0, hw1, hcomb⟩ := hpolar
    classical
    set α : ι → ℝ := fun i ↦ if i ∈ s then w i else 0 with hα
    have hα0 : ∀ i, 0 ≤ α i := fun i ↦ by
      by_cases hi : i ∈ s <;> simp [hα, hi, hw0]
    have hαsum : ∑ i, α i = 1 := by
      simpa [hα, Finset.sum_ite_mem, Finset.sum_ite] using hw1
    have hαℓ : ∑ i, α i • facetNormal F ((e i : Face F) : Set W) = h⁻¹ • ℓ := by
      rw [← hcomb, Finset.affineCombination_eq_linear_combination _ _ _ hw1]
      simp [hα, ite_smul, Finset.sum_ite_mem]
    have hsupp : ∀ i, α i ≠ 0 → A ⊆ ((e i : Face F) : Set W) := by
      intro i hi a ha
      have hsum : ∑ j, α j * (1 - facetNormal F ((e j : Face F) : Set W) a) = 0 := by
        have := congrArg (fun φ : Module.Dual ℝ W ↦ φ a) hαℓ
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hval a ha,
          inv_mul_cancel₀ hhpos.ne'] at this
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hαsum, this, sub_self]
      have hterm : ∀ j ∈ Finset.univ,
          0 ≤ α j * (1 - facetNormal F ((e j : Face F) : Set W) a) := fun j _ ↦
        mul_nonneg (hα0 j) (sub_nonneg.2 (facetNormal_le_one hF h0 (e j).property a (hAF ha)))
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hsum i (Finset.mem_univ i)
      have h1 : facetNormal F ((e i : Face F) : Set W) a = 1 := by
        rcases mul_eq_zero.1 hi0 with h | h
        · exact absurd h hi
        · linarith
      rw [coe_eq_setOf_facetNormal hF h0 (e i).property]
      exact ⟨hAF ha, h1⟩
    refine ⟨fun i ↦ h * α i, fun i ↦ mul_nonneg hh (hα0 i), fun i hi ↦ ?_, ?_⟩
    · simp [not_not.1 (mt (hsupp i) hi)]
    · calc ℓ = h • (h⁻¹ • ℓ) := by rw [smul_smul, mul_inv_cancel₀ hhpos.ne', one_smul]
        _ = h • ∑ i, α i • facetNormal F ((e i : Face F) : Set W) := by rw [hαℓ]
        _ = _ := by simp only [Finset.smul_sum, smul_smul]

end Indexed

end PolytopeSet

namespace IsFaceOf

variable [FiniteDimensional ℝ W] {ι : Type*} (e : ι ≃ {G : Face F // G.rank = finrank ℝ W})

/-- Every face `A` of a polytope `F` with core point `0`, including `∅` and `F`, is cut out of
`F` by
the facets containing it:
`A = {x ∈ F | ν i x = 1 whenever A ⊆ G i}`. -/
theorem eq_setOf_facetNormal (hF : PolytopeSet F) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    {A : Set W} (hA : IsFaceOf A F) :
    A = {x ∈ F | ∀ i, A ⊆ ((e i : Face F) : Set W) →
      facetNormal F ((e i : Face F) : Set W) x = 1} := by
  by_cases hAF : A = F
  · -- no facet contains `F`: a facet is a proper subset of `F`
    have hno : ∀ i, ¬ A ⊆ ((e i : Face F) : Set W) := fun i hi ↦ by
      have hGF : ((e i : Face F) : Set W) = F :=
        Subset.antisymm (e i : Face F).isFaceOf.isExtreme.subset (hAF ▸ hi)
      have hne : ((e i : Face F) : Set W).Nonempty := ⟨0, by rw [hGF]; exact zero_mem_of_core h0⟩
      have h := Face.rank_eq_finrank_vectorSpan_add_one (e i : Face F) hne
      rw [(e i).property, hGF, vectorSpan_eq_top_of_core h0, finrank_top] at h
      omega
    subst hAF
    ext x
    simp [hno]
  · -- `A` is the intersection of the facets containing it, by `IsFaceOf.eq_sInter_facets`
    have hint := IsFaceOf.eq_sInter_facets hF (⟨A, hA⟩ : Face F) hAF
    rw [vectorSpan_eq_top_of_core h0, finrank_top] at hint
    refine Subset.antisymm (fun x hx ↦ ⟨hA.isExtreme.subset hx, fun i hi ↦ ?_⟩) fun x hx ↦ ?_
    · rw [PolytopeSet.coe_eq_setOf_facetNormal hF h0 (e i).property] at hi
      exact (hi hx).2
    · change x ∈ ((⟨A, hA⟩ : Face F) : Set W)
      rw [hint]
      refine mem_iInter₂.2 fun G hG ↦ ?_
      obtain ⟨i, rfl⟩ := PolytopeSet.exists_index e hG.1
      rw [PolytopeSet.coe_eq_setOf_facetNormal hF h0 hG.1]
      exact ⟨hx.1, hx.2 i hG.2⟩

end IsFaceOf

namespace PolytopeSet

variable [FiniteDimensional ℝ W] {ι : Type*} (e : ι ≃ {G : Face F // G.rank = finrank ℝ W})

/-- A face of a polytope with core point `0` is determined by the set of facets it is not contained
in; no nonemptiness or properness is assumed. -/
theorem eq_of_missing_eq (hF : PolytopeSet F) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    {A B : Set W} (hA : IsFaceOf A F) (hB : IsFaceOf B F)
    (h : {i | ¬ A ⊆ ((e i : Face F) : Set W)} = {i | ¬ B ⊆ ((e i : Face F) : Set W)}) :
    A = B := by
  have key : ∀ i, A ⊆ ((e i : Face F) : Set W) ↔ B ⊆ ((e i : Face F) : Set W) := fun i ↦
    not_iff_not.1 (Set.ext_iff.1 h i)
  calc A = _ := hA.eq_setOf_facetNormal e hF h0
    _ = _ := by simp only [key]
    _ = B := (hB.eq_setOf_facetNormal e hF h0).symm

end PolytopeSet

namespace PolytopeSet

section Cones

variable [FiniteDimensional ℝ W]

private theorem exists_pos_le_of_finite {α : Type*} {S : Set α} (hS : S.Finite) (g : α → ℝ)
    (hg : ∀ v ∈ S, 0 < g v) : ∃ ε : ℝ, 0 < ε ∧ ∀ v ∈ S, ε ≤ g v := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨ε, hε, h⟩ := ih fun v hv ↦ hg v (mem_insert_of_mem _ hv)
    refine ⟨min ε (g a), lt_min hε (hg a (mem_insert _ _)), ?_⟩
    rintro v (rfl | hv)
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h v hv)

/-- The facets through a nonempty face `A` with positive weights expose exactly `A`. -/
private theorem argmax_eq_of_pos {ι : Type*} [Fintype ι] (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) (e : ι ≃ {G : Face F // G.rank = finrank ℝ W})
    {A : Set W} (hA : IsFaceOf A F) (hne : A.Nonempty) (ℓ : Module.Dual ℝ W) (c : ι → ℝ)
    (hpos : ∀ i, A ⊆ ((e i : Face F) : Set W) → 0 < c i)
    (hzero : ∀ i, ¬ A ⊆ ((e i : Face F) : Set W) → c i = 0)
    (hℓ : ℓ = ∑ i, c i • facetNormal F ((e i : Face F) : Set W)) :
    {x ∈ F | ∀ y ∈ F, ℓ y ≤ ℓ x} = A := by
  classical
  have hc0 : ∀ i, 0 ≤ c i := fun i ↦ by
    by_cases h : A ⊆ ((e i : Face F) : Set W)
    · exact (hpos i h).le
    · exact (hzero i h).ge
  have hval : ∀ x, ℓ x = ∑ i, c i * facetNormal F ((e i : Face F) : Set W) x := fun x ↦ by
    rw [hℓ]
    simp
  -- on `F`, `ℓ ≤ ∑ c i`, with equality iff every `ν i x = 1` for `A ⊆ G i`
  have hle : ∀ x ∈ F, ℓ x ≤ ∑ i, c i := fun x hx ↦ by
    rw [hval]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (hc0 i)
      (facetNormal_le_one hF h0 (e i).property x hx)
  have hgap : ∀ x ∈ F, ℓ x = ∑ i, c i →
      ∀ i, A ⊆ ((e i : Face F) : Set W) → facetNormal F ((e i : Face F) : Set W) x = 1 := by
    intro x hx hxs i hi
    have hsum : ∑ j, c j * (1 - facetNormal F ((e j : Face F) : Set W) x) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← hval, hxs, sub_self]
    have hterm : ∀ j ∈ Finset.univ,
        0 ≤ c j * (1 - facetNormal F ((e j : Face F) : Set W) x) := fun j _ ↦
      mul_nonneg (hc0 j) (sub_nonneg.2 (facetNormal_le_one hF h0 (e j).property x hx))
    have := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hsum i (Finset.mem_univ i)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (hpos i hi).ne'
    · linarith
  have hA' := hA.eq_setOf_facetNormal e hF h0
  have hAval : ∀ a ∈ A, ℓ a = ∑ i, c i := fun a ha ↦ by
    rw [hval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : A ⊆ ((e i : Face F) : Set W)
    · rw [(hA'.subset ha).2 i h, mul_one]
    · simp [hzero i h]
  obtain ⟨a₀, ha₀⟩ := hne
  ext x
  constructor
  · rintro ⟨hx, hmax⟩
    have hxs : ℓ x = ∑ i, c i :=
      le_antisymm (hle x hx) (hAval a₀ ha₀ ▸ hmax a₀ (hA.isExtreme.subset ha₀))
    rw [hA']
    exact ⟨hx, hgap x hx hxs⟩
  · intro hx
    exact ⟨hA.isExtreme.subset hx, fun y hy ↦ (hAval x hx).symm ▸ hle y hy⟩

/-- If `A` is exactly the set of maximizers of `ℓ`, subtracting a small multiple of the sum of the
facet normals through `A` leaves a functional maximal on all of `A`; this gives positive weights. -/
private theorem exists_pos_of_argmax_eq {ι : Type*} [Fintype ι] (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) (e : ι ≃ {G : Face F // G.rank = finrank ℝ W})
    {A : Set W} (hA : IsFaceOf A F) (hne : A.Nonempty) (ℓ : Module.Dual ℝ W)
    (hmax : {x ∈ F | ∀ y ∈ F, ℓ y ≤ ℓ x} = A) :
    ∃ c : ι → ℝ, (∀ i, A ⊆ ((e i : Face F) : Set W) → 0 < c i) ∧
      (∀ i, ¬ A ⊆ ((e i : Face F) : Set W) → c i = 0) ∧
      ℓ = ∑ i, c i • facetNormal F ((e i : Face F) : Set W) := by
  classical
  obtain ⟨a₀, ha₀⟩ := hne
  have hAF : A ⊆ F := hA.isExtreme.subset
  set h : ℝ := ℓ a₀ with hh
  have hAmax : ∀ a ∈ A, ∀ y ∈ F, ℓ y ≤ ℓ a := fun a ha y hy ↦ by
    rw [← hmax] at ha
    exact ha.2 y hy
  have hval : ∀ a ∈ A, ℓ a = h := fun a ha ↦
    le_antisymm (hAmax a₀ ha₀ a (hAF ha)) (hAmax a ha a₀ (hAF ha₀))
  -- `Φ` is the set of facets through `A`, `σ` the sum of their normals, `m = |Φ|`
  set Φ : Finset ι := Finset.univ.filter fun i ↦ A ⊆ ((e i : Face F) : Set W) with hΦ
  set σ : Module.Dual ℝ W := ∑ i ∈ Φ, facetNormal F ((e i : Face F) : Set W) with hσ
  set m : ℝ := (Φ.card : ℝ) with hm
  have hσA : ∀ a ∈ A, σ a = m := fun a ha ↦ by
    rw [hσ, LinearMap.sum_apply, Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)), Finset.sum_const,
      nsmul_eq_mul, mul_one]
    intro i hi
    have hi' := (Finset.mem_filter.1 hi).2
    rw [coe_eq_setOf_facetNormal hF h0 (e i).property] at hi'
    exact (hi' ha).2
  have hσle : ∀ y ∈ F, σ y ≤ m := fun y hy ↦ by
    rw [hσ, LinearMap.sum_apply]
    calc ∑ i ∈ Φ, facetNormal F ((e i : Face F) : Set W) y ≤ ∑ _i ∈ Φ, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ facetNormal_le_one hF h0 (e i).property y hy
      _ = m := by simp [hm]
  -- the vertex gap
  have hgap : ∀ v ∈ {v ∈ Set.extremePoints ℝ F | v ∉ A}, 0 < (h - ℓ v) / (m - σ v + 1) := by
    rintro v ⟨hv, hvA⟩
    have hvF : v ∈ F := extremePoints_subset hv
    have hlt : ℓ v < h := by
      by_contra hcon
      refine hvA ?_
      rw [← hmax]
      refine ⟨hvF, fun y hy ↦ ?_⟩
      exact (hAmax a₀ ha₀ y hy).trans (not_lt.1 hcon)
    exact div_pos (sub_pos.2 hlt) (by linarith [hσle v hvF])
  have finiteOutside : {v ∈ extremePoints ℝ F | v ∉ A}.Finite :=
    hF.extremePoints_finite.subset fun _ hv ↦ hv.1
  obtain ⟨ε, hε, hεle⟩ := exists_pos_le_of_finite finiteOutside _ hgap
  have hbound : ∀ y ∈ F, (ℓ - ε • σ) y ≤ h - ε * m := fun y hy ↦ by
    rw [← hF.convexHull_extremePoints] at hy
    refine convexHull_min (t := {w | (ℓ - ε • σ) w ≤ h - ε * m}) (fun v hv ↦ ?_)
      (convex_halfSpace_le (LinearMap.isLinear _) _) hy
    by_cases hvA : v ∈ A
    · simp [hval v hvA, hσA v hvA]
    · have := (le_div_iff₀ (by linarith [hσle v (extremePoints_subset hv)])).1
        (hεle v ⟨hv, hvA⟩)
      simp only [mem_ofPred_eq, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      nlinarith
  obtain ⟨c', hc'0, hc'supp, hc'⟩ := exists_nonneg_of_subset_argmax e hF h0 ⟨a₀, ha₀⟩ hAF
    (ℓ - ε • σ) fun a ha y hy ↦ by
      have : (ℓ - ε • σ) a = h - ε * m := by simp [hval a ha, hσA a ha]
      rw [this]
      exact hbound y hy
  have hσ' : ε • σ = ∑ i, (if A ⊆ ((e i : Face F) : Set W) then ε else 0) •
      facetNormal F ((e i : Face F) : Set W) := by
    simp [hσ, hΦ, Finset.smul_sum, ite_smul, Finset.sum_filter]
  refine ⟨fun i ↦ c' i + if A ⊆ ((e i : Face F) : Set W) then ε else 0, fun i hi ↦ ?_,
    fun i hi ↦ ?_, ?_⟩
  · simpa [hi] using add_pos_of_nonneg_of_pos (hc'0 i) hε
  · simp [hi, hc'supp i hi]
  · simp only [add_smul, Finset.sum_add_distrib, ← hc', ← hσ']
    abel

/-- Faces exposed by strictly positive combinations of the incident facet normals: for a nonempty
proper face `A`, the functional `ℓ` attains its
maximum over `F` exactly on `A` iff `ℓ = ∑ c i • ν i` with `c i > 0` for the facets `G i ⊇ A` and
`c i = 0` for the others. The properness `A ≠ F` is not used: for `A = F` no facet contains `A`,
so both sides say `ℓ = 0`. -/
theorem argmax_eq_iff_exists_pos {ι : Type*} [Fintype ι] (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) (e : ι ≃ {G : Face F // G.rank = finrank ℝ W})
    {A : Set W} (hA : IsFaceOf A F) (hne : A.Nonempty) (_hAF : A ≠ F) (ℓ : Module.Dual ℝ W) :
    {x ∈ F | ∀ y ∈ F, ℓ y ≤ ℓ x} = A ↔
      ∃ c : ι → ℝ, (∀ i, A ⊆ ((e i : Face F) : Set W) → 0 < c i) ∧
        (∀ i, ¬ A ⊆ ((e i : Face F) : Set W) → c i = 0) ∧
        ℓ = ∑ i, c i • facetNormal F ((e i : Face F) : Set W) :=
  ⟨exists_pos_of_argmax_eq hF h0 e hA hne ℓ, fun ⟨c, hpos, hzero, hℓ⟩ ↦
    argmax_eq_of_pos hF h0 e hA hne ℓ c hpos hzero hℓ⟩

end Cones

end PolytopeSet

end KalaiD5
