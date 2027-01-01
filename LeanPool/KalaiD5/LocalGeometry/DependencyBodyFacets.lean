/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.DependencyBody
public import LeanPool.KalaiD5.LocalGeometry.FacetLevels

/-!
# The dependency body of a polytope with core point `0`

Setting (S): `F` is a polytope with core point `0` in a finite-dimensional real vector space `W`,
and `e : ι ≃ {G : Face F // G.rank = finrank ℝ W}` indexes its facets by a finite type. The family
is `ν i = facetNormal F (e i)`, the normals of the facets (`FacetLevels.lean`).

* `exists_pos_mem_depBody`: the dependency body `depBody ν` contains a strictly positive point
  (part (a)). This point feeds `vectorSpan_depBody` and `polytopeSet_depBody` (parts (d), (e)).
* `setOf_forall_mem_depBody_eq_zero`: `z(K) = ∅` (part (b) of the dependency body faces lemma).
* `depMap_surjective`: the augmented normal map is onto `W* × ℝ` (part (c)).
* `finrank_depDir_add`: `dim K₀ + dim W + 1 = q`, stated without natural-number subtraction.

These lemmas are not in `DependencyBody.lean`: they
use `FacetLevels.lean`, which imports `DependencyBody.lean`, so putting them there would create an
import cycle. Nothing here assumes `q ≥ d + 2`, nor `1 ≤ finrank ℝ W`.
-/

@[expose] public section

open Module Set

namespace KalaiD5

namespace PolytopeSet

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {F : Set W}
  {ι : Type*} [Fintype ι] (e : ι ≃ {G : Face F // G.rank = finrank ℝ W})

/-- Part (a): the dependency body of the facet normals of a polytope with
core point `0` contains a strictly positive point. With `σ = -∑ ν i`, some `t > 0` has
`t σ ∈ F° = conv {ν i}`, say `t σ = ∑ α i ν i`, and `p i = (α i + t) / (1 + q t)` works. -/
theorem exists_pos_mem_depBody (hF : PolytopeSet F) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) :
    ∃ p ∈ depBody fun i ↦ facetNormal F ((e i : Face F) : Set W), ∀ i, 0 < p i := by
  classical
  set ν : ι → Module.Dual ℝ W := fun i ↦ facetNormal F ((e i : Face F) : Set W) with hν
  obtain ⟨t, ht, hσ⟩ := core_polar hF (-∑ i, ν i)
  rw [polar_eq_convexHull_facetNormal e hF h0, convexHull_range_eq_exists_affineCombination] at hσ
  obtain ⟨s, w, hw0, hw1, hcomb⟩ := hσ
  set α : ι → ℝ := fun i ↦ if i ∈ s then w i else 0 with hα
  have hα0 : ∀ i, 0 ≤ α i := fun i ↦ by
    by_cases hi : i ∈ s <;> simp [hα, hi, hw0]
  have hαsum : ∑ i, α i = 1 := by
    simpa [hα, Finset.sum_ite_mem, Finset.sum_ite] using hw1
  have hαν : ∑ i, α i • ν i = t • -∑ i, ν i := by
    rw [← hcomb, Finset.affineCombination_eq_linear_combination _ _ _ hw1]
    simp [hα, ite_smul, Finset.sum_ite_mem, hν]
  have hq : 0 < 1 + (Fintype.card ι : ℝ) * t := by positivity
  refine ⟨fun i ↦ (α i + t) / (1 + Fintype.card ι * t), ⟨fun i ↦ ?_, ?_, ?_⟩, fun i ↦ ?_⟩
  · exact div_nonneg (add_nonneg (hα0 i) ht.le) hq.le
  · simp only [div_eq_inv_mul, mul_smul, ← Finset.smul_sum, add_smul, Finset.sum_add_distrib, hαν,
      ← Finset.smul_sum]
    simp
  · rw [← Finset.sum_div, Finset.sum_add_distrib, hαsum]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [div_eq_one_iff_eq hq.ne']
  · exact div_pos (add_pos_of_nonneg_of_pos (hα0 i) ht) hq

/-- Part (b): `z(K) = ∅`, no coordinate vanishes on the whole dependency
body of the facet normals, since it has a strictly positive point (`exists_pos_mem_depBody`). -/
theorem setOf_forall_mem_depBody_eq_zero (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) :
    {i | ∀ z ∈ depBody (fun i ↦ facetNormal F ((e i : Face F) : Set W)), z i = 0} = ∅ := by
  obtain ⟨p, hp, hpos⟩ := exists_pos_mem_depBody e hF h0
  exact eq_empty_of_forall_notMem fun i hi ↦ (hpos i).ne' (hi p hp)

/-- Part (c): the augmented normal map `μ ↦ (∑ μ i • ν i, ∑ μ i)` of the
facet normals is surjective. Its image contains `(0, 1)`, the image of the strictly positive point
of `exists_pos_mem_depBody`, and `(ν i, 1)`, hence every `(ν i, 0)`; these span `W* × {0}`. -/
theorem depMap_surjective (hF : PolytopeSet F) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) :
    Function.Surjective (depMap fun i ↦ facetNormal F ((e i : Face F) : Set W)) := by
  classical
  set ν : ι → Module.Dual ℝ W := fun i ↦ facetNormal F ((e i : Face F) : Set W) with hν
  obtain ⟨p, hp, -⟩ := exists_pos_mem_depBody e hF h0
  have hp0 : ∑ i, p i • ν i = 0 := hp.2.1
  have hp1 : depMap ν p = (0, 1) := by simp [hp0, hp.2.2]
  have hbasis : ∀ i, depMap ν (Pi.single i 1) = (ν i, 1) := fun i ↦ by simp
  have hinl : ∀ φ : Module.Dual ℝ W, (φ, (0 : ℝ)) ∈ LinearMap.range (depMap ν) := by
    intro φ
    have hspan : φ ∈ Submodule.span ℝ (Set.range ν) := by
      rw [span_range_facetNormal e hF h0]
      trivial
    have key : Submodule.span ℝ (Set.range ν) ≤
        (LinearMap.range (depMap ν)).comap (LinearMap.inl ℝ (Module.Dual ℝ W) ℝ) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1 - p, ?_⟩
      change depMap ν (Pi.single i 1 - p) = (ν i, 0)
      rw [map_sub, hbasis, hp1]
      simp
    exact key hspan
  rintro ⟨φ, r⟩
  have h1 : ((0 : Module.Dual ℝ W), r) ∈ LinearMap.range (depMap ν) :=
    ⟨r • p, by simp [hp1]⟩
  have := add_mem (hinl φ) h1
  simpa using this

/-- Part (c): the dimension of the direction space `K₀` of the dependency
body of the facet normals, `dim K₀ + dim W + 1 = q`, where `q` is the number of facets
(rank--nullity
for the surjective augmented normal map onto `W* × ℝ`). -/
theorem finrank_depDir_add (hF : PolytopeSet F) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) :
    finrank ℝ (depDir fun i ↦ facetNormal F ((e i : Face F) : Set W)) + finrank ℝ W + 1 =
      Fintype.card ι := by
  have hsurj := depMap_surjective e hF h0
  have h := LinearMap.finrank_range_add_finrank_ker
    (depMap fun i ↦ facetNormal F ((e i : Face F) : Set W))
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_prod, Subspace.dual_finrank_eq,
    Module.finrank_self, Module.finrank_pi] at h
  change _ + finrank ℝ (depDir _) = _ at h
  omega

end PolytopeSet

end KalaiD5
