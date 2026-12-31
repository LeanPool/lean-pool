/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.BipyramidDiamond
public import LeanPool.KalaiD5.Geometry.Exposed
public import LeanPool.KalaiD5.Geometry.Facet

/-!
# The bipyramid diamond: the tetrahedral section and the barycentre

Under the hypotheses (D) of `KalaiD5.LocalGeometry.BipyramidDiamond`:
* (d) `PolytopeSet.affineIndependent_diamond`, `PolytopeSet.inter_affineSpan_diamond`: `p, q, a, b`
  are affinely independent and `X ∩ aff {p, q, a, b} = conv {p, q, a, b}`.
* (e) `PolytopeSet.centroid_mem_of_diamond`: the barycentre `c = (p + q + a + b) / 4` lies in `X`
  and in no face other than `X`, so it is a core point of `X` relative to `aff X`.

For (d), each triangle `T_x = conv ({p, q, a, b} \ {x})` of (b) is exposed by a functional `ψ_x`
(`IsFaceOf.exists_eq_argmax`) with maximum `M_x` on `X`. Since `x ∉ T_x`, `ψ_x - M_x` vanishes at
the three other points and is negative at `x`, so at `∑ w_y y` it equals
`(∑ w_y - 1) M_x + w_x (ψ_x x - M_x)`. For an affine dependence (`∑ w_y = 0`, `∑ w_y y = 0`) this
gives `w_x = 0`; for a point of `X ∩ aff {p, q, a, b}` written with `∑ w_y = 1`
(`eq_affineCombination_of_mem_affineSpan_of_fintype`) it gives `w_x ≥ 0`. One could use a
facet `G_x ⊇ T_x` with `x ∉ G_x`; the face `T_x` itself already has these properties, and the
weights need not be unique for the section identity.

For (e), `c` lies in the open segments `(p, c')`, `c' = (q + a + b) / 3`, then `c' ∈ (q, c'')`,
`c'' = (a + b) / 2`, and `c'' ∈ (a, b)`; a face through `c` therefore contains `p, q, a, b` and is
`X` by (c). A point of `X` in no facet is a core point (`PolytopeSet.exists_facet_mem_of_not_core`).
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E} {p q a b : E}

namespace PolytopeSet

omit [AddCommGroup E] [Module ℝ E] in
/-- The six inequalities encoded by `[p, q, a, b].Nodup`. -/
private theorem ne_of_nodup (h : [p, q, a, b].Nodup) :
    p ≠ q ∧ p ≠ a ∧ p ≠ b ∧ q ≠ a ∧ q ≠ b ∧ a ≠ b := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at h
  exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1.1, h.2.1.2, h.2.2⟩

/-- For each `x ∈ {p, q, a, b}`, a functional `ψ` with maximum `M` on `X`, equal to `M` at the
other three points and less than `M` at `x`: the functional exposing the triangle
`conv ({p, q, a, b} \ {x})` of (b). -/
private theorem exists_dual_of_diamond (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hp : p ∈ extremePoints ℝ X)
    (hq : q ∈ extremePoints ℝ X) (hlp : degreeExcess X p = 1 ∧ facetExcess X p = 2)
    (hlq : degreeExcess X q = 1 ∧ facetExcess X q = 2)
    (hEp : {w | IsEdge X p w ∧ edgeDefect X (segment ℝ p w) = 1} = {q, a, b})
    (hEq : {w | IsEdge X q w ∧ edgeDefect X (segment ℝ q w) = 1} = {p, a, b}) {x : E}
    (hx : x ∈ ({p, q, a, b} : Set E)) :
    ∃ ψ : Module.Dual ℝ E, ∃ M : ℝ, (∀ y ∈ X, ψ y ≤ M) ∧
      (∀ z ∈ ({p, q, a, b} : Set E), z ≠ x → ψ z = M) ∧ ψ x < M := by
  obtain ⟨hpq, hpa, hpb, hqa, hqb, hab⟩ :=
    ne_of_nodup (nodup_of_diamond hX h4 hp hq hlp hlq hEp hEq)
  have hD4 : ({p, q, a, b} : Set E).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by simp [hpq, hpa, hpb]),
      Set.ncard_insert_of_notMem (by simp [hqa, hqb]), Set.ncard_pair hab]
  obtain ⟨T, -, -, hext⟩ := exists_triangle_of_diamond hX h4 hp hq hlp hlq hEp hEq
    (S := {p, q, a, b} \ {x}) sdiff_subset (by rw [Set.ncard_sdiff_singleton_of_mem hx, hD4])
  have hextT : extremePoints ℝ (T : Set E) = (T : Set E) ∩ extremePoints ℝ X :=
    T.isFaceOf.extremePoints_eq
  have hxX := mem_extremePoints_of_diamond hp hq hEp hx
  have hxT : x ∉ (T : Set E) := fun h ↦ by
    have hx' : x ∈ extremePoints ℝ (T : Set E) := by
      rw [hextT]
      exact ⟨h, hxX⟩
    rw [hext] at hx'
    exact hx'.2 rfl
  have hST : ∀ z ∈ ({p, q, a, b} : Set E), z ≠ x → z ∈ (T : Set E) := fun z hz hzx ↦ by
    have hz' : z ∈ extremePoints ℝ (T : Set E) := by
      rw [hext]
      exact ⟨hz, hzx⟩
    exact extremePoints_subset hz'
  -- `T` contains one of the three other points
  obtain ⟨t₀, ht₀, ht₀x⟩ : ∃ t₀ ∈ ({p, q, a, b} : Set E), t₀ ≠ x := by
    by_cases hpx : p = x
    · exact ⟨q, by simp, hpx ▸ Ne.symm hpq⟩
    · exact ⟨p, by simp, hpx⟩
  have ht₀T := hST t₀ ht₀ ht₀x
  obtain ⟨ψ, hψ⟩ := T.isFaceOf.exists_eq_argmax hX ⟨t₀, ht₀T⟩
  have hψ' : (T : Set E) = {x ∈ X | ∀ y ∈ X, ψ y ≤ ψ x} := hψ
  have hmax : ∀ t ∈ (T : Set E), t ∈ X ∧ ∀ y ∈ X, ψ y ≤ ψ t := fun t ht ↦ by
    rw [hψ'] at ht
    exact ht
  refine ⟨ψ, ψ t₀, (hmax t₀ ht₀T).2, fun z hz hzx ↦ ?_, ?_⟩
  · have hzT := hST z hz hzx
    exact le_antisymm ((hmax t₀ ht₀T).2 z (hmax z hzT).1) ((hmax z hzT).2 t₀ (hmax t₀ ht₀T).1)
  · by_contra hle
    push Not at hle
    refine hxT ?_
    rw [hψ']
    exact ⟨extremePoints_subset hxX, fun y hy ↦ ((hmax t₀ ht₀T).2 y hy).trans hle⟩

/-- The functionals of `exists_dual_of_diamond` on the family `![p, q, a, b]`: for each index `i`,
`ψ ≤ M` on `X`, `ψ (v i) < M`, and `ψ (∑ w_j v_j) = (∑ w_j) M + w_i (ψ (v i) - M)` for all
weights `w`. -/
private theorem exists_dual_fin_of_diamond (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hp : p ∈ extremePoints ℝ X)
    (hq : q ∈ extremePoints ℝ X) (hlp : degreeExcess X p = 1 ∧ facetExcess X p = 2)
    (hlq : degreeExcess X q = 1 ∧ facetExcess X q = 2)
    (hEp : {w | IsEdge X p w ∧ edgeDefect X (segment ℝ p w) = 1} = {q, a, b})
    (hEq : {w | IsEdge X q w ∧ edgeDefect X (segment ℝ q w) = 1} = {p, a, b}) (i : Fin 4) :
    ∃ ψ : Module.Dual ℝ E, ∃ M : ℝ, (∀ y ∈ X, ψ y ≤ M) ∧ ψ (![p, q, a, b] i) < M ∧
      ∀ w : Fin 4 → ℝ, ψ (∑ j, w j • ![p, q, a, b] j) =
        (∑ j, w j) * M + w i * (ψ (![p, q, a, b] i) - M) := by
  have hd := nodup_of_diamond hX h4 hp hq hlp hlq hEp hEq
  have hmem : ∀ j, ![p, q, a, b] j ∈ ({p, q, a, b} : Set E) := by
    intro j
    fin_cases j <;> simp
  have hinj : ∀ j, j ≠ i → ![p, q, a, b] j ≠ ![p, q, a, b] i := by
    have hget (k : Fin 4) : [p, q, a, b].get k = ![p, q, a, b] k := by
      fin_cases k <;> rfl
    intro j hji h
    exact hji (hd.injective_get ((hget j).trans (h.trans (hget i).symm)))
  obtain ⟨ψ, M, hle, hψ, hlt⟩ := exists_dual_of_diamond hX h4 hp hq hlp hlq hEp hEq (hmem i)
  refine ⟨ψ, M, hle, hlt, fun w ↦ ?_⟩
  have hsingle : ∑ j, w j * (ψ (![p, q, a, b] j) - M) = w i * (ψ (![p, q, a, b] i) - M) :=
    Finset.sum_eq_single i (fun j _ hji ↦ by rw [hψ _ (hmem j) (hinj j hji), sub_self, mul_zero])
      (by simp)
  rw [← hsingle, Finset.sum_mul, ← Finset.sum_add_distrib, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]; ring

/-- **Part (d)**, first part: under (D), `p, q, a, b` are affinely independent. An affine
dependence `∑ w_y y = 0`, `∑ w_y = 0`, evaluated by the functional exposing the triangle opposite
`x`, gives `w_x (ψ_x x - M_x) = 0` with `ψ_x x < M_x`. -/
theorem affineIndependent_diamond (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hp : p ∈ extremePoints ℝ X) (hq : q ∈ extremePoints ℝ X)
    (hlp : degreeExcess X p = 1 ∧ facetExcess X p = 2)
    (hlq : degreeExcess X q = 1 ∧ facetExcess X q = 2)
    (hEp : {w | IsEdge X p w ∧ edgeDefect X (segment ℝ p w) = 1} = {q, a, b})
    (hEq : {w | IsEdge X q w ∧ edgeDefect X (segment ℝ q w) = 1} = {p, a, b}) :
    AffineIndependent ℝ ![p, q, a, b] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw0 hw i
  rw [Finset.weightedVSub_eq_linear_combination _ hw0] at hw
  obtain ⟨ψ, M, -, hlt, hψ⟩ := exists_dual_fin_of_diamond hX h4 hp hq hlp hlq hEp hEq i
  have h := hψ w
  rw [hw, map_zero, hw0, zero_mul, zero_add] at h
  exact (mul_eq_zero.1 h.symm).resolve_right (sub_ne_zero.2 hlt.ne)

/-- **Part (d)**, second part: under (D), `X ∩ aff {p, q, a, b} = conv {p, q, a, b}`, a
tetrahedral section. A point `y = ∑ w_x x` of `X` with `∑ w_x = 1` satisfies `ψ_x y ≤ M_x`, so
`w_x (ψ_x x - M_x) ≤ 0` and `w_x ≥ 0` for the functional exposing the triangle opposite `x`. -/
theorem inter_affineSpan_diamond (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hp : p ∈ extremePoints ℝ X) (hq : q ∈ extremePoints ℝ X)
    (hlp : degreeExcess X p = 1 ∧ facetExcess X p = 2)
    (hlq : degreeExcess X q = 1 ∧ facetExcess X q = 2)
    (hEp : {w | IsEdge X p w ∧ edgeDefect X (segment ℝ p w) = 1} = {q, a, b})
    (hEq : {w | IsEdge X q w ∧ edgeDefect X (segment ℝ q w) = 1} = {p, a, b}) :
    X ∩ affineSpan ℝ {p, q, a, b} = convexHull ℝ {p, q, a, b} := by
  have hrange : Set.range ![p, q, a, b] = {p, q, a, b} := by
    simp only [Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union]
  have hsub : ({p, q, a, b} : Set E) ⊆ X := fun x hx ↦
    extremePoints_subset (mem_extremePoints_of_diamond hp hq hEp hx)
  refine Subset.antisymm ?_ (subset_inter (convexHull_min hsub hX.convex)
    (convexHull_subset_affineSpan _))
  rintro y ⟨hyX, hyA⟩
  rw [← hrange] at hyA ⊢
  obtain ⟨w, hw1, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hyA
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hyX ⊢
  refine (convex_convexHull ℝ _).sum_mem (fun i _ ↦ ?_) hw1
    fun i _ ↦ subset_convexHull ℝ _ (mem_range_self i)
  obtain ⟨ψ, M, hle, hlt, hψ⟩ := exists_dual_fin_of_diamond hX h4 hp hq hlp hlq hEp hEq i
  have h1 := hψ w
  have h2 := hle _ hyX
  rw [hw1, one_mul] at h1
  by_contra hneg
  push Not at hneg
  nlinarith [mul_pos_of_neg_of_neg hneg (sub_neg.2 hlt)]

/-- **Part (e)**: under (D), the barycentre `c = (p + q + a + b) / 4` lies in `X` and in
no face of `X` other than `X`, and it is a core point of `X` relative to `aff X`: for every
`k ∈ vectorSpan ℝ X` some `c + t • k` with `t > 0` lies in `X`. So `aff {p, q, a, b}` meets the
relative interior of `X`. -/
theorem centroid_mem_of_diamond (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hp : p ∈ extremePoints ℝ X) (hq : q ∈ extremePoints ℝ X)
    (hlp : degreeExcess X p = 1 ∧ facetExcess X p = 2)
    (hlq : degreeExcess X q = 1 ∧ facetExcess X q = 2)
    (hEp : {w | IsEdge X p w ∧ edgeDefect X (segment ℝ p w) = 1} = {q, a, b})
    (hEq : {w | IsEdge X q w ∧ edgeDefect X (segment ℝ q w) = 1} = {p, a, b}) :
    (4 : ℝ)⁻¹ • (p + q + a + b) ∈ X ∧
      (∀ K : Face X, (4 : ℝ)⁻¹ • (p + q + a + b) ∈ (K : Set E) → (K : Set E) = X) ∧
      ∀ k ∈ vectorSpan ℝ X, ∃ t : ℝ, 0 < t ∧ (4 : ℝ)⁻¹ • (p + q + a + b) + t • k ∈ X := by
  have hmem : ∀ x ∈ ({p, q, a, b} : Set E), x ∈ X := fun x hx ↦
    extremePoints_subset (mem_extremePoints_of_diamond hp hq hEp hx)
  have hpX := hmem p (by simp)
  have hqX := hmem q (by simp)
  have haX := hmem a (by simp)
  have hbX := hmem b (by simp)
  have h3 : (2 : ℝ)⁻¹ • (a + b) ∈ openSegment ℝ a b :=
    ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, by module⟩
  have h2 : (3 : ℝ)⁻¹ • (q + a + b) ∈ openSegment ℝ q ((2 : ℝ)⁻¹ • (a + b)) :=
    ⟨3⁻¹, 2 / 3, by norm_num, by norm_num, by norm_num, by module⟩
  have h1 : (4 : ℝ)⁻¹ • (p + q + a + b) ∈ openSegment ℝ p ((3 : ℝ)⁻¹ • (q + a + b)) :=
    ⟨4⁻¹, 3 / 4, by norm_num, by norm_num, by norm_num, by module⟩
  have hc'' := hX.convex.openSegment_subset haX hbX h3
  have hc' := hX.convex.openSegment_subset hqX hc'' h2
  have hc := hX.convex.openSegment_subset hpX hc' h1
  have hface : ∀ K : Face X, (4 : ℝ)⁻¹ • (p + q + a + b) ∈ (K : Set E) → (K : Set E) = X := by
    intro K hK
    have hext := K.isFaceOf.isExtreme
    have hc'K := hext.right_mem_of_mem_openSegment hpX hc' hK h1
    have hc''K := hext.right_mem_of_mem_openSegment hqX hc'' hc'K h2
    refine eq_of_diamond_subset hX h4 hp hq hlp hlq hEp hEq K ?_
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨hext.left_mem_of_mem_openSegment hpX hc' hK h1,
        hext.left_mem_of_mem_openSegment hqX hc'' hc'K h2, hext.left_mem_of_mem_openSegment haX hbX
            hc''K h3,
      hext.right_mem_of_mem_openSegment haX hbX hc''K h3⟩
  refine ⟨hc, hface, ?_⟩
  by_contra hcore
  obtain ⟨F, hcF, hF⟩ := hX.exists_facet_mem_of_not_core hc hcore
  have := (Face.coe_eq_iff_rank_eq hX ⟨_, hc⟩ F).1 (hface F hcF)
  omega

end PolytopeSet

end KalaiD5
