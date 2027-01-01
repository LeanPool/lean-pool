/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import LeanPool.KalaiD5.Geometry.Vertices

/-!
# Support faces: every nonempty face of a polytope is exposed

The file also proves the exposedness bridge `PolytopeSet.isFaceOf_iff_isExposed`.

For a linear functional `ψ` write `X^ψ = {x ∈ P | ∀ y ∈ P, ψ y ≤ ψ x}`. In an arbitrary real vector
space (no topology, no finite dimension):
* `isFaceOf_argmax`: `X^ψ` is a face of a convex set `P`;
* `PolytopeSet.argmax_nonempty`, `PolytopeSet.argmax_eq_convexHull`: for a nonempty polytope `X^ψ`
  is nonempty and is the convex hull of the vertices of `P` maximizing `ψ`;
* `IsFaceOf.exists_eq_argmax`: every nonempty face of a polytope is some `X^ψ`.

The proof of the last statement: let `V` be the vertex set of `P` and `F` a nonempty face. A point
of `P` in the affine span of `F` lies in `F` (`IsFaceOf.mem_of_mem_affineSpan`, by reflecting
through a barycentre of `F`), so `conv (V \ F)` misses `aff (F ∩ V)`. Separating the compact set
`conv (V \ F)` from the closed affine subspace `aff (F ∩ V)` (geometric Hahn–Banach) gives a
functional that is bounded below on `aff (F ∩ V)`, hence constant there, and strictly smaller on
`V \ F`. The separation is performed in `Fin n → ℝ` after a linear map `E → Fin n → ℝ` that is
injective on the finite-dimensional span of `V`; the functional is pulled back to `E`.

In a finite-dimensional normed space this gives `PolytopeSet.isFaceOf_iff_isExposed`.
-/

@[expose] public section

open Set

namespace KalaiD5

section Vector

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P F : Set E}

/-- The set where a linear functional attains its maximum over a convex set `P` is a face of `P`. -/
theorem isFaceOf_argmax (hP : Convex ℝ P) (ψ : Module.Dual ℝ E) :
    IsFaceOf {x ∈ P | ∀ y ∈ P, ψ y ≤ ψ x} P := by
  refine ⟨fun x hx z hz a b ha hb hab ↦ ⟨hP hx.1 hz.1 ha hb hab, fun y hy ↦ ?_⟩,
    ⟨fun x hx ↦ hx.1, ?_⟩⟩
  · have h₁ := mul_le_mul_of_nonneg_left (hx.2 y hy) ha
    have h₂ := mul_le_mul_of_nonneg_left (hz.2 y hy) hb
    have e : ψ y = a * ψ y + b * ψ y := by rw [← add_mul, hab, one_mul]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linarith
  · rintro x hx y hy z ⟨hzP, hz⟩ ⟨a, b, ha, hb, hab, rfl⟩
    have hx' := hz x hx
    have hy' := hz y hy
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hx' hy' hz
    -- `ψ z` is a proper convex combination of `ψ x ≤ ψ z` and `ψ y ≤ ψ z`, so `ψ x = ψ z`.
    have ey : ψ y = a * ψ y + b * ψ y := by rw [← add_mul, hab, one_mul]
    have ex : ψ x = a * ψ x + b * ψ x := by rw [← add_mul, hab, one_mul]
    have hyx : ψ y ≤ ψ x := le_of_mul_le_mul_left (by linarith) ha
    have := mul_le_mul_of_nonneg_left hyx hb.le
    have heq : ψ x = a * ψ x + b * ψ y := by linarith
    exact ⟨hx, fun w hw ↦ heq ▸ hz w hw⟩

/-- A linear functional bounded by `r` on `S` is bounded by `r` on `conv S`. -/
private theorem le_of_mem_convexHull {S : Set E} (ψ : Module.Dual ℝ E) {r : ℝ}
    (h : ∀ v ∈ S, ψ v ≤ r) {y : E} (hy : y ∈ convexHull ℝ S) : ψ y ≤ r :=
  convexHull_min (show S ⊆ {x | ψ x ≤ r} from h) (convex_halfSpace_le ψ.isLinear r) hy

/-- A linear functional attains its maximum over a nonempty polytope: it does so at a vertex. -/
theorem PolytopeSet.argmax_nonempty (hP : PolytopeSet P) (hne : P.Nonempty)
    (ψ : Module.Dual ℝ E) : {x ∈ P | ∀ y ∈ P, ψ y ≤ ψ x}.Nonempty := by
  obtain ⟨v, hv, hmax⟩ :=
    Set.exists_max_image _ ψ hP.extremePoints_finite (hP.extremePoints_nonempty hne)
  refine ⟨v, extremePoints_subset hv, fun y hy ↦ ?_⟩
  rw [← hP.convexHull_extremePoints] at hy
  exact le_of_mem_convexHull ψ hmax hy

/-- The face of a polytope where a linear functional is maximal is the convex hull of the vertices
where it is maximal. -/
theorem PolytopeSet.argmax_eq_convexHull (hP : PolytopeSet P) (ψ : Module.Dual ℝ E) :
    {x ∈ P | ∀ y ∈ P, ψ y ≤ ψ x} =
      convexHull ℝ {v ∈ Set.extremePoints ℝ P | ∀ y ∈ P, ψ y ≤ ψ v} := by
  have hF := isFaceOf_argmax hP.convex ψ
  conv_lhs => rw [← (hF.polytopeSet hP).convexHull_extremePoints, hF.extremePoints_eq]
  congr 1
  ext v
  exact ⟨fun ⟨⟨_, h⟩, hv⟩ ↦ ⟨hv, h⟩, fun ⟨hv, h⟩ ↦ ⟨⟨extremePoints_subset hv, h⟩, hv⟩⟩

/-- A point of `P` lying in the affine span of a face `F` of `P` lies in `F`. Write the point `x` as
an affine combination of points of `F`; reflecting `x` through their barycentre `c` by a small
factor gives a convex combination `y` of the same points, and `c` lies in the open segment from `y`
to `x`. -/
theorem IsFaceOf.mem_of_mem_affineSpan (hF : IsFaceOf F P) {x : E} (hxP : x ∈ P)
    (hx : x ∈ affineSpan ℝ F) : x ∈ F := by
  rw [← Subtype.range_coe (s := F)] at hx
  obtain ⟨s, w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan hx
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at hxP ⊢
  have hs : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hw
  set k : ℝ := (s.card : ℝ) with hk_def
  have hk : 0 < k := Nat.cast_pos.2 hs.card_pos
  set M : ℝ := ∑ i ∈ s, |w i| with hM_def
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  set ε : ℝ := (k * (M + 1))⁻¹ with hε_def
  have hε : 0 < ε := by positivity
  have hεM : ε * M ≤ k⁻¹ := by
    rw [hε_def, mul_inv, mul_assoc]
    refine mul_le_of_le_one_right (inv_nonneg.2 hk.le) ?_
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  -- The barycentre `c` of the points, and the reflected point `y`.
  have hc : ∑ i ∈ s, k⁻¹ • (i : E) ∈ F := by
    refine hF.convex.sum_mem (fun _ _ ↦ inv_nonneg.2 hk.le) ?_ fun i _ ↦ i.property
    rw [Finset.sum_const, nsmul_eq_mul, ← hk_def, mul_inv_cancel₀ hk.ne']
  have hy : ∑ i ∈ s, ((1 + ε) * k⁻¹ - ε * w i) • (i : E) ∈ F := by
    refine hF.convex.sum_mem (fun i hi ↦ ?_) ?_ fun i _ ↦ i.property
    · have h₁ : ε * w i ≤ ε * M :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans
          (Finset.single_le_sum (fun j _ ↦ abs_nonneg (w j)) hi)) hε.le
      have h₂ : 0 ≤ ε * k⁻¹ := by positivity
      nlinarith
    · rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hk_def, ← Finset.mul_sum, hw]
      field_simp
      ring
  have hseg : ∑ i ∈ s, k⁻¹ • (i : E) ∈ openSegment ℝ
      (∑ i ∈ s, ((1 + ε) * k⁻¹ - ε * w i) • (i : E)) (∑ i ∈ s, w i • (i : E)) := by
    refine ⟨(1 + ε)⁻¹, ε * (1 + ε)⁻¹, by positivity, by positivity, ?_, ?_⟩
    · rw [← one_add_mul, mul_comm, inv_mul_cancel₀ (by positivity)]
    · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, smul_smul, ← add_smul]
      congr 1
      field_simp
      ring
  exact hF.isExtreme.right_mem_of_mem_openSegment (hF.isExtreme.subset hy) hxP hc hseg

/-- Separation in a finite-dimensional normed space: if the convex hull of a finite set `B` misses
the affine span of `A`, some linear functional is constant on `A` and strictly smaller on `B`.
Geometric Hahn–Banach separates the two sets; a functional bounded below on an affine subspace is
constant on it. -/
private theorem exists_dual_constant_lt_of_finiteDimensional {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {A B : Set E'} (hB : B.Finite)
    (h : Disjoint (convexHull ℝ B) (affineSpan ℝ A : Set E')) :
    ∃ ψ : Module.Dual ℝ E', (∀ a ∈ A, ∀ a' ∈ A, ψ a = ψ a') ∧ ∀ a ∈ A, ∀ b ∈ B, ψ b < ψ a := by
  obtain ⟨f, u, v, hfu, huv, hfv⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ B) (hB.isCompact_convexHull ℝ) (affineSpan ℝ A).convex
    (AffineSubspace.isClosed_of_finiteDimensional _) h
  have hconst : ∀ a ∈ A, ∀ a' ∈ A, f a = f a' := by
    intro a ha a' ha'
    by_contra hne
    have hd : f a' - f a ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have hmem := AffineMap.lineMap_mem ((u - f a) / (f a' - f a))
      (subset_affineSpan ℝ A ha) (subset_affineSpan ℝ A ha')
    have hlt := hfv _ hmem
    rw [AffineMap.lineMap_apply_module, map_add, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul] at hlt
    have : (1 - (u - f a) / (f a' - f a)) * f a + (u - f a) / (f a' - f a) * f a' = u := by
      field_simp
      ring
    linarith
  refine ⟨f.toLinearMap, hconst, fun a ha b hb ↦ ?_⟩
  exact (hfu b (subset_convexHull ℝ B hb)).trans
    (huv.trans (hfv a (subset_affineSpan ℝ A ha)))

/-- Separation in an arbitrary real vector space, for finite `A` and `B`: if the convex hull of `B`
misses the affine span of `A`, some linear functional is constant on `A` and strictly smaller on
`B`. Reduce to `Fin n → ℝ` by a linear map that is injective on the finite-dimensional span of
`A ∪ B`. -/
private theorem exists_dual_constant_lt {A B : Set E} (hA : A.Finite) (hB : B.Finite)
    (h : Disjoint (convexHull ℝ B) (affineSpan ℝ A : Set E)) :
    ∃ ψ : Module.Dual ℝ E, (∀ a ∈ A, ∀ a' ∈ A, ψ a = ψ a') ∧ ∀ a ∈ A, ∀ b ∈ B, ψ b < ψ a := by
  set U := Submodule.span ℝ (A ∪ B)
  have : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (hA.union hB)
  let e := (Module.finBasis ℝ U).equivFun
  obtain ⟨L, hL⟩ := LinearMap.exists_extend (e : U →ₗ[ℝ] Fin (Module.finrank ℝ U) → ℝ)
  have hLU : ∀ x (hx : x ∈ U), L x = e ⟨x, hx⟩ := fun x hx ↦ LinearMap.congr_fun hL ⟨x, hx⟩
  have hinj : ∀ x ∈ U, ∀ y ∈ U, L x = L y → x = y := by
    intro x hx y hy hxy
    rw [hLU x hx, hLU y hy] at hxy
    exact congrArg Subtype.val (e.injective hxy)
  have h' : Disjoint (convexHull ℝ (L '' B)) (affineSpan ℝ (L '' A) : Set _) := by
    rw [← LinearMap.image_convexHull, ← LinearMap.coe_toAffineMap, ← AffineSubspace.map_span,
      AffineSubspace.coe_map, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hxU : x ∈ U :=
      convexHull_min (subset_union_right.trans Submodule.subset_span) U.convex hx
    have hyU : y ∈ U := Submodule.span_mono subset_union_left (affineSpan_subset_span hy)
    rw [LinearMap.coe_toAffineMap] at hyx
    exact Set.disjoint_left.1 h hx (hinj y hyU x hxU hyx ▸ hy)
  obtain ⟨φ, h₁, h₂⟩ := exists_dual_constant_lt_of_finiteDimensional (hB.image L) h'
  exact ⟨φ ∘ₗ L, fun a ha a' ha' ↦ h₁ _ (mem_image_of_mem L ha) _ (mem_image_of_mem L ha'),
    fun a ha b hb ↦ h₂ _ (mem_image_of_mem L ha) _ (mem_image_of_mem L hb)⟩

/-- Every nonempty face of a polytope, in an arbitrary real vector space, is the set where some
linear functional attains its maximum. -/
theorem IsFaceOf.exists_eq_argmax (hP : PolytopeSet P) (hF : IsFaceOf F P) (hne : F.Nonempty) :
    ∃ ψ : Module.Dual ℝ E, F = {x ∈ P | ∀ y ∈ P, ψ y ≤ ψ x} := by
  set V := Set.extremePoints ℝ P with hV_def
  have hV : V.Finite := hP.extremePoints_finite
  -- No point of `conv (V \ F)` lies in the affine span of `F ∩ V`.
  have hdisj : Disjoint (convexHull ℝ (V \ F)) (affineSpan ℝ (F ∩ V) : Set E) := by
    rw [Set.disjoint_left]
    intro x hx hxA
    have hx' : x ∈ P \ F := convexHull_min
      (show V \ F ⊆ P \ F from fun v hv ↦ ⟨extremePoints_subset hv.1, hv.2⟩)
      (hF.isExtreme.convex_sdiff hP.convex) hx
    exact hx'.2 (hF.mem_of_mem_affineSpan hx'.1 (affineSpan_mono ℝ inter_subset_left hxA))
  obtain ⟨ψ, hconst, hlt⟩ :=
    exists_dual_constant_lt (hV.subset inter_subset_right) (hV.subset sdiff_subset) hdisj
  obtain ⟨a₀, ha₀⟩ : (F ∩ V).Nonempty := by
    rw [hV_def, ← hF.extremePoints_eq]
    exact (hF.polytopeSet hP).extremePoints_nonempty hne
  -- `ψ` is at most `ψ a₀` on the vertices, hence on `P`.
  have hle : ∀ y ∈ P, ψ y ≤ ψ a₀ := by
    intro y hy
    rw [← hP.convexHull_extremePoints] at hy
    refine le_of_mem_convexHull ψ (fun v hv ↦ ?_) hy
    by_cases hvF : v ∈ F
    · exact (hconst a₀ ha₀ v ⟨hvF, hv⟩).ge
    · exact (hlt a₀ ha₀ v ⟨hv, hvF⟩).le
  refine ⟨ψ, ?_⟩
  rw [hP.argmax_eq_convexHull]
  conv_lhs => rw [← (hF.polytopeSet hP).convexHull_extremePoints, hF.extremePoints_eq]
  congr 1
  ext v
  refine ⟨fun ⟨hvF, hv⟩ ↦ ⟨hv, fun y hy ↦ (hle y hy).trans (hconst a₀ ha₀ v ⟨hvF, hv⟩).le⟩,
    fun ⟨hv, hmax⟩ ↦ ⟨?_, hv⟩⟩
  by_contra hvF
  exact (hlt a₀ ha₀ v ⟨hv, hvF⟩).not_ge (hmax a₀ (extremePoints_subset ha₀.2))

end Vector

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P F : Set E}

/-- In a finite-dimensional real normed space, the faces of a polytope are exactly its exposed
subsets. The empty set is both a face and
(vacuously) exposed. -/
theorem PolytopeSet.isFaceOf_iff_isExposed (hP : PolytopeSet P) :
    IsFaceOf F P ↔ IsExposed ℝ P F := by
  refine ⟨fun hF hne ↦ ?_, fun h ↦ ⟨h.convex hP.convex, h.isExtreme⟩⟩
  obtain ⟨ψ, hψ⟩ := hF.exists_eq_argmax hP hne
  exact ⟨LinearMap.toContinuousLinearMap ψ, hψ⟩

end Normed

end KalaiD5
