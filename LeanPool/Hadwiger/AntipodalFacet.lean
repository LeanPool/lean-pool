/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/

/- Lean Pool moved this file from lean-hadwiger and ported it to its pinned Mathlib. -/
module

public import LeanPool.Hadwiger.AntipodalPacking
public import LeanPool.Hadwiger.Geometry.Polytope.Faces
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Facets of an extremal antipodal hull

The translative tiling restricts to each facet. In the direction space of the
facet this is a tiling by the projected facet vertices, which inherit antipodality.
-/

open Set MeasureTheory ConvexGeom
open scoped ENNReal Pointwise Topology

namespace Hadwiger

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Projection to a functional's kernel along a vector at height one. -/
public noncomputable def facetProjection (ℓ : E →L[ℝ] ℝ) (p : E) (hp : ℓ p = 1) :
    E →L[ℝ] ℓ.toLinearMap.ker :=
  (ContinuousLinearMap.id ℝ E - ℓ.smulRight p).codRestrict _ fun x => by
    change ℓ (x - ℓ x • p) = 0
    rw [map_sub, map_smul, smul_eq_mul, hp, mul_one, sub_self]

@[simp]
public theorem facetProjection_coe (ℓ : E →L[ℝ] ℝ) (p : E) (hp : ℓ p = 1) (x : E) :
    ((facetProjection ℓ p hp x : ℓ.toLinearMap.ker) : E) = x - ℓ x • p := by
  unfold facetProjection
  rfl

/-- Decomposition into a height and an element of the corresponding kernel. -/
public noncomputable def heightLinearEquiv (ℓ : E →L[ℝ] ℝ) (p : E) (hp : ℓ p = 1) :
    (ℝ × ℓ.toLinearMap.ker) ≃ₗ[ℝ] E where
  toFun x := x.1 • p + (x.2 : E)
  invFun x := (ℓ x, facetProjection ℓ p hp x)
  map_add' x y := by change (x.1 + y.1) • p + ((x.2 : E) + y.2) = _; module
  map_smul' c x := by
    change (c * x.1) • p + c • (x.2 : E) = c • (x.1 • p + (x.2 : E))
    rw [smul_add, smul_smul]
  left_inv x := by
    have hz : ℓ (x.2 : E) = 0 := x.2.property
    have hs : ℓ (x.1 • p + x.2) = x.1 := by rw [map_add, map_smul, hp, hz]; simp
    apply Prod.ext hs
    apply Subtype.ext
    dsimp only
    rw [facetProjection_coe, hs]
    abel
  right_inv x := by simp only [facetProjection_coe]; abel

@[simp]
public theorem heightLinearEquiv_apply (ℓ : E →L[ℝ] ℝ) (p : E) (hp : ℓ p = 1)
    (x : ℝ × ℓ.toLinearMap.ker) :
    heightLinearEquiv ℓ p hp x = x.1 • p + (x.2 : E) := by
  unfold heightLinearEquiv
  rfl

@[simp]
public theorem heightLinearEquiv_symm_apply (ℓ : E →L[ℝ] ℝ) (p : E) (hp : ℓ p = 1) (x : E) :
    (heightLinearEquiv ℓ p hp).symm x = (ℓ x, facetProjection ℓ p hp x) := by
  unfold heightLinearEquiv
  rfl

variable [FiniteDimensional ℝ E]

/-- A nonzero functional with a vector at height one has a kernel of codimension one. -/
public theorem finrank_ker_add_one (ℓ : E →L[ℝ] ℝ) (p : E) (hp : ℓ p = 1) :
    Module.finrank ℝ ℓ.toLinearMap.ker + 1 = Module.finrank ℝ E := by
  apply Module.Dual.finrank_ker_add_one_of_ne_zero
  intro h
  have hp0 : ℓ p = 0 := LinearMap.congr_fun h p
  linarith

/-- A facet of an extremal antipodal hull projects to a full-dimensional extremal
antipodal hull in the kernel of its supporting functional. -/
public theorem antipodal_facet_projection [MeasurableSpace E] [BorelSpace E]
    {S : Finset E} (hS : IsAntipodal (S : Set E))
    (hCard : S.card = 2 ^ Module.finrank ℝ E)
    (hInt : (interior (convexHull ℝ (S : Set E))).Nonempty)
    {ℓ : E →L[ℝ] ℝ} {p : E} (hp : ℓ p = 1)
    (hBound : ∀ x ∈ convexHull ℝ (S : Set E), ℓ x ≤ 1)
    (hSpan : (affineSpan ℝ {x ∈ convexHull ℝ (S : Set E) | ℓ x = 1} : Set E) =
      {x | ℓ x = 1}) :
    let F := {x ∈ convexHull ℝ (S : Set E) | ℓ x = 1}
    let A := S.filter fun x => ℓ x = 1
    let P := facetProjection ℓ p hp
    ∃ T : Finset ℓ.toLinearMap.ker, (T : Set ℓ.toLinearMap.ker) = P '' (A : Set E) ∧
      P '' F = convexHull ℝ (T : Set ℓ.toLinearMap.ker) ∧
      IsAntipodal (T : Set ℓ.toLinearMap.ker) ∧
      (interior (convexHull ℝ (T : Set ℓ.toLinearMap.ker))).Nonempty ∧
      T.card = 2 ^ Module.finrank ℝ ℓ.toLinearMap.ker ∧ A.card = T.card := by
  classical
  let B := convexHull ℝ (S : Set E)
  let F : Set E := {x ∈ B | ℓ x = 1}
  let A := S.filter fun x => ℓ x = 1
  let H := ℓ.toLinearMap.ker
  let P := facetProjection ℓ p hp
  let T := A.image P
  let D := convexHull ℝ (T : Set H)
  have hA (x : E) : x ∈ A ↔ x ∈ S ∧ ℓ x = 1 := Finset.mem_filter
  have hT : (T : Set H) = P '' (A : Set E) := Finset.coe_image
  have hF : F = convexHull ℝ (A : Set E) := by
    have h := convexHull_inter_hyperplane (S : Set E) ℓ.toLinearMap 1
      (fun x hx => hBound x (subset_convexHull ℝ _ hx))
    change F = convexHull ℝ (A : Set E)
    have hSet : (A : Set E) = (S : Set E) ∩ {x | ℓ x = 1} := Set.ext hA
    rw [hSet]
    exact h
  have hD : P '' F = D := by
    rw [hF, ← ContinuousLinearMap.coe_coe, LinearMap.image_convexHull]
    change convexHull ℝ (P '' (A : Set E)) = convexHull ℝ (T : Set H)
    rw [hT]
  have hP (x : E) (hx : ℓ x = 1) : x = p + (P x : E) := by
    rw [facetProjection_coe, hx, one_smul]
    abel
  have hInj : Set.InjOn P (A : Set E) := by
    intro x hx y hy he
    rw [hP x ((hA x).mp hx).2, hP y ((hA y).mp hy).2, he]
  have hAnti : IsAntipodal (T : Set H) := by
    rw [hT]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    have hxS := ((hA x).mp hx).1
    have hyS := ((hA y).mp hy).1
    have hn : x ≠ y := fun h => hxy (congrArg P h)
    obtain ⟨g, hg, hRange⟩ := hS x hxS y hyS hn
    let gH := g.comp H.subtypeL
    have hVal (z : E) (hz : z ∈ A) : g z = g p + gH (P z) := by
      nth_rw 1 [hP z ((hA z).mp hz).2]
      exact g.map_add _ _
    refine ⟨gH, ?_, ?_⟩
    · rw [hVal x hx, hVal y hy] at hg
      exact lt_of_add_lt_add_left hg
    · rintro _ ⟨z, hz, rfl⟩
      have ⟨hl, hr⟩ := hRange z ((hA z).mp hz).1
      rw [hVal x hx, hVal z hz] at hl
      rw [hVal z hz, hVal y hy] at hr
      exact ⟨le_of_add_le_add_left hl, le_of_add_le_add_left hr⟩
  have hDInt : (interior D).Nonempty := by
    apply (convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top.mpr
    change affineSpan ℝ D = ⊤
    rw [← hD]
    change affineSpan ℝ (P.toLinearMap.toAffineMap '' F) = ⊤
    rw [← AffineSubspace.map_span]
    apply top_unique
    intro x _
    rw [← SetLike.mem_coe, AffineSubspace.coe_map, hSpan]
    have hx : ℓ (x : E) = 0 := x.property
    refine ⟨p + (x : E), ?_, Subtype.ext ?_⟩
    · change ℓ (p + (x : E)) = 1
      rw [map_add, hp, hx, add_zero]
    · change (P (p + (x : E)) : E) = (x : E)
      rw [facetProjection_coe, map_add, hp, hx, add_zero, one_smul]
      abel
  have hTile := hS.add_hull_eq_double hCard hInt
  have hTileF : (A : Set E) + F = (2 : ℝ) • F := by
    apply subset_antisymm
    · have hSub : (A : Set E) ⊆ F := by
        intro x hx
        obtain ⟨hxS, hℓx⟩ := (hA x).mp hx
        exact ⟨subset_convexHull ℝ _ hxS, hℓx⟩
      have hConvF : Convex ℝ F := hF ▸ convex_convexHull ℝ _
      have hTwo : (2 : ℝ) • F = F + F := by
        simpa only [one_add_one_eq_two, one_smul] using hConvF.add_smul zero_le_one zero_le_one
      rw [hTwo]
      exact add_subset_add_right hSub
    · rintro x ⟨z, hz, rfl⟩
      have hzF : z ∈ B ∧ ℓ z = 1 := hz
      have hx : (2 : ℝ) • z ∈ (S : Set E) + B := by
        rw [hTile]
        exact Set.smul_mem_smul_set hzF.1
      obtain ⟨v, hv, y, hy, hEq⟩ := Set.mem_add.mp hx
      have hSum := congrArg ℓ hEq
      rw [map_add, map_smul, hzF.2, smul_eq_mul, mul_one] at hSum
      have hvB : v ∈ B := subset_convexHull ℝ _ hv
      have hℓv := hBound v hvB
      have hℓy := hBound y hy
      exact Set.mem_add.mpr ⟨v, (hA v).mpr ⟨hv, by linarith⟩, y, ⟨hy, by linarith⟩, hEq⟩
  have hTileD : (T : Set H) + D = (2 : ℝ) • D := by
    rw [hT, ← hD, ← Set.image_add P, hTileF, Set.image_smul_comm P _ _ (P.map_smul _)]
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  have hDComp : IsCompact D := T.finite_toSet.isCompact_convexHull ℝ
  have hDVol0 : volume D ≠ 0 := (Measure.measure_pos_of_nonempty_interior volume hDInt).ne'
  have hn : (T : Set H).Nonempty := by
    rw [← convexHull_nonempty_iff (𝕜 := ℝ)]
    exact hDInt.mono interior_subset
  have hVol := congrArg (volume : Measure H) hTileD
  rw [volume_translates (convex_convexHull ℝ _) hDComp.isClosed (hAnti.disjoint_hull_translates hn),
    Measure.addHaar_smul_of_nonneg volume (by norm_num : (0 : ℝ) ≤ 2)] at hVol
  have hScale : ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ H) =
      ((2 ^ Module.finrank ℝ H : ℕ) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_pow (by norm_num), Nat.cast_pow]
    norm_num
  rw [hScale, ENNReal.mul_left_inj hDVol0 hDComp.measure_lt_top.ne] at hVol
  exact ⟨T, hT, hD, hAnti, hDInt, by exact_mod_cast hVol,
    (Finset.card_image_of_injOn hInj).symm⟩

end Hadwiger
