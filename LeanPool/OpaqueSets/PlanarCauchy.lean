/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.PolytopeBoundary
public import LeanPool.OpaqueSets.PlanarLineSections
public import LeanPool.OpaqueSets.PlanarCauchyLimit
public import LeanPool.OpaqueSets.External.Tanaka.CroftonEngine

/-! Cauchy's perimeter inequality for the Hausdorff measure of a convex frontier. -/

@[expose] public section

namespace OpaqueSets

open Set MeasureTheory PlanarOpaqueSets
open scoped ENNReal BigOperators InnerProductSpace Pointwise

theorem flat_line_model (F : Set (Space 2)) (hm : MeasurableSet F)
    (u : Space 2) (hu : ‖u‖ = 1) (b : ℝ) (hline : ∀ z ∈ F, ⟪u, z⟫_ℝ = b) :
    ∃ (v : Space 2) (D : Set ℝ), ‖v‖ = 1 ∧ MeasurableSet D ∧
      (fun t : ℝ => b • u + t • v) '' D = F ∧ volume D = hmeasure 1 F := by
  let v := mkE2 (-(u 1)) (u 0)
  have h2 : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by rw [← norm_sq_eq, hu, one_pow]
  have hv : ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simpa [norm_sq_eq, v, add_comm] using h2
  let g (t : ℝ) := b • u + t • v
  have hg : Isometry g := by
    apply Isometry.of_dist_eq
    intro t s
    simp only [g, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hv, mul_one]
  let D := g ⁻¹' F
  have hD : MeasurableSet D := hm.preimage hg.continuous.measurable
  have he : g '' D = F := by
    apply subset_antisymm (image_preimage_subset _ _)
    intro z hz
    have hu' := hline z hz
    rw [inner_eq] at hu'
    let t := -(u 1) * z 0 + u 0 * z 1
    have hx : g t = z := by
      ext i
      fin_cases i
      · change b * u 0 + t * (-(u 1)) = z 0
        rw [← hu']
        dsimp only [t]
        linear_combination (z 0) * h2
      · change b * u 1 + t * u 0 = z 1
        rw [← hu']
        dsimp only [t]
        linear_combination (z 1) * h2
    exact ⟨t, show g t ∈ F by rw [hx]; exact hz, hx⟩
  have hvol : volume D = hmeasure 1 F := by
    rw [← he, hg.euclideanHausdorffMeasure_image]
    simpa using (congrArg (fun μ : Measure ℝ => μ D)
      (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ))).symm
  exact ⟨v, D, hv, hD, he, hvol⟩

/-- On a measurable part of a straight line the shadow is the absolute
projected tangent times Hausdorff length, also for a perpendicular shadow. -/
theorem flat_shadow_mass (F : Set (Space 2)) (hm : MeasurableSet F)
    (u : Space 2) (hu : ‖u‖ = 1) (b : ℝ) (hline : ∀ z ∈ F, ⟪u, z⟫_ℝ = b) :
    (∀ α, MeasurableSet (proj α '' F)) ∧
    Measurable (fun α => volume (proj α '' F)) ∧
    (∫⁻ α in Icc (0 : ℝ) Real.pi, volume (proj α '' F)) = 2 * hmeasure 1 F := by
  obtain ⟨v, D, hv, hD, he, hvol⟩ := flat_line_model F hm u hu b hline
  let g (t : ℝ) := b • u + t • v
  let s : Seg := ⟨0, v⟩
  have hlen : s.len = 1 := by simp [s, Seg.len, hv]
  have hproj (α : ℝ) : proj α '' F =
      (fun t : ℝ => b * proj α u + t) '' ((proj α v) • D) := by
    rw [← he, Set.image_image]
    change _ = (fun t => b * proj α u + t) '' ((fun t : ℝ => (proj α v) • t) '' D)
    rw [Set.image_image]
    congr 1
    funext t
    simp [proj_add, proj_smul, mul_comm]
  have hlenproj α : s.projLen α = |proj α v| := by simp [s, Seg.projLen, proj]
  have hval (α : ℝ) : volume (proj α '' F) = ENNReal.ofReal (s.projLen α) * volume D := by
    rw [hproj, image_add_left, measure_preimage_add, Measure.addHaar_smul, Module.finrank_self,
      pow_one, hlenproj]
  refine ⟨?_,?_,?_⟩
  · intro α
    rw [hproj]
    apply (Homeomorph.addLeft (b * proj α u)).measurableEmbedding.measurableSet_image.mpr
    by_cases hz : proj α v = 0
    · rw [hz]
      have hh : ((0 : ℝ) • D).Subsingleton :=
        (subsingleton_singleton (a := (0 : ℝ))).anti
          (show (0 : ℝ) • D ⊆ {0} by rintro x ⟨t, _, rfl⟩; simp)
      exact hh.countable.measurableSet
    · exact hD.const_smul_of_ne_zero hz
  · simp only [hval]
    exact (ENNReal.measurable_ofReal.comp (measurable_seg_projLen s)).mul measurable_const
  · simp only [hval]
    have hm' : Measurable (fun α => ENNReal.ofReal (s.projLen α)) :=
      ENNReal.measurable_ofReal.comp (measurable_seg_projLen s)
    rw [lintegral_mul_const _ hm', lintegral_seg_projLen, hlen, mul_one, hvol]
    norm_num

theorem angular_overlap_bound {n : ℕ} {K : Set (Space 2)} (hK : FullBody K)
    (F : Fin n → Set (Space 2)) (hd : Pairwise fun i j => Disjoint (F i) (F j))
    (he : (⋃ i, F i) = frontier K) (hm : ∀ i α, MeasurableSet (proj α '' F i)) (α : ℝ) :
    ∑ i, volume (proj α '' F i) ≤ 2 * volume (proj α '' K) := by
  classical
  let J i := proj α '' F i
  let J0 := proj α '' K
  have hJ0 := (hK.1.image (continuous_proj α)).isClosed.measurableSet
  let f (i : Fin n) := (J i).indicator (fun _ => (1 : ℝ≥0∞))
  have hf i : Measurable (f i) := measurable_const.indicator (hm i α)
  have hsub i : F i ⊆ frontier K := by rw [← he]; exact subset_iUnion F i
  have hpt : ∀ᵐ t ∂(volume : Measure ℝ), ∑ i, f i t ≤ J0.indicator (fun _ => (2 : ℝ≥0∞)) t := by
    filter_upwards [planar_frontier_fiber_card hK α] with t hcard
    by_cases ht : t ∈ J0
    · rw [indicator_of_mem ht]
      let I := Finset.univ.filter (fun i => t ∈ J i)
      have hc (i : I) : ∃ x ∈ F i.val, proj α x = t := (Finset.mem_filter.mp i.property).2
      choose x hx hxt using hc
      let A := frontier K ∩ (proj α ⁻¹' {t})
      have hinj : Function.Injective x := by
        intro i j hij
        by_contra hne
        have hxj : x i ∈ F j.val := by rw [hij]; exact hx j
        exact (Set.disjoint_left.mp (hd (fun h => hne (Subtype.ext h)))) (hx i) hxj
      have hmem : range x ⊆ A := by
        rintro _ ⟨i, rfl⟩
        exact ⟨hsub _ (hx i), hxt i⟩
      have hcount : I.card ≤ 2 := by
        have h := (Set.encard_mono hmem).trans hcard
        simpa [hinj.encard_range, ENat.card_eq_coe_fintype_card] using h
      have he' : (∑ i, f i t) = (I.card : ℝ≥0∞) := by
        simp [f, I, Set.indicator, Finset.sum_boole]
      rw [he']
      exact_mod_cast hcount
    · rw [indicator_of_notMem ht]
      have hno i : t ∉ J i := fun h => ht (image_mono ((hsub i).trans
        hK.1.isClosed.frontier_subset) h)
      simp [f, hno]
  calc
    _ = ∫⁻ t, ∑ i, f i t := by
      rw [lintegral_finsetSum Finset.univ (fun i _ => hf i)]
      simp [f, J, lintegral_indicator, hm]
    _ ≤ ∫⁻ t, J0.indicator (fun _ => (2 : ℝ≥0∞)) t := lintegral_mono_ae hpt
    _ = _ := by simp [lintegral_indicator hJ0, J0]

theorem polygon_cauchy_perimeter (V : Finset (Space 2))
    (hP : FullBody (convexHull ℝ (V : Set (Space 2)))) :
    hmeasure 1 (frontier (convexHull ℝ (V : Set (Space 2)))) ≤
      ∫⁻ α in Icc (0 : ℝ) Real.pi, volume (proj α '' convexHull ℝ (V : Set (Space 2))) := by
  let P := convexHull ℝ (V : Set (Space 2))
  obtain ⟨n, F, u, b, hm, hd, he, hu, hF, _⟩ := polytope_boundary_patches V hP
  have h i := flat_shadow_mass (F i) (hm i) (u i) (hu i) (b i) (hF i)
  have htwo : 2 * hmeasure 1 (frontier P) ≤
      2 * (∫⁻ α in Icc (0 : ℝ) Real.pi, volume (proj α '' P)) := by
    calc
      _ = ∑ i, 2 * hmeasure 1 (F i) := by rw [← he, measure_iUnion hd hm, tsum_fintype,
        Finset.mul_sum]
      _ = ∫⁻ α in Icc (0 : ℝ) Real.pi, ∑ i, volume (proj α '' F i) := by
        rw [lintegral_finsetSum Finset.univ (fun i _ => (h i).2.1)]
        exact Finset.sum_congr rfl (fun i _ => (h i).2.2.symm)
      _ ≤ ∫⁻ α in Icc (0 : ℝ) Real.pi, 2 * volume (proj α '' P) :=
        lintegral_mono (angular_overlap_bound hP F hd he (fun i => (h i).1))
      _ = _ := lintegral_const_mul' _ _ (by norm_num)
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp htwo

/-- Hausdorff perimeter is bounded by the angular integral of the lengths
of the actual orthogonal projections of the convex body. -/
theorem planar_cauchy_perimeter {K : Set (Space 2)} (hK : FullBody K) :
    hmeasure 1 (frontier K) ≤ ∫⁻ α in Icc (0 : ℝ) Real.pi, volume (proj α '' K) :=
  planar_cauchy_of_polytopes polygon_cauchy_perimeter hK

end OpaqueSets
