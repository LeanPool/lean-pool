/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianOrderedBridgeReversal
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.Suffix
public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.WholeLineProducts

/-! # Tightness from the two halves of a bridge path -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.DL

/-- The literal initial half and the initial half of the reversed path. -/
noncomputable def bridgeHalfPaths {n : ℕ} (T : ℝ≥0)
    (X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    (Fin n → C(Icc (0 : ℝ) ((T / 2 : ℝ≥0) : ℝ), ℝ)) ×
      (Fin n → C(Icc (0 : ℝ) ((T / 2 : ℝ≥0) : ℝ), ℝ)) :=
  (fun i => prefixPath (half_le_self (show (0 : ℝ≥0) ≤ T from zero_le)) (X i),
   fun i => prefixPath (half_le_self (show (0 : ℝ≥0) ≤ T from zero_le)) (reverseIntervalPath 0 T (X
     i)))

/-- The two half restrictions preserve the sup distance, as in DOV SS:brownian. -/
theorem bridgeHalfPaths_isometry {n : ℕ} (T : ℝ≥0) : Isometry (bridgeHalfPaths (n := n) T) := by
  apply isometry_iff_dist_eq.mpr
  intro X Y
  apply le_antisymm
  · -- Each half evaluation is an evaluation of the original path.
    rw [Prod.dist_eq]
    apply max_le
    all_goals
      apply (dist_pi_le_iff dist_nonneg).2
      intro i
      apply (ContinuousMap.dist_le dist_nonneg).2
      intro u
      change dist (X i _) (Y i _) ≤ dist X Y
      exact (ContinuousMap.dist_apply_le_dist _).trans (dist_le_pi_dist X Y i)
  · -- Every time lies in the first half or is the reflection of one there.
    apply (dist_pi_le_iff dist_nonneg).2
    intro i
    apply (ContinuousMap.dist_le dist_nonneg).2
    intro u
    by_cases hu : (u : ℝ) ≤ (T : ℝ) / 2
    · let v : Icc (0 : ℝ) ((T / 2 : ℝ≥0) : ℝ) := ⟨u, u.property.1, by simpa using hu⟩
      have h : dist ((bridgeHalfPaths T X).1 i v) ((bridgeHalfPaths T Y).1 i v) ≤
          dist (bridgeHalfPaths T X) (bridgeHalfPaths T Y) := by
        rw [Prod.dist_eq]
        exact (ContinuousMap.dist_apply_le_dist (f := (bridgeHalfPaths T X).1 i)
          (g := (bridgeHalfPaths T Y).1 i) v).trans
          ((dist_le_pi_dist (bridgeHalfPaths T X).1 (bridgeHalfPaths T Y).1 i).trans
            (le_max_left _ _))
      simpa only [Prod.dist_eq, bridgeHalfPaths, prefixPath, ContinuousMap.coe_mk, v] using h
    · let v : Icc (0 : ℝ) ((T / 2 : ℝ≥0) : ℝ) :=
        ⟨(T : ℝ) - u, by
          constructor
          · linarith [u.property.2]
          · change (T : ℝ) - u ≤ (T : ℝ) / 2
            linarith⟩
      have h : dist ((bridgeHalfPaths T X).2 i v) ((bridgeHalfPaths T Y).2 i v) ≤
          dist (bridgeHalfPaths T X) (bridgeHalfPaths T Y) := by
        rw [Prod.dist_eq]
        exact (ContinuousMap.dist_apply_le_dist (f := (bridgeHalfPaths T X).2 i)
          (g := (bridgeHalfPaths T Y).2 i) v).trans
          ((dist_le_pi_dist (bridgeHalfPaths T X).2 (bridgeHalfPaths T Y).2 i).trans
            (le_max_right _ _))
      simpa only [Prod.dist_eq, bridgeHalfPaths, prefixPath, reverseIntervalPath,
        ContinuousMap.coe_mk, zero_add, v, sub_sub_cancel] using h

/-- Tightness of both half-path marginals implies tightness of the whole path,
using `bridgeHalfPaths_isometry` and compact preimages. -/
theorem isTightMeasureSet_of_bridgeHalfPaths {n : ℕ} (T : ℝ≥0)
    (S : Set (Measure (Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ))))
    (h₁ : IsTightMeasureSet ((fun μ => μ.map (fun X => (bridgeHalfPaths T X).1)) '' S))
    (h₂ : IsTightMeasureSet ((fun μ => μ.map (fun X => (bridgeHalfPaths T X).2)) '' S)) :
    IsTightMeasureSet S := by
  classical
  let F := bridgeHalfPaths (n := n) T
  have hF : Isometry F := bridgeHalfPaths_isometry T
  have hc : Topology.IsClosedEmbedding F := hF.isClosedEmbedding
  have hm₁ : Measurable (fun X => (F X).1) := continuous_fst.comp hF.continuous |>.measurable
  have hm₂ : Measurable (fun X => (F X).2) := continuous_snd.comp hF.continuous |>.measurable
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  -- Compact marginal witnesses use half of the allowed error each.
  obtain ⟨K₁, hK₁, hb₁⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp h₁ (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨K₂, hK₂, hb₂⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp h₂ (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨F ⁻¹' (K₁ ×ˢ K₂), hc.isCompact_preimage (hK₁.prod hK₂), ?_⟩
  intro μ hμ
  -- A path outside the compact preimage misses at least one marginal witness.
  have hcover : (F ⁻¹' (K₁ ×ˢ K₂))ᶜ ⊆
      (fun X => (F X).1) ⁻¹' K₁ᶜ ∪ (fun X => (F X).2) ⁻¹' K₂ᶜ := by
    intro X hX
    simpa only [mem_compl_iff, mem_preimage, mem_prod, not_and_or, mem_union] using hX
  calc
    μ (F ⁻¹' (K₁ ×ˢ K₂))ᶜ ≤ _ := measure_mono hcover
    _ ≤ _ := measure_union_le _ _
    _ = μ.map (fun X => (F X).1) K₁ᶜ + μ.map (fun X => (F X).2) K₂ᶜ := by
      rw [Measure.map_apply hm₁ hK₁.measurableSet.compl,
        Measure.map_apply hm₂ hK₂.measurableSet.compl]
    _ ≤ ε / 2 + ε / 2 := add_le_add (hb₁ _ ⟨μ, hμ, rfl⟩) (hb₂ _ ⟨μ, hμ, rfl⟩)
    _ = ε := ENNReal.add_halves ε

/-- Equal-endpoint ordered bridges are tight when their initial halves are tight,
by `map_orderedBrownianBridgeKernel_reverse` and `isTightMeasureSet_of_bridgeHalfPaths`. -/
theorem isTightMeasureSet_orderedBrownianBridgeKernel_of_prefix {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (S : Set {x : Fin n → ℝ // StrictMono x})
    (h : IsTightMeasureSet ((fun x =>
      (orderedBrownianBridgeKernel T hT x.val x).map
        (fun X i => prefixPath (half_le_self (show (0 : ℝ≥0) ≤ T from zero_le)) (X i))) '' S)) :
    IsTightMeasureSet ((fun x => orderedBrownianBridgeKernel T hT x.val x) '' S) := by
  let P := fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
    fun i => prefixPath (half_le_self (show (0 : ℝ≥0) ≤ T from zero_le)) (X i)
  let R := fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
    fun i => reverseIntervalPath 0 (T : ℝ) (X i)
  have hP : Measurable P := Measurable.of_eval fun i =>
    (BrownianBridgeGibbs.measurable_prefixPath _).comp (measurable_pi_apply i)
  have hR : Measurable R := Measurable.of_eval fun i => by
    change Measurable (fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) => reverseIntervalPath 0 (T : ℝ) (X
      i))
    have hr : Measurable (reverseIntervalPath 0 (T : ℝ)) := by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro u
      exact ContinuousMap.measurable_eval _
    exact hr.comp (measurable_pi_apply i)
  apply isTightMeasureSet_of_bridgeHalfPaths T
  · simpa only [Set.image_image, Function.comp_def, bridgeHalfPaths] using h
  · -- Reversal leaves each equal-endpoint law unchanged, so its prefix law agrees.
    have heq : (fun x : {x : Fin n → ℝ // StrictMono x} =>
        (orderedBrownianBridgeKernel T hT x.val x).map (fun X => (bridgeHalfPaths T X).2)) =
        (fun x => (orderedBrownianBridgeKernel T hT x.val x).map P) := by
      funext x
      change (orderedBrownianBridgeKernel T hT x.val x).map (P ∘ R) = _
      rw [← Measure.map_map hP hR,
          map_orderedBrownianBridgeKernel_reverse T hT x.val x.val x.property x.property]
    simpa only [Set.image_image, Function.comp_def, heq] using h

end PathLaws.DL
