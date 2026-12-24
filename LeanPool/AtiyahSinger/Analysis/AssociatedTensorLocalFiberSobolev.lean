/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorChartCutoff
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorLocalizedFiber
public import LeanPool.AtiyahSinger.Analysis.EquivariantAtlasOperator
public import LeanPool.AtiyahSinger.Analysis.HermitianMetricL2Realization
public import LeanPool.AtiyahSinger.Analysis.NativeAtlasSobolev
public import LeanPool.AtiyahSinger.Analysis.SmoothSectionFamilyL2Coordinates
public import LeanPool.AtiyahSinger.Analysis.SmoothSectionSobolevFamily

import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Actual compact whole-fiber families in native Sobolev and metric L² spaces

Public module ID: M0179.

The original base cutoff and normalized principal representative give the same
whole-sphere sections as the existing localized-family construction. Retyping
these values into the native sphere bundle preserves all original frame
coordinates. Joint smoothness then gives continuity in each prescribed native
Sobolev norm, while the unchanged compact base support gives L² membership.
The specified native sphere metric has the same property by its actual
Sobolev-zero identification. No sphere cutoff or tensor decomposition is used.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  continuousSMul_orthogonalSphere lieGroup_orthogonalGroup

/-- A single compact family in the prescribed Sobolev and metric L² spaces. -/
structure LocalizedFiberSobolevFamily {Domain Index Section Metric : Type*}
    {Sobolev : ℝ → Type*} [TopologicalSpace Domain] [MeasurableSpace Domain] [Zero Section]
    [NormedAddCommGroup Metric] [∀ s, NormedAddCommGroup (Sobolev s)]
    (measure : Measure Domain) (support : Set Domain) (coordinate : Domain → Index → Section)
    (toSobolev : ∀ s, Section → Sobolev s) (toMetric : Section → Metric) where
  /-- The same whole-fiber section at each localized coordinate. -/
  sectionAt : Domain → Index → Section
  /-- Equality to the unaltered local coordinate formula. -/
  sectionAt_eq : ∀ z i, sectionAt z i = coordinate z i
  /-- The family is zero outside the specified support. -/
  zero_off_support : ∀ z ∉ support, ∀ i, sectionAt z i = 0
  /-- Every Sobolev map gives a continuous L² family. -/
  sobolev_memLp : ∀ s i, Continuous (fun z ↦ toSobolev s (sectionAt z i)) ∧
    MemLp (fun z ↦ toSobolev s (sectionAt z i)) 2 measure
  /-- The same family belongs to the metric L² completion. -/
  metric_memLp : ∀ i, MemLp (fun z ↦ toMetric (sectionAt z i)) 2 measure

variable {n r a : ℕ} {P B : Type*} [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection)
  (E : B → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin a)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a)) E]
  [IsSmoothComplexBundle (n := n) (r := a) E]
  (F : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "Y" => OrthogonalSphere r
local notation "Z" => AssociatedBundle G P Y
local notation "IG" => 𝓘(ℝ, OrthogonalGroupModel r)
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Xp" => Fin n → ℝ

variable
  (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F.Fiber)
  (hσ : σ.IsSmooth (n := r) (r := F.rank) 𝓘(ℝ, OrthogonalGroupModel r))

local notation "D" => AssociatedEquivariantFiber (E := F.Fiber) S.toIsPrincipalBundle σ
local notation "πS" => associatedBundleProjection (F := Y) S.toIsPrincipalBundle
local notation "T" => fun z : Z ↦ E (πS z) ⊗[ℂ] D z

-- Normalize the original whole-fiber cutoff and localized Sobolev L² representatives.
/-- The actual compact whole-fiber input belongs to every native fiber Sobolev L² family. -/
theorem exists_associatedSphereTensorLocalizedFiber_sobolev
    (b : B) {c : OpenPartialHomeomorph B X}
    (input : BundleChartCutoff (r := a) E c) (hc : c ∈ atlas X B)
    (hinput : c.symm '' tsupport input.cutoff ⊆ (S.trivialization b).baseSet)
    (χ : B → ℝ) (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
    (hχsupport : tsupport χ ⊆ (S.trivialization b).baseSet)
    (hχone : ∀ x ∈ c.symm '' tsupport input.cutoff, χ x = 1)
    (L : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν] :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    ∀ w : (associatedSphereTensorBundleAtlas (a := a) S E A σ hA).smoothSections,
      Nonempty (LocalizedFiberSobolevFamily (volume : Measure Xp)
        ((EuclideanSpace.equiv (Fin n) ℝ) '' tsupport input.cutoff)
        (fun (z : Xp) (i : Fin a) ↦ nativeSmoothSectionLinearEquiv F.Fiber
          ((input.cutoff ((EuclideanSpace.equiv (Fin n) ℝ).symm z) : ℂ) •
            associatedSphereTensorLocalFiberCoordinates S E A b input.frame
              input.frame_mem_atlas i
              (fun p ↦ associatedSphereTensorFiberRestriction (a := a) S E A σ hA p w)
              (c.symm ((EuclideanSpace.equiv (Fin n) ℝ).symm z))))
        (fun s ↦ L.smoothToSobolev s) (k.smoothToL2 ν)) := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
  let hA := σ.isSmoothAtlas_native IG hσ
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let := associatedSphereChartedSpace S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  dsimp only
  intro w
  let family := exists_associatedSphereTensorLocalizedFiberFamily (a := a)
    S E A σ hA b input hc hinput χ hχ hχsupport hχone w
  let v := family.choose
  have hvalue := family.choose_spec.1
  have hsmooth := family.choose_spec.2.1
  have hsupport := family.choose_spec.2.2.1
  let eF := nativeSmoothSectionLinearEquiv (n := r) (r := F.rank) F.Fiber
  let u (z : Xp) (i : Fin a) := eF (v z i)
  have hzero (z : Xp)
      (hz : z ∉ (EuclideanSpace.equiv (Fin n) ℝ) '' tsupport input.cutoff) (i : Fin a) :
      u z i = 0 := by
    exact (congrArg eF (hsupport z hz i)).trans (map_zero eF)
  -- Native frame coordinates are recovered by the exact inverse finite-coordinate equivalence.
  have hnative (i : Fin a) (j : Fin L.size) :
      ContMDiffOn ((𝓘(ℝ, Xp)).prod (𝓡 r)) 𝓘(ℝ, EuclideanSpace ℂ (Fin F.rank)) ∞
        (fun p : Xp × Y ↦ (L.frame j ⟨p.2, (u p.1 i).val p.2⟩).2)
        (Set.univ ×ˢ (L.frame j).baseSet) := by
    let e := EuclideanSpace.equiv (Fin F.rank) ℂ
    have h := hsmooth i ⟨L.frame j, L.frame_mem_atlas j⟩
    have hc := (e.symm.toContinuousLinearMap.restrictScalars ℝ).contMDiff.comp_contMDiffOn h
    apply hc.congr
    intro p hp
    change e.symm (e (L.frame j ⟨p.2, (v p.1 i).val p.2⟩).2) = _
    exact e.symm_apply_apply _
  have hcont (s : ℝ) (i : Fin a) : Continuous (fun z ↦ L.smoothToSobolev s (u z i)) :=
    SmoothBundlePresentation.continuous_sobolev_family 𝓘(ℝ, Xp) L
      (fun z ↦ u z i) (hnative i) s
  let K := (EuclideanSpace.equiv (Fin n) ℝ) '' tsupport input.cutoff
  have hK : IsCompact K := input.compact_support.image (EuclideanSpace.equiv (Fin n) ℝ).continuous
  have hsupported (i : Fin a) : HasCompactSupport (fun z ↦ u z i) := by
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal ?_ hK.isClosed
    intro z hz
    exact not_not.mp (fun hn ↦ hz (hzero z hn i))
  have hcompact (s : ℝ) (i : Fin a) :
      HasCompactSupport (fun z ↦ L.smoothToSobolev s (u z i)) :=
    (hsupported i).comp_left (g := L.smoothToSobolev s) (map_zero _)
  refine ⟨⟨u, fun z i ↦ congrArg eF (hvalue z i), hzero,
    fun s i ↦ ⟨hcont s i, (hcont s i).memLp_of_hasCompactSupport (hcompact s i)⟩, ?_⟩⟩
  intro i
  -- The same sphere metric identifies Sobolev zero with its actual integral L² completion.
  let e := k.sobolevZeroEquivL2 (μ := ν) L
  have hmetric : (fun z ↦ k.smoothToL2 ν (u z i)) =
      fun z ↦ e (L.smoothToSobolev 0 (u z i)) := by
    funext z
    exact (k.sobolevZeroEquivL2_smooth L (u z i)).symm
  rw [hmetric]
  exact (e.continuous.comp (hcont 0 i)).memLp_of_hasCompactSupport
    ((hcompact 0 i).comp_left (g := e) (map_zero e))

/-- The product-chart cutoff computes the native fiber section in the same sphere frame. -/
theorem associatedSphereTensorChartCutoff_nativeCoordinates
    (b : B) {c : OpenPartialHomeomorph B X}
    (input : BundleChartCutoff (r := a) E c)
    (hinput : c.symm '' tsupport input.cutoff ⊆ (S.trivialization b).baseSet)
    (L : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    ∀ (w : (associatedSphereTensorBundleAtlas (a := a) S E A σ hA).smoothSections)
      (j : Fin L.size) (x : X) (i : Fin a) (u : smoothSections F.Fiber),
      u = nativeSmoothSectionLinearEquiv F.Fiber
        ((input.cutoff x : ℂ) • associatedSphereTensorLocalFiberCoordinates S E A b input.frame
          input.frame_mem_atlas i
          (fun p ↦ associatedSphereTensorFiberRestriction (a := a) S E A σ hA p w) (c.symm x)) →
      ∀ (y : EuclideanSpace ℝ (Fin r)) (l : Fin F.rank),
        (associatedSphereTensorChartCutoff S E A σ hA b c input hinput (L.chart j)
          (L.toAtlasBundlePresentation.chartCutoff j)).localizedFunction w
          (EuclideanSpace.finAddEquivProd.symm (x, y)) (finProdFinEquiv (i, l)) =
            L.localize j u y l := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let := associatedSphereChartedSpace S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  intro A hA w j x i u hu y l
  let v := (input.cutoff x : ℂ) • associatedSphereTensorLocalFiberCoordinates S E A b input.frame
    input.frame_mem_atlas i
    (fun p ↦ associatedSphereTensorFiberRestriction (a := a) S E A σ hA p w) (c.symm x)
  have h := associatedSphereTensorChartCutoff_localizedFunction (a := a)
    S E A σ hA b c input hinput (L.chart j) (L.chart_mem_atlas j)
    (L.toAtlasBundlePresentation.chartCutoff j) w x y i l
  have hl := L.chartCutoff_localize_toAtlasBundlePresentation j v y
  exact h.trans ((congrArg (fun w : EuclideanSpace ℂ (Fin F.rank) ↦ w l) hl).trans
    (congrArg (fun w ↦ L.localize j w y l) hu.symm))


/-- One full coefficient row gives the native fiber localization in the same chart. -/
theorem associatedSphereTensorChartCutoff_nativeRow
    (b : B) {c : OpenPartialHomeomorph B X}
    (input : BundleChartCutoff (r := a) E c)
    (hinput : c.symm '' tsupport input.cutoff ⊆ (S.trivialization b).baseSet)
    (L : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    ∀ (w : (associatedSphereTensorBundleAtlas (a := a) S E A σ hA).smoothSections)
      (j : Fin L.size) (x : X) (i : Fin a) (u : smoothSections F.Fiber),
      u = nativeSmoothSectionLinearEquiv F.Fiber
        ((input.cutoff x : ℂ) • associatedSphereTensorLocalFiberCoordinates S E A b input.frame
          input.frame_mem_atlas i
          (fun p ↦ associatedSphereTensorFiberRestriction (a := a) S E A σ hA p w) (c.symm x)) →
      ∀ y : EuclideanSpace ℝ (Fin r),
        tensorRowProjection (a := a) (b := F.rank) i
          ((associatedSphereTensorChartCutoff S E A σ hA b c input hinput (L.chart j)
            (L.toAtlasBundlePresentation.chartCutoff j)).localizedFunction w
            (EuclideanSpace.finAddEquivProd.symm (x, y))) = L.localize j u y := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let := associatedSphereChartedSpace S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  intro A hA w j x i u hu y
  exact tensorRowProjection_eq_of_entries i _ _
    (associatedSphereTensorChartCutoff_nativeCoordinates S E F σ hσ
      b input hinput L w j x i u hu y)

end AtiyahSinger
