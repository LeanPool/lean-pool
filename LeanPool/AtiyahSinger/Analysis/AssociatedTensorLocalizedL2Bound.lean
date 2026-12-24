/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorChartCutoff
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorLocalFiberSobolev
public import LeanPool.AtiyahSinger.Analysis.AtlasSmoothChartSobolevLocalization
public import LeanPool.AtiyahSinger.Analysis.NativeAtlasSobolev
public import LeanPool.AtiyahSinger.Analysis.SmoothSectionFamilyL2Coordinates
public import LeanPool.AtiyahSinger.Geometry.AtlasPresentationChartCutoff
public import LeanPool.AtiyahSinger.Analysis.EquivariantAtlasOperator
public import LeanPool.AtiyahSinger.Analysis.HermitianMetricL2Realization
public import LeanPool.AtiyahSinger.Analysis.SmoothSectionSobolevFamily

import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Global norm control of the original compact whole-fiber families

Public module ID: M0184.

The specified base cutoff and original whole-sphere coordinates give native
fiber families bounded by the original associated finite-atlas Sobolev-zero
norm. The proof uses the original sphere partition, exact product chart values,
volume-preserving coordinate concatenation and Fubini. The sphere metric is
retained through its actual Sobolev-zero equivalence. No separated expansion or
replacement global norm is used.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct SchwartzMap

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  continuousSMul_orthogonalSphere lieGroup_orthogonalGroup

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
  [T2Space B]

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

variable [T2Space
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

private theorem norm_tensorRow_schwartz_le
    {n m a b : ℕ}
    [Measure.HasTemperateGrowth
      ((volume : Measure (Fin n → ℝ)).prod (volume : Measure (EuclideanSpace ℝ (Fin m))))]
    (q : ((Fin n → ℝ) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + m)))
    (hq : MeasurePreserving q ((volume : Measure (Fin n → ℝ)).prod volume) volume)
    (i : Fin a) (w : 𝓢(EuclideanSpace ℝ (Fin (n + m)), EuclideanSpace ℂ (Fin (a * b))))
    (c B : ℝ) (h : ‖schwartzSobolevCoordinate 0 w‖ ≤ c * B) :
    ‖(SchwartzMap.postcompCLM (tensorRowProjection i)
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ q w)).toLp 2
        ((volume : Measure (Fin n → ℝ)).prod volume)‖ ≤
      ‖tensorRowProjection (b := b) i‖ * c * B := by
  let row := tensorRowProjection (b := b) i
  have hcoord := (congrArg norm (schwartzSobolevCoordinate_zero w)).symm.trans_le h
  exact (schwartz_norm_toLp_postcomp_measurePreserving q hq row w 2).trans
    ((mul_le_mul_of_nonneg_left hcoord (norm_nonneg row)).trans_eq (mul_assoc _ _ _).symm)

private theorem norm_compLp_le_of_coordinate_bounds
    {M U V I J : Type*} [MeasurableSpace M] {μ : Measure M}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [Fintype I] [Fintype J] (e : U →L[ℂ] V) {f : M → U} {g : M → V}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (h : ∀ x, e (f x) = g x)
    (row : I) (coordinateNorm : J → ℝ) (weight : I → J → ℝ) (B : ℝ)
    (hweight : ∀ i j, 0 ≤ weight i j) (hB : 0 ≤ B) (hc : ∀ j, 0 ≤ coordinateNorm j)
    (hsq : ‖hf.toLp f‖ ^ 2 = ∑ j, coordinateNorm j ^ 2)
    (hb : ∀ j, coordinateNorm j ≤ weight row j * B) :
    ‖hg.toLp g‖ ≤ ‖e‖ * (∑ i, ∑ j, weight i j) * B := by
  have hsum := le_sum_of_sq_eq_sum_sq ‖hf.toLp f‖ coordinateNorm (norm_nonneg _) hc hsq
  have hrow : (∑ j, weight row j) ≤ ∑ i, ∑ j, weight i j :=
    Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ hweight i j))
      (Finset.mem_univ row)
  have hnorm : ‖hf.toLp f‖ ≤ (∑ i, ∑ j, weight i j) * B := by
    calc
      _ ≤ ∑ j, coordinateNorm j := hsum
      _ ≤ ∑ j, weight row j * B := Finset.sum_le_sum (fun j _ ↦ hb j)
      _ = (∑ j, weight row j) * B := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hrow hB
  calc
    ‖hg.toLp g‖ = ‖e.compLp (hf.toLp f)‖ :=
      congrArg norm (toLp_eq_compLp_of_pointwise e hf hg h)
    _ ≤ ‖e‖ * ‖hf.toLp f‖ := e.norm_compLp_le _
    _ ≤ _ := (mul_le_mul_of_nonneg_left hnorm (norm_nonneg e)).trans_eq (mul_assoc _ _ _).symm

-- Normalize the compact fiber families in the original global H⁰ norm.
/-- A uniform H⁰ bound for the actual localized whole-fiber family. -/
def HasAssociatedSphereTensorLocalizedFiberL2Bound
    (b : B) {c : OpenPartialHomeomorph B X}
    (input : BundleChartCutoff (r := a) E c)
    (L : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν] : Prop :=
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
    let := isManifold_linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hA
    ∀ G₀ : AtlasBundlePresentation AT,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w : AT.smoothSections,
        ∃ u : Xp → Fin a → smoothSections (n := r) (r := F.rank) F.Fiber,
          (∀ (z : Xp) (i : Fin a), u z i = nativeSmoothSectionLinearEquiv F.Fiber
            ((input.cutoff ((EuclideanSpace.equiv (Fin n) ℝ).symm z) : ℂ) •
              associatedSphereTensorLocalFiberCoordinates S E A b input.frame
                input.frame_mem_atlas i
                (fun p ↦ associatedSphereTensorFiberRestriction (a := a) S E A σ hA p w)
                (c.symm ((EuclideanSpace.equiv (Fin n) ℝ).symm z)))) ∧
          (∀ (s : ℝ) (i : Fin a),
            MemLp (fun z ↦ L.smoothToSobolev s (u z i)) 2 (volume : Measure Xp)) ∧
          ∃ hu : ∀ i : Fin a,
              MemLp (fun z ↦ k.smoothToL2 ν (u z i)) 2 (volume : Measure Xp),
            ∀ i : Fin a, ‖(hu i).toLp (fun z ↦ k.smoothToL2 ν (u z i))‖ ≤
              C * ‖G₀.smoothToSobolev 0 w‖

private structure LocalizedSchwartzRows {Source Index : Type*} {n m a b : ℕ}
    (value : Source → Fin a → Index → (Fin n → ℝ) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℂ (Fin b)) (rowWeight : Fin a → ℝ) (sourceNorm : Source → ℝ) where
  map : Source → Fin a → Index →
    𝓢((Fin n → ℝ) × EuclideanSpace ℝ (Fin m), EuclideanSpace ℂ (Fin b))
  multiplier : Index → ℝ
  nonnegative : ∀ j, 0 ≤ multiplier j
  value_eq : ∀ w i j x y, map w i j (x, y) = value w i j x y
  estimate :
    let : Measure.IsAddHaarMeasure
        ((volume : Measure (Fin n → ℝ)).prod (volume : Measure (EuclideanSpace ℝ (Fin m)))) :=
      Measure.prod.instIsAddHaarMeasure _ _
    ∀ w i j, ‖(map w i j).toLp 2 ((volume : Measure (Fin n → ℝ)).prod volume)‖ ≤
      rowWeight i * multiplier j * sourceNorm w

omit [T2Space B] [SecondCountableTopology (AssociatedBundle (↥G) P Y)] in
private theorem exists_associatedSphereTensorLocalizedRows
    (b : B) {c : OpenPartialHomeomorph B X}
    (input : BundleChartCutoff (r := a) E c) (hc : c ∈ atlas X B)
    (hinput : c.symm '' tsupport input.cutoff ⊆ (S.trivialization b).baseSet)
    (L : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber) :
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
    let := isManifold_linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hA
    ∀ G₀ : AtlasBundlePresentation AT,
      let e := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
      let row := tensorRowProjection (a := a) (b := F.rank)
      let Bcut (j : Fin L.size) := associatedSphereTensorChartCutoff S E A σ hA
        b c input hinput (L.chart j) (L.toAtlasBundlePresentation.chartCutoff j)
      Nonempty (LocalizedSchwartzRows
        (fun w i j x y ↦ row i ((Bcut j).localizedFunction w
          (e.symm ((EuclideanSpace.equiv (Fin n) ℝ).symm x, y))))
        (fun i ↦ ‖row i‖) (fun w ↦ ‖G₀.smoothToSobolev 0 w‖)) := by
  classical
  intro _ _ _ _ _ _ _ _ _ AT G₀ e row Bcut
  -- The original sphere partition supplies fixed compatible associated chart maps.
  have localized (j : Fin L.size) :=
    AtlasChartCutoff.exists_localize_sobolev_of_mem_maximalAtlas (Bcut j)
      (associatedSphereProductChart_mem_maximalAtlas S b c hc (L.chart j)
        (L.chart_mem_atlas j)) G₀ 0
  let I (j : Fin L.size) := (localized j).choose
  have hI (j : Fin L.size) := (localized j).choose_spec.1
  let cI (j : Fin L.size) := (localized j).choose_spec.2.choose
  have hcI (j : Fin L.size) : 0 ≤ cI j := (localized j).choose_spec.2.choose_spec.1
  have hbI (j : Fin L.size) := (localized j).choose_spec.2.choose_spec.2
  let Yc := EuclideanSpace ℝ (Fin r)
  let W := EuclideanSpace ℂ (Fin F.rank)
  let q := euclideanProductCoordinates n r
  have hq : MeasurePreserving q ((volume : Measure Xp).prod volume) volume :=
    measurePreserving_euclidean_product_coordinates n r
  let : Measure.IsAddHaarMeasure ((volume : Measure Xp).prod (volume : Measure Yc)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let f (w : AT.smoothSections) (i : Fin a) (j : Fin L.size) : 𝓢(Xp × Yc, W) :=
    euclideanProductSchwartzRow (n := n) (r := r) (b := F.rank) i (I j w)
  have hnorm (w : AT.smoothSections) (i : Fin a) (j : Fin L.size) :
      ‖(f w i j).toLp 2 ((volume : Measure Xp).prod volume)‖ ≤
        ‖row i‖ * cI j * ‖G₀.smoothToSobolev 0 w‖ :=
    norm_tensorRow_schwartz_le q hq i (I j w) (cI j) ‖G₀.smoothToSobolev 0 w‖ (hbI j w)
  refine ⟨⟨f, cI, hcI, ?_, hnorm⟩⟩
  intro w i j x y
  exact congrArg (row i) (hI j w (e.symm ((EuclideanSpace.equiv (Fin n) ℝ).symm x, y)))

omit [T2Space B] [SecondCountableTopology (AssociatedBundle (↥G) P Y)] in
/-- The actual compact fiber families have a uniform bound in the original global H⁰ norm. -/
theorem exists_associatedSphereTensorLocalizedFiber_l2_bound
    (b : B) {c : OpenPartialHomeomorph B X}
    (input : BundleChartCutoff (r := a) E c) (hc : c ∈ atlas X B)
    (hinput : c.symm '' tsupport input.cutoff ⊆ (S.trivialization b).baseSet)
    (χ : B → ℝ) (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
    (hχsupport : tsupport χ ⊆ (S.trivialization b).baseSet)
    (hχone : ∀ x ∈ c.symm '' tsupport input.cutoff, χ x = 1)
    (L : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν] :
    HasAssociatedSphereTensorLocalizedFiberL2Bound S E F σ hσ b input L k ν := by
  unfold HasAssociatedSphereTensorLocalizedFiberL2Bound
  classical
  -- Use the same localized whole-fiber family and its Sobolev membership.
  have hfamilies := exists_associatedSphereTensorLocalizedFiber_sobolev (a := a)
    S E F σ hσ b input hc hinput χ hχ hχsupport hχone L k ν
  intro _ _ A hA _ _ _ _ _ AT G₀
  let Yc := EuclideanSpace ℝ (Fin r)
  let row := tensorRowProjection (a := a) (b := F.rank)
  let : Measure.IsAddHaarMeasure ((volume : Measure Xp).prod (volume : Measure Yc)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let rows := Classical.choice
    (exists_associatedSphereTensorLocalizedRows S E F σ hσ b input hc hinput L G₀)
  let f := rows.map
  let cI := rows.multiplier
  have hcI := rows.nonnegative
  have hI := rows.value_eq
  have hnorm := rows.estimate
  let eMetric : L.SobolevSpace 0 ≃L[ℂ] k.L2SectionSpace ν :=
    k.sobolevZeroEquivL2 (μ := ν) L
  let C₀ : ℝ := ∑ i : Fin a, ∑ j : Fin L.size, ‖row i‖ * cI j
  have hC₀ : 0 ≤ C₀ :=
    Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg (row i)) (hcI j)
  have hC : 0 ≤ ‖eMetric.toContinuousLinearMap‖ * C₀ :=
    mul_nonneg (norm_nonneg eMetric.toContinuousLinearMap) hC₀
  refine ⟨‖eMetric.toContinuousLinearMap‖ * C₀, hC, ?_⟩
  intro w
  let family := Classical.choice (hfamilies w)
  let u := family.sectionAt
  have hu := family.sectionAt_eq
  have hs := family.sobolev_memLp
  have hm := family.metric_memLp
  have hcoords (i : Fin a) (j : Fin L.size) (x : Xp) (y : Yc) :
      f w i j (x, y) = L.localize j (u x i) y := by
    have hrow := associatedSphereTensorChartCutoff_nativeRow S E F σ hσ b input hinput L
      w j ((EuclideanSpace.equiv (Fin n) ℝ).symm x) i (u x i) (hu x i) y
    exact (hI w i j x y).trans hrow
  refine ⟨u, hu, fun s i ↦ (hs s i).2, hm, ?_⟩
  intro i
  let sobolev (z : Xp) := L.smoothToSobolev 0 (u z i)
  let metric (z : Xp) := k.smoothToL2 ν (u z i)
  have hs₀ : MemLp sobolev 2 (volume : Measure Xp) := (hs 0 i).2
  have hm₀ : MemLp metric 2 (volume : Measure Xp) := hm i
  have hmetric (z : Xp) : eMetric (sobolev z) = metric z :=
    k.sobolevZeroEquivL2_smooth (μ := ν) L (u z i)
  let rowNorm (j : Fin L.size) := ‖(f w i j).toLp 2 ((volume : Measure Xp).prod volume)‖
  have hsq : ‖hs₀.toLp sobolev‖ ^ 2 = ∑ j, rowNorm j ^ 2 :=
    L.norm_sobolevZero_family_sq (fun x ↦ u x i) hs₀ (f w i) (hcoords i)
  let weight (l : Fin a) (j : Fin L.size) : ℝ := ‖row l‖ * cI j
  let B : ℝ := ‖G₀.smoothToSobolev 0 w‖
  let map := eMetric.toContinuousLinearMap
  have hmap (z : Xp) : map (sobolev z) = metric z := hmetric z
  have hweight (l : Fin a) (j : Fin L.size) : 0 ≤ weight l j :=
    mul_nonneg (norm_nonneg (row l)) (hcI j)
  have hB : 0 ≤ B := norm_nonneg _
  have hrowNorm (j : Fin L.size) : 0 ≤ rowNorm j := norm_nonneg _
  have hbound (j : Fin L.size) : rowNorm j ≤ weight i j * B := hnorm w i j
  have estimate := norm_compLp_le_of_coordinate_bounds (M := Xp) (μ := volume)
    (U := L.SobolevSpace 0) (V := k.L2SectionSpace ν)
    map hs₀ hm₀ hmap i rowNorm weight B hweight hB hrowNorm hsq hbound
  exact estimate

end AtiyahSinger
