/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AtlasSupportedSobolevReconstruction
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
# Return bounds for the actual supported associated tensor section

Public module ID: M0193.

The original base cutoff equals one on the support of the section. The original
sphere partition then reconstructs that same section through compatible product
charts. Finite row reassembly, exact Fubini coordinates, and the inverse of the
specified sphere metric equivalence give a uniform local-to-global H⁰ bound.

The section itself, its whole-fiber coordinate family, and its original support
are retained. The result is a bounded return estimate and makes no compactness
claim for an identity operator tensored with a fiber smoothing operator.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct SchwartzMap

private theorem mul_sum_le_of_uniform_bound (m : ℕ) (f : Fin m → ℝ) (c₁ c₂ c₃ c₄ : ℝ)
    (hc₄ : 0 ≤ c₄) (hf : ∀ j : Fin m, f j ≤ c₁ * c₂ * c₃) :
    c₄ * (∑ j : Fin m, f j) ≤ c₄ * (m * c₁ * c₂) * c₃ := by
  have hsum : (∑ j : Fin m, f j) ≤ ∑ _j : Fin m, c₁ * c₂ * c₃ :=
    Finset.sum_le_sum (fun j _ ↦ hf j)
  have hbound := mul_le_mul_of_nonneg_left hsum hc₄
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_assoc] using hbound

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

-- Normalize the same supported global section and its original whole-fiber norms.
private theorem norm_le_sum_l2_rows
    {M U V I J : Type*} [MeasurableSpace M] {μ : Measure M}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [Fintype I] [Fintype J] (e : U ≃L[ℂ] V)
    (f : I → M → U) (g : I → M → V) (hf : ∀ i, MemLp (f i) 2 μ)
    (hg : ∀ i, MemLp (g i) 2 μ) (h : ∀ i x, e (f i x) = g i x)
    (rowNorm : I → J → ℝ) (hrow : ∀ i j, 0 ≤ rowNorm i j)
    (hsq : ∀ i, ‖(hf i).toLp (f i)‖ ^ 2 = ∑ j, rowNorm i j ^ 2)
    (weight : I → ℝ) (hweight : ∀ i, 0 ≤ weight i) (j : J) :
    (∑ i, weight i * rowNorm i j) ≤
      (∑ i, weight i) * ‖e.symm.toContinuousLinearMap‖ * ∑ i, ‖(hg i).toLp (g i)‖ := by
  let C := ‖e.symm.toContinuousLinearMap‖
  let total := ∑ i, ‖(hg i).toLp (g i)‖
  have hbound (i : I) : rowNorm i j ≤ C * total := by
    have hcoord := le_of_sq_eq_sum_sq ‖(hf i).toLp (f i)‖ (rowNorm i)
      (norm_nonneg _) (hrow i) (hsq i) j
    have hmetric := toLp_eq_compLp_of_pointwise e.symm.toContinuousLinearMap (hg i) (hf i)
      (fun x ↦ (congrArg e.symm (h i x).symm).trans (e.symm_apply_apply _))
    have hnorm : ‖(hf i).toLp (f i)‖ ≤ C * ‖(hg i).toLp (g i)‖ :=
      (congrArg norm hmetric).trans_le (e.symm.toContinuousLinearMap.norm_compLp_le _)
    have hsingle : ‖(hg i).toLp (g i)‖ ≤ total :=
      Finset.single_le_sum (fun l _ ↦ norm_nonneg ((hg l).toLp (g l))) (Finset.mem_univ i)
    exact hcoord.trans (hnorm.trans (mul_le_mul_of_nonneg_left hsingle (norm_nonneg _)))
  calc
    _ ≤ ∑ i, weight i * (C * total) :=
      Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hbound i) (hweight i))
    _ = _ := (Finset.sum_mul _ _ _).symm.trans (mul_assoc _ _ _).symm

open Classical in
omit [T2Space B] [T2Space Z] [SecondCountableTopology Z] in
private theorem associatedSphereTensorChartCutoff_sum_on_plateau
    (b : B) {c : OpenPartialHomeomorph B X}
    (input : BundleChartCutoff (r := a) E c)
    (hinput : c.symm '' tsupport input.cutoff ⊆ (S.trivialization b).baseSet)
    (L : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (z : Z) (x : X) (hx : input.cutoff x = 1) (hxz : c.symm x = πS z) :
    let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let := modelTopology (EuclideanSpace ℂ (Fin a)) E
    let : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    let := associatedSphereChartedSpace S
    let e := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
    let := linearModelChartedSpace e.symm Z
    let := isManifold_linearModelChartedSpace e.symm Z
    let K (j : Fin L.size) := L.toAtlasBundlePresentation.chartCutoff j
    let CP (j : Fin L.size) := associatedSphereProductChart S b c (L.chart j)
    let Bcut (j : Fin L.size) :=
      associatedSphereTensorChartCutoff S E A σ hA b c input hinput (L.chart j) (K j)
    (∑ j, if z ∈ (CP j).source then (Bcut j).cutoff (CP j z) else 0) = 1 := by
  classical
  intro _ _ A hA _ _ _ e _ _ K CP Bcut
  change input.cutoff x = 1 at hx
  have hxt : x ∈ tsupport input.cutoff := by
    apply subset_tsupport
    change input.cutoff x ≠ 0
    rw [hx]
    exact one_ne_zero
  have hxc : x ∈ c.target := (input.support_subset hxt).1
  have hbase : πS z ∈ (S.trivialization b).baseSet := hinput ⟨x, hxt, hxz⟩
  let t := associatedSphereTrivialization S b
  have htbase : t.baseSet = (S.trivialization b).baseSet :=
    (exists_associatedBundleTrivialization S.toIsPrincipalBundle
      (S.trivialization b) (S.equivariant b)).choose_spec.1
  have hzt : z ∈ t.source := t.mem_source.mpr (htbase.symm ▸ hbase)
  have htproj : (t z).1 = c.symm x := (t.proj_toFun z hzt).trans hxz.symm
  have hweight (j : Fin L.size) :
      (if z ∈ (CP j).source then (Bcut j).cutoff (CP j z) else 0) =
        L.cutoff j (t z).2 := by
    have hsource : z ∈ (CP j).source ↔ (t z).2 ∈ (L.chart j).source := by
      constructor
      · intro h
        exact h.1.2.2
      · intro hy
        refine ⟨⟨hzt, ?_, hy⟩, Set.mem_univ _⟩
        change (t z).1 ∈ c.source
        rw [htproj]
        exact c.map_target hxc
    rw [hsource]
    have hcoord : e (CP j z) = (c (t z).1, L.chart j (t z).2) :=
      e.apply_symm_apply _
    change (if (t z).2 ∈ (L.chart j).source then
      input.cutoff (e (CP j z)).1 * (K j).cutoff (e (CP j z)).2 else 0) = _
    rw [hcoord, htproj, c.right_inv hxc, hx, one_mul]
    exact L.toAtlasBundlePresentation.chartCutoff_pullback j (t z).2
  rw [Finset.sum_congr rfl (fun j _ ↦ hweight j)]
  exact L.sum_cutoff (t z).2

/-- The global H⁰ estimate returned by the original supported whole-fiber families. -/
def HasAssociatedSphereTensorLocalizedFiberSupportedReturnBound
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
        (∀ z, w.val z ≠ 0 → πS z ∈ c.symm '' {x | input.cutoff x = 1}) →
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
            ‖G₀.smoothToSobolev 0 w‖ ≤
              C * ∑ i : Fin a, ‖(hu i).toLp (fun z ↦ k.smoothToL2 ν (u z i))‖

omit [T2Space B] [SecondCountableTopology (AssociatedBundle (↥G) P Y)] in
/-- Original whole-fiber norms control the same global section supported in a base plateau. -/
theorem exists_associatedSphereTensorLocalizedFiber_return_bound
    (b : B) {c : OpenPartialHomeomorph B X}
    (input : BundleChartCutoff (r := a) E c) (hc : c ∈ atlas X B)
    (hinput : c.symm '' tsupport input.cutoff ⊆ (S.trivialization b).baseSet)
    (χ : B → ℝ) (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
    (hχsupport : tsupport χ ⊆ (S.trivialization b).baseSet)
    (hχone : ∀ x ∈ c.symm '' tsupport input.cutoff, χ x = 1)
    (L : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν] :
    HasAssociatedSphereTensorLocalizedFiberSupportedReturnBound S E F σ hσ b input L k ν := by
  unfold HasAssociatedSphereTensorLocalizedFiberSupportedReturnBound
  classical
  -- Use the same localized whole-fiber family and its Sobolev membership.
  have hfamilies := exists_associatedSphereTensorLocalizedFiber_sobolev (a := a)
    S E F σ hσ b input hc hinput χ hχ hχsupport hχone L k ν
  intro _ _ A hA _ _ _ _ _ AT G₀
  let e := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  let Yc := EuclideanSpace ℝ (Fin r)
  let XY := EuclideanSpace ℝ (Fin (n + r))
  let V := EuclideanSpace ℂ (Fin (a * F.rank))
  let W := EuclideanSpace ℂ (Fin F.rank)
  let K (j : Fin L.size) := L.toAtlasBundlePresentation.chartCutoff j
  let Bcut (j : Fin L.size) :=
    associatedSphereTensorChartCutoff S E A σ hA b c input hinput (L.chart j) (K j)
  -- Keep the original sphere partition and all its compatible associated product charts.
  let CP (j : Fin L.size) := associatedSphereProductChart S b c (L.chart j)
  have hCP (j : Fin L.size) : CP j ∈ IsManifold.maximalAtlas (𝓡 (n + r)) ∞ Z :=
    associatedSphereProductChart_mem_maximalAtlas S b c hc (L.chart j) (L.chart_mem_atlas j)
  have localized (j : Fin L.size) :=
    AtlasChartCutoff.exists_localize_sobolev_of_mem_maximalAtlas (Bcut j)
      (hCP j) G₀ 0
  let I (j : Fin L.size) := (localized j).choose
  have hI (j : Fin L.size) := (localized j).choose_spec.1
  let reconstruction := Classical.choice
    (exists_sobolev_bound_of_supported_partition CP hCP Bcut G₀ 0)
  let Creverse := reconstruction.multiplier
  have hCreverse := reconstruction.nonnegative
  have hreverse := reconstruction.estimate
  let row := tensorRowProjection (a := a) (b := F.rank)
  let q := euclideanProductCoordinates n r
  have hq : MeasurePreserving q ((volume : Measure Xp).prod volume) volume :=
    measurePreserving_euclidean_product_coordinates n r
  let : Measure.IsAddHaarMeasure ((volume : Measure Xp).prod (volume : Measure Yc)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let f (w : AT.smoothSections) (i : Fin a) (j : Fin L.size) : 𝓢(Xp × Yc, W) :=
    euclideanProductSchwartzRow (n := n) (r := r) (b := F.rank) i (I j w)
  let col := tensorRowInclusion (a := a) (b := F.rank)
  let eMetric : L.SobolevSpace 0 ≃L[ℂ] k.L2SectionSpace ν :=
    k.sobolevZeroEquivL2 (μ := ν) L
  let Ccol : ℝ := ∑ i : Fin a, ‖col i‖
  have hCcol : 0 ≤ Ccol := Finset.sum_nonneg fun i _ ↦ norm_nonneg (col i)
  let Cmetric := ‖eMetric.symm.toContinuousLinearMap‖
  refine ⟨Creverse * (L.size * Ccol * Cmetric),
    mul_nonneg hCreverse (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCcol)
      (norm_nonneg _)), ?_⟩
  intro w hw
  let family := Classical.choice (hfamilies w)
  let u := family.sectionAt
  have hu := family.sectionAt_eq
  have hs := family.sobolev_memLp
  have hm := family.metric_memLp
  have hcoords (i : Fin a) (j : Fin L.size) (x : Xp) (y : Yc) :
      f w i j (x, y) = L.localize j (u x i) y := by
    let p := e.symm ((EuclideanSpace.equiv (Fin n) ℝ).symm x, y)
    have hrow := associatedSphereTensorChartCutoff_nativeRow S E F σ hσ b input hinput L
      w j ((EuclideanSpace.equiv (Fin n) ℝ).symm x) i (u x i) (hu x i) y
    exact (congrArg (row i) (hI j w p)).trans hrow
  have hpartition (z : Z) (hz : w.val z ≠ 0) :
      (∑ j, if z ∈ (CP j).source then (Bcut j).cutoff (CP j z) else 0) = 1 := by
    let plateau := hw z hz
    exact associatedSphereTensorChartCutoff_sum_on_plateau S E F σ hσ b input hinput L
      z plateau.choose plateau.choose_spec.1 plateau.choose_spec.2
  have hreverseBound := hreverse w (fun j ↦ I j w) (hI · w) hpartition
  have hcoordinatesNorm := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun j _ ↦ congrArg norm (schwartzSobolevCoordinate_zero (I j w)))
  have hglobal := hreverseBound.trans_eq (congrArg (Creverse * ·) hcoordinatesNorm)
  let sobolev (i : Fin a) (z : Xp) := L.smoothToSobolev 0 (u z i)
  let metric (i : Fin a) (z : Xp) := k.smoothToL2 ν (u z i)
  have hs₀ (i : Fin a) : MemLp (sobolev i) 2 (volume : Measure Xp) := (hs 0 i).2
  have hmetric (i : Fin a) (z : Xp) : eMetric (sobolev i z) = metric i z :=
    k.sobolevZeroEquivL2_smooth (μ := ν) L (u z i)
  let rowNorm (i : Fin a) (j : Fin L.size) := ‖(f w i j).toLp 2 ((volume : Measure Xp).prod volume)‖
  have hsq (i : Fin a) : ‖(hs₀ i).toLp (sobolev i)‖ ^ 2 = ∑ j, rowNorm i j ^ 2 :=
    L.norm_sobolevZero_family_sq (fun x ↦ u x i) (hs₀ i) (f w i) (hcoords i)
  let total : ℝ := ∑ i : Fin a, ‖(hm i).toLp (metric i)‖
  have hterm (j : Fin L.size) : ‖(I j w).toLp 2‖ ≤ Ccol * Cmetric * total := by
    have hrows : (∑ i : Fin a, ‖col i‖ * rowNorm i j) ≤ Ccol * Cmetric * total :=
      @norm_le_sum_l2_rows Xp (L.SobolevSpace 0) (k.L2SectionSpace ν) (Fin a) (Fin L.size)
        _ volume _ _ _ _ _ _ eMetric sobolev metric hs₀ hm hmetric
        rowNorm (fun _ _ ↦ norm_nonneg _) hsq (fun i ↦ ‖col i‖) (fun i ↦ norm_nonneg (col i)) j
    have hdecomposition : ‖(I j w).toLp 2‖ ≤ ∑ i : Fin a, ‖col i‖ * rowNorm i j :=
      schwartz_norm_toLp_tensorRows q hq (I j w)
    exact hdecomposition.trans hrows
  refine ⟨u, hu, fun s i ↦ (hs s i).2, hm, ?_⟩
  exact hglobal.trans (mul_sum_le_of_uniform_bound L.size
    (fun j ↦ ‖(I j w).toLp 2 (volume : Measure XY)‖)
    Ccol Cmetric total Creverse hCreverse hterm)

end AtiyahSinger
