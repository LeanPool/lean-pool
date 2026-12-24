/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelParameterSpec
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereSelectedCutoffIndex
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelWitness

/-!
# The intrinsic twisted-product index equals the selected cutoff index

Public module ID: M0121.

For positive base and sphere dimensions, the intrinsic index of the original
twisted product is the index of the designated cutoff. The proof applies the
geometric index certificate at the same parameter used for the kernel comparison.
-/

@[expose] public noncomputable section


namespace AtiyahSinger

section SelectedEqualities

open Bundle ComplexBundle Filter MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct ComplexConjugate Topology

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  associatedVectorFiberAddCommGroup associatedVectorFiberModule associatedVectorTotalTopology
  tensorTopology sumTopology continuousSMul_orthogonalSphere
  continuousSMul_orthogonalSphereCotangent lieGroup_orthogonalGroup
  t2Space_cotangent locallyCompactSpace_cotangent

variable {n r : ℕ} {P B : Type*}
  [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [CompactSpace B] [T2Space B] [SecondCountableTopology B]
  [MeasurableSpace B] [BorelSpace B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection)
  (μ : Measure B) [IsSmoothPositiveMeasure (n := n) μ]

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "IG" => 𝓘(ℝ, OrthogonalGroupModel r)
local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "Er" => EuclideanSpace ℝ (Fin r)
local notation "Enr" => EuclideanSpace ℝ (Fin (n + r))
local notation "Y" => OrthogonalSphere r
local notation "Z" => AssociatedBundle G P Y
local notation "πS" => associatedBundleProjection («F» := Y) S.toIsPrincipalBundle

variable (hn : 0 < n) (hr : 0 < r)
  (u : CompactSupportKZero (CotangentTotalSpace (n := n) (M := B)))
  (v : EquivariantSupportTripleKZero (Matrix.orthogonalGroup (Fin r) ℝ)
    (CotangentTotalSpace (n := r) (M := OrthogonalSphere r)))

/-- First equality: the original intrinsic index is that of the designated cutoff. -/
theorem associatedSphere_intrinsicIndex_eq_cutoffIndex :
    associatedSphereAnalyticIndex S (associatedSphereTwistedProduct S u v) =
      associatedSphereSelectedCutoffIndex S μ hn hr u v := by
  let : ChartedSpace (En × Er) Z := associatedSphereChartedSpace S
  let : IsManifold 𝓘(ℝ, En × Er) ∞ Z := associatedSphereIsManifold S
  let : CompactSpace Z := ⟨by
    have hcontrol : associatedControl G P Y Set.univ = Set.univ := by
      apply Set.eq_univ_of_forall
      intro z
      induction z using Quotient.inductionOn with
      | «h» w => exact ⟨w, ⟨Set.mem_univ w.1, Set.mem_univ w.2⟩, rfl⟩
    rw [← hcontrol]
    exact isCompact_associatedControl (S).toIsPrincipalBundle Set.univ isCompact_univ
      (fun _ _ ↦ Iff.rfl)⟩
  let : T2Space Z := associatedBundle_t2Space («Y» := Y) (S).toIsPrincipalBundle
  let : SecondCountableTopology Z :=
    ChartedSpace.secondCountable_of_sigmaCompact (En × Er) Z
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  let s := associatedSpherePositiveSeed S μ hn hr u v
  let g := associatedSphereGreenSelection s
  let sums := associatedSphereNativeSums s g
  let coordinates := associatedSphereCoordinateWitness s g sums
  let kernel := associatedSphereKernelWitness s g sums
  let E := s.baseSource
  let E' := s.baseTarget
  let F := s.fiberSource
  let F' := s.fiberTarget
  let σ := s.fiberAction
  let σ' := s.fiberTargetAction
  let ν := s.fiberMeasure
  let : IsSmoothPositiveMeasure (n := r) ν :=
    (s).fiberMeasure_smooth
  let : IsFiniteMeasure ν := isFiniteMeasure_of_smoothPositiveMeasure (n :=
    r) ν
  let : TopologicalSpace (TotalSpace Unit (E).Fiber) :=
    modelTopology (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber
  let : TopologicalSpace (TotalSpace Unit (E').Fiber) :=
    modelTopology (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber
  let : TopologicalSpace (TotalSpace Unit (F).Fiber) :=
    modelTopology (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber
  let : TopologicalSpace (TotalSpace Unit (F').Fiber) :=
    modelTopology (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber
  let : IsFiniteRank (E).Fiber :=
    isFiniteRank_model (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber
  let : IsFiniteRank (E').Fiber :=
    isFiniteRank_model (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber
  let : IsFiniteRank (F).Fiber :=
    isFiniteRank_model (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber
  let : IsFiniteRank (F').Fiber :=
    isFiniteRank_model (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber
  let : ∀ x : B, FiniteDimensional ℂ ((E).Fiber x) :=
    fun x ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber x
  let : ∀ x : B, FiniteDimensional ℂ ((E').Fiber x) :=
    fun x ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber x
  let : ∀ x : Y, FiniteDimensional ℂ ((F).Fiber x) :=
    fun x ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber x
  let : ∀ x : Y, FiniteDimensional ℂ ((F').Fiber x) :=
    fun x ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber x
  let D := AssociatedEquivariantFiber S.toIsPrincipalBundle σ
  let D' := AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
  let : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E.Fiber (πS z) ⊗[ℂ] D z)) :=
    pullbackTensorTotalTopology πS (E).Fiber D
  let : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E'.Fiber (πS z) ⊗[ℂ] D z)) :=
    pullbackTensorTotalTopology πS (E').Fiber D
  let : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E.Fiber (πS z) ⊗[ℂ] D' z)) :=
    pullbackTensorTotalTopology πS (E).Fiber D'
  let : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E'.Fiber (πS z) ⊗[ℂ] D' z)) :=
    pullbackTensorTotalTopology πS (E').Fiber D'
  let : IsFiniteMeasure μ :=
    isFiniteMeasure_of_smoothPositiveMeasure (n := n) μ
  let η := associatedProductMeasure S.toIsPrincipalBundle μ ν s.fiberMeasure_invariant
  let : ChartedSpace (En × Er) Z := associatedSphereChartedSpace S
  let : IsManifold 𝓘(ℝ, En × Er) ∞ Z := associatedSphereIsManifold S
  let : ChartedSpace Enr Z :=
    linearModelChartedSpace (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n :=
      n) (m := r)).symm Z
  let : IsManifold (𝓡 (n + r)) ∞ Z :=
    isManifold_linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m :=
        r)).symm Z
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν
      (s).fiberMeasure_invariant
  let N₀₀ := g.native₀₀
  let N₁₀ := g.native₁₀
  let N₀₁ := g.native₀₁
  let N₁₁ := g.native₁₁
  let Nplus := sums.nativePlus
  let Nminus := sums.nativeMinus
  let : TopologicalSpace (TotalSpace Unit (N₀₀).Fiber) :=
    modelTopology (EuclideanSpace ℂ (Fin (N₀₀).rank)) (N₀₀).Fiber
  let : TopologicalSpace (TotalSpace Unit (N₁₀).Fiber) :=
    modelTopology (EuclideanSpace ℂ (Fin (N₁₀).rank)) (N₁₀).Fiber
  let : TopologicalSpace (TotalSpace Unit (N₀₁).Fiber) :=
    modelTopology (EuclideanSpace ℂ (Fin (N₀₁).rank)) (N₀₁).Fiber
  let : TopologicalSpace (TotalSpace Unit (N₁₁).Fiber) :=
    modelTopology (EuclideanSpace ℂ (Fin (N₁₁).rank)) (N₁₁).Fiber
  let : ∀ z : Z, FiniteDimensional ℂ ((E).Fiber (πS z)) :=
    fun z ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber (πS z)
  let : ∀ z : Z, FiniteDimensional ℂ ((E').Fiber (πS z)) :=
    fun z ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber (πS z)
  let : IsFiniteRank D := isFiniteRank_associatedEquivariant (S).toIsPrincipalBundle σ
  let : IsFiniteRank D' := isFiniteRank_associatedEquivariant (S).toIsPrincipalBundle σ'
  let : ∀ z : Z, FiniteDimensional ℂ (D z) :=
    fun z ↦ finite_fiber («E» := D) z
  let : ∀ z : Z, FiniteDimensional ℂ (D' z) :=
    fun z ↦ finite_fiber («E» := D') z
  let : TopologicalSpace (TotalSpace Unit (Nplus).Fiber) :=
    modelTopology (EuclideanSpace ℂ (Fin (Nplus).rank)) (Nplus).Fiber
  let : TopologicalSpace (TotalSpace Unit (Nminus).Fiber) :=
    modelTopology (EuclideanSpace ℂ (Fin (Nminus).rank)) (Nminus).Fiber
  let chosenEps := associatedSphereKernelParameter s g sums coordinates kernel
  let KFamily := sums.cutoffFamily
  classical
  change associatedSphereAnalyticIndex S (associatedSphereTwistedProduct S u v) =
    (KFamily chosenEps).toLinearMap.index
  have hε := (associatedSphereKernelParameter_spec s g sums coordinates kernel).1
  -- The same geometric threshold already supplied ellipticity during parameter selection.
  have hAt := (Classical.choose_spec
    ((s).exists_cutoff_intrinsic_index_bound (associatedSphereFiberQuantization s)
      (associatedSphereCutoffMetric S))).2.2
  exact (hAt (sums).nativePlus (sums).nativeMinus
    (((g).nativeIso₀₀.sum (g).nativeIso₁₁).trans (sums).sumPlus)
    (((g).nativeIso₁₀.sum (g).nativeIso₀₁).trans (sums).sumMinus)
    η (sums).cutoffFamily (sums).cutoff_symbol chosenEps hε).2

end SelectedEqualities

end AtiyahSinger
