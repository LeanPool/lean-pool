/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereCoefficientWitness
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelParameter
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelWitness

/-!
# The index of the designated cutoff operator

Public module ID: M0129.

This integer is the linear-map index of the common cutoff operator at the
parameter selected for the original Green kernel comparison.
-/

@[expose] public noncomputable section


namespace AtiyahSinger

section KernelCutoffIndex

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
  {projection : P → B} {S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection}
  {μ : Measure B} [IsSmoothPositiveMeasure (n := n) μ]

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "IG" => 𝓘(ℝ, OrthogonalGroupModel r)
local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "Er" => EuclideanSpace ℝ (Fin r)
local notation "Enr" => EuclideanSpace ℝ (Fin (n + r))
local notation "Y" => OrthogonalSphere r
local notation "Z" => AssociatedBundle G P Y
local notation "πS" => associatedBundleProjection («F» := Y) S.toIsPrincipalBundle

variable
  [MeasurableSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [BorelSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [T2Space (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [CompactSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  {u : CompactSupportKZero (CotangentTotalSpace (n := n) (M := B))}
  {v : EquivariantSupportTripleKZero (Matrix.orthogonalGroup (Fin r) ℝ)
    (CotangentTotalSpace (n := r) (M := OrthogonalSphere r))}
  (s : AssociatedSpherePositiveSeed S μ u v)

variable (g : AssociatedSphereGreenSelection s)
  (sums : AssociatedSphereNativeSums s g)

/-- The intrinsic analytic index of the specified native cutoff operator. -/
def associatedSphereKernelCutoffIndexAt (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}) : ℤ :=
  let E := s.baseSource
  let E' := s.baseTarget
  let F := s.fiberSource
  let F' := s.fiberTarget
  let σ := s.fiberAction
  let σ' := s.fiberTargetAction
  let ν := s.fiberMeasure
  letI : IsSmoothPositiveMeasure (n := r) ν :=
    (s).fiberMeasure_smooth
  letI : IsFiniteMeasure ν := isFiniteMeasure_of_smoothPositiveMeasure (n :=
    r) ν
  letI : TopologicalSpace (TotalSpace Unit (E).Fiber) :=
    modelTopology (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber
  letI : TopologicalSpace (TotalSpace Unit (E').Fiber) :=
    modelTopology (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber
  letI : TopologicalSpace (TotalSpace Unit (F).Fiber) :=
    modelTopology (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber
  letI : TopologicalSpace (TotalSpace Unit (F').Fiber) :=
    modelTopology (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber
  letI : IsFiniteRank (E).Fiber :=
    isFiniteRank_model (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber
  letI : IsFiniteRank (E').Fiber :=
    isFiniteRank_model (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber
  letI : IsFiniteRank (F).Fiber :=
    isFiniteRank_model (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber
  letI : IsFiniteRank (F').Fiber :=
    isFiniteRank_model (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber
  letI : ∀ x : B, FiniteDimensional ℂ ((E).Fiber x) :=
    fun x ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber x
  letI : ∀ x : B, FiniteDimensional ℂ ((E').Fiber x) :=
    fun x ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber x
  letI : ∀ x : Y, FiniteDimensional ℂ ((F).Fiber x) :=
    fun x ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber x
  letI : ∀ x : Y, FiniteDimensional ℂ ((F').Fiber x) :=
    fun x ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber x
  let D := AssociatedEquivariantFiber S.toIsPrincipalBundle σ
  let D' := AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
  letI : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E.Fiber (πS z) ⊗[ℂ] D z)) :=
    pullbackTensorTotalTopology πS (E).Fiber D
  letI : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E'.Fiber (πS z) ⊗[ℂ] D z)) :=
    pullbackTensorTotalTopology πS (E').Fiber D
  letI : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E.Fiber (πS z) ⊗[ℂ] D' z)) :=
    pullbackTensorTotalTopology πS (E).Fiber D'
  letI : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E'.Fiber (πS z) ⊗[ℂ] D' z)) :=
    pullbackTensorTotalTopology πS (E').Fiber D'
  letI : IsFiniteMeasure μ :=
    isFiniteMeasure_of_smoothPositiveMeasure (n := n) μ
  let η := associatedProductMeasure S.toIsPrincipalBundle μ ν s.fiberMeasure_invariant
  letI : ChartedSpace (En × Er) Z := associatedSphereChartedSpace S
  letI : IsManifold 𝓘(ℝ, En × Er) ∞ Z := associatedSphereIsManifold S
  letI : ChartedSpace Enr Z :=
    linearModelChartedSpace (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n :=
      n) (m := r)).symm Z
  letI : IsManifold (𝓡 (n + r)) ∞ Z :=
    isManifold_linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m :=
        r)).symm Z
  letI : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν
      (s).fiberMeasure_invariant
  let N₀₀ := g.native₀₀
  let N₁₀ := g.native₁₀
  let N₀₁ := g.native₀₁
  let N₁₁ := g.native₁₁
  let Nplus := sums.nativePlus
  let Nminus := sums.nativeMinus
  letI : TopologicalSpace (TotalSpace Unit (N₀₀).Fiber) :=
    modelTopology (EuclideanSpace ℂ (Fin (N₀₀).rank)) (N₀₀).Fiber
  letI : TopologicalSpace (TotalSpace Unit (N₁₀).Fiber) :=
    modelTopology (EuclideanSpace ℂ (Fin (N₁₀).rank)) (N₁₀).Fiber
  letI : TopologicalSpace (TotalSpace Unit (N₀₁).Fiber) :=
    modelTopology (EuclideanSpace ℂ (Fin (N₀₁).rank)) (N₀₁).Fiber
  letI : TopologicalSpace (TotalSpace Unit (N₁₁).Fiber) :=
    modelTopology (EuclideanSpace ℂ (Fin (N₁₁).rank)) (N₁₁).Fiber
  letI : ∀ z : Z, FiniteDimensional ℂ ((E).Fiber (πS z)) :=
    fun z ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber (πS z)
  letI : ∀ z : Z, FiniteDimensional ℂ ((E').Fiber (πS z)) :=
    fun z ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber (πS z)
  letI : IsFiniteRank D := isFiniteRank_associatedEquivariant (S).toIsPrincipalBundle σ
  letI : IsFiniteRank D' := isFiniteRank_associatedEquivariant (S).toIsPrincipalBundle σ'
  letI : ∀ z : Z, FiniteDimensional ℂ (D z) :=
    fun z ↦ finite_fiber («E» := D) z
  letI : ∀ z : Z, FiniteDimensional ℂ (D' z) :=
    fun z ↦ finite_fiber («E» := D') z
  letI : TopologicalSpace (TotalSpace Unit (Nplus).Fiber) :=
    modelTopology (EuclideanSpace ℂ (Fin (Nplus).rank)) (Nplus).Fiber
  letI : TopologicalSpace (TotalSpace Unit (Nminus).Fiber) :=
    modelTopology (EuclideanSpace ℂ (Fin (Nminus).rank)) (Nminus).Fiber
  (sums.cutoffFamily ε).toLinearMap.index

end KernelCutoffIndex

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

/-- The actual index of the designated common cutoff operator. -/
def associatedSphereSelectedCutoffIndex : ℤ :=
  letI : ChartedSpace (En × Er) Z := associatedSphereChartedSpace S
  letI : IsManifold 𝓘(ℝ, En × Er) ∞ Z := associatedSphereIsManifold S
  letI : CompactSpace Z := ⟨by
    have hcontrol : associatedControl G P Y Set.univ = Set.univ := by
      apply Set.eq_univ_of_forall
      intro z
      induction z using Quotient.inductionOn with
      | «h» w => exact ⟨w, ⟨Set.mem_univ w.1, Set.mem_univ w.2⟩, rfl⟩
    rw [← hcontrol]
    exact isCompact_associatedControl (S).toIsPrincipalBundle Set.univ isCompact_univ
      (fun _ _ ↦ Iff.rfl)⟩
  letI : T2Space Z := associatedBundle_t2Space («Y» := Y) (S).toIsPrincipalBundle
  letI : SecondCountableTopology Z :=
    ChartedSpace.secondCountable_of_sigmaCompact (En × Er) Z
  letI : MeasurableSpace Z := borel Z
  letI : BorelSpace Z := ⟨rfl⟩
  let s := associatedSpherePositiveSeed S μ hn hr u v
  let g := associatedSphereGreenSelection s
  let sums := associatedSphereNativeSums s g
  let coordinates := associatedSphereCoordinateWitness s g sums
  let kernel := associatedSphereKernelWitness s g sums
  associatedSphereKernelCutoffIndexAt s g sums
    (associatedSphereKernelParameter s g sums coordinates kernel)

end SelectedEqualities

end AtiyahSinger
