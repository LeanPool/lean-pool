/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereSelectedKernelIndex
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelWitness

/-!
# The Green kernel difference equals the coefficient index

Public module ID: M0122.

The two selected Green kernel dimensions compute the analytic index of the
base class acted on by the associated representation of the sphere equivariant
index. The proof specializes the coefficient certificate for the same Green pair.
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

/-- Fourth equality: the same Green pair gives the coefficient index of the original classes. -/
theorem associatedSphere_kernelIndex_eq_coefficientIndex :
    associatedSphereSelectedKernelIndex S μ hn hr u v =
      analyticIndexOfComponents μ
        (complexKZeroCompactSupportAction (cotangentProjection (n := n) (M := B))
          (associatedRepresentationKZero S.toIsPrincipalBundle
            (orthogonalSphereAnalyticIndex r v)) u) := by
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
  let Q := s.fiberOperator
  let hσ := s.fiberAction_smooth
  let hσ' := s.fiberTargetAction_smooth
  let hQ := s.fiberOperator_equivariant
  let hQell := s.fiberOperator_elliptic
  let C := s.localization
  let L := g.graded
  let La := g.gradedAdjoint
  classical
  change (Module.finrank ℂ (L).ker : ℤ) - Module.finrank ℂ (La).ker = _
  -- Specialize the general coefficient action certificate attached to this same Green pair.
  have hcoefficientAction := (g).graded_spec.2.2.2.2.2.2.2.2.2.2.2
  exact finrank_ker_sub_finrank_ker_eq_associatedSphere_coefficientIndex S μ u v
    E E' (s).baseSymbol (s).baseSymbol_elliptic (s).baseClass_eq
    ((Q).smoothEquivariantAnalyticIndex IG σ σ' hσ hσ' hQ hQell)
    (s).fiberOperator_index (g).graded (g).gradedAdjoint (s).baseCotangentMetric C
    (s).base_atlas_principal hcoefficientAction

end SelectedEqualities

end AtiyahSinger
