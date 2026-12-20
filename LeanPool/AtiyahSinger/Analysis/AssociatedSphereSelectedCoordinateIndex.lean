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
# The selected cutoff index in its Sobolev coordinates

Public module ID: M0128.

This integer is the index of the designated cutoff in the specified order-one
source and order-zero target coordinates. The seed, Green selection, native
sums and parameter are shared with the original cutoff and kernel comparisons.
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

/-- The index of the designated cutoff in its selected forward Sobolev coordinates. -/
def associatedSphereSelectedCoordinateIndex : ℤ :=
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
  associatedSphereKernelCoordinateIndexAt s g sums coordinates
    (associatedSphereKernelParameter s g sums coordinates kernel)

end SelectedEqualities

end AtiyahSinger
