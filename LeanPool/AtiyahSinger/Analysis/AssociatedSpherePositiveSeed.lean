/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereIndexAuxiliary

/-!
# The common input seed of the associated-sphere index comparison

Choose representatives and a shared partition from the original base and fiber
input certificates. Later Green and cutoff constructions use this one seed.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

section SeedProduction

open Bundle ComplexBundle Set MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct


attribute [local instance] continuousSMul_orthogonalSphere
  continuousSMul_orthogonalSphereCotangent t2Space_cotangent locallyCompactSpace_cotangent
  lieGroup_orthogonalGroup associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  tensorTopology sumTopology isFiniteRank_tensor isFiniteRank_sum
  isFiniteRank_pullback isFiniteRank_associatedEquivariant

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
local notation "Sphere" => OrthogonalSphere r
local notation "Z" => AssociatedBundle G P Sphere
local notation "BaseCot" => CotangentTotalSpace (n := n) (M := B)
local notation "SphereCot" => CotangentTotalSpace (n := r) (M := Sphere)

variable (u : CompactSupportKZero (CotangentTotalSpace (n := n) (M := B)))
  (v : EquivariantSupportTripleKZero (Matrix.orthogonalGroup (Fin r) ℝ)
    (CotangentTotalSpace (n := r) (M := OrthogonalSphere r)))

variable {u v}

/-- Choose the common seed from the existing original-input and partition providers. -/
theorem nonempty_associatedSpherePositiveSeed (hn : 0 < n) (hr : 0 < r)
    (u : CompactSupportKZero BaseCot) (v : EquivariantSupportTripleKZero G SphereCot) :
    Nonempty (AssociatedSpherePositiveSeed S μ u v) := by
  classical
  -- Select the original classes before any Green, metric model or cutoff family is chosen.
  have hInputs := exists_associatedSphere_positiveIndexInputs
    (n := n) (r := r) (P := P) (B := B) (projection := projection) S μ hn hr u v
  -- Base representatives retain their original homogeneous class.
  obtain ⟨hBaseInputs, hFiberInputs⟩ := hInputs
  delta HasAssociatedSpherePositiveBaseInputs at hBaseInputs
  rcases hBaseInputs with ⟨E, E', p, hpi, hBaseCertificate⟩
  have hu := hBaseCertificate.1
  have hBaseLocalization := hBaseCertificate.2
  -- Keep the same localization and project its six compatibility certificates.
  rcases hBaseLocalization with ⟨gB, h, h', pfull, Rp, C, hLocalizationCertificate⟩
  have hptail := hLocalizationCertificate.1
  have hLocalizationTail₁ := hLocalizationCertificate.2
  have _hpfull := hLocalizationTail₁.1
  have hLocalizationTail₂ := hLocalizationTail₁.2
  have hCsum := hLocalizationTail₂.1
  have hLocalizationTail₃ := hLocalizationTail₂.2
  have _hCpr := hLocalizationTail₃.1
  have hLocalizationTail₄ := hLocalizationTail₃.2
  have hCell := hLocalizationTail₄.1
  have hLocalizationTail₅ := hLocalizationTail₄.2
  have hCA := hLocalizationTail₅.1
  have hPatchInputs := hLocalizationTail₅.2
  -- Retain the actual source indices, smooth cutoffs and original piece identities.
  rcases hPatchInputs with ⟨index, χ, ρ, hχ, hρ, hPatchCertificate⟩
  have hpieces := hPatchCertificate
  delta HasAssociatedSpherePositiveFiberInputs at hFiberInputs
  -- Use the same fiber bundles, actions and homogeneous class.
  rcases hFiberInputs with ⟨F, F', σ, σ', hσ, hσ', q, hqi, hqe, hFiberCertificate⟩
  have hv := hFiberCertificate.1
  have hInvariantInputs := hFiberCertificate.2
  -- Project invariance of the selected cotangent and Hermitian metrics.
  rcases hInvariantInputs with ⟨g, k, k', hInvariantCertificate⟩
  have hk := hInvariantCertificate.1
  have hInvariantTail₁ := hInvariantCertificate.2
  have hk' := hInvariantTail₁.1
  have hInvariantTail₂ := hInvariantTail₁.2
  have hlength := hInvariantTail₂.1
  have hFullSymbolInputs := hInvariantTail₂.2
  -- Retain the exact invariant full symbol and its homogeneous tail.
  rcases hFullSymbolInputs with ⟨qfull, hFullSymbolCertificate⟩
  have hqfixed := hFullSymbolCertificate.1
  have hFullSymbolTail₁ := hFullSymbolCertificate.2
  have hqtail := hFullSymbolTail₁.1
  have hFullSymbolTail₂ := hFullSymbolTail₁.2
  have hqfull := hFullSymbolTail₂.1
  have hOperatorInputs := hFullSymbolTail₂.2
  -- Restore the selected smooth measure before unpacking its actual operator.
  rcases hOperatorInputs with ⟨_RqNative, ν, hν, hQuantizedInputs⟩
  let := hν
  -- Project the same operator principal classes and full representation index.
  rcases hQuantizedInputs with ⟨Q, hQ, hQell, hQCertificate⟩
  have hνinv := hQCertificate.1
  have hQTail₁ := hQCertificate.2
  have hQpr := hQTail₁.1
  have hQTail₂ := hQTail₁.2
  have _hQreg := hQTail₂.1
  have hQindex := hQTail₂.2
  -- All original fields are now available; remove the temporary certificate hypotheses.
  clear hBaseCertificate hLocalizationCertificate hLocalizationTail₁ hLocalizationTail₂
    hLocalizationTail₃ hLocalizationTail₄ hLocalizationTail₅ hPatchCertificate hFiberCertificate
    hInvariantCertificate hInvariantTail₁ hInvariantTail₂ hFullSymbolCertificate
    hFullSymbolTail₁ hFullSymbolTail₂ hQCertificate hQTail₁ hQTail₂
  let := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := S.toIsPrincipalBundle
  -- A common native sphere partition serves both the Green energy and cutoff constructions.
  obtain ⟨L₀, Lother, eL, _iL, _hLchart, hLcutoff, _hLsupport⟩ :=
    exists_common_smoothBundlePresentation_subordinate
      (n := r) (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber
      (fun _ : Unit ↦ (Set.univ : Set Sphere)) (fun _ ↦ isOpen_univ)
      (fun _ ↦ ⟨(), Set.mem_univ _⟩)
  let sphereFrame₁ := fun j ↦ Lother.frame (eL j)
  have hsphereFrame₁ (j : Fin L₀.size) : MemTrivializationAtlas (sphereFrame₁ j) :=
    Lother.frame_mem_atlas (eL j)
  have hsphereSupport₁ (j : Fin L₀.size) :
      tsupport (L₀.cutoff j) ⊆ (sphereFrame₁ j).baseSet := by
    intro y hy
    exact (Lother.support_subset (eL j) (by rwa [hLcutoff])).2
  -- The actual common base frames are the same named selection used by the cutoff construction.
  have hcommon := exists_associatedSphere_common_base_partition
    (n := n) (r := r) (a := E.rank) (a' := E'.rank) S E.Fiber E'.Fiber
  let Bpres := hcommon.choose
  let frame' := hcommon.choose_spec.choose
  have hframe' := hcommon.choose_spec.choose_spec.choose
  have hsframe' := hcommon.choose_spec.choose_spec.choose_spec.choose
  let b := hcommon.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hb := hcommon.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hcommonData := hcommon.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    |>.choose_spec
  -- Store only these fixed geometric objects and their original certificates.
  -- Every later Green/native construction receives this one seed as an explicit parameter.
  exact ⟨{
    baseSource := E
    baseTarget := E'
    baseSymbol := p
    baseSymbol_elliptic := hpi
    baseClass_eq := hu
    baseCotangentMetric := gB
    baseSourceMetric := h
    baseTargetMetric := h'
    baseFullSymbol := pfull
    baseQuantization := Rp
    localization := C
    localization_elliptic := hCell
    localization_symbol_sum := hCsum
    baseSymbol_tail := hptail
    patchIndex := index
    inputCutoff := χ
    outputCutoff := ρ
    inputCutoff_smooth := hχ
    outputCutoff_smooth := hρ
    piece_origin := hpieces
    base_atlas_principal := hCA
    fiberSource := F
    fiberTarget := F'
    fiberAction := σ
    fiberTargetAction := σ'
    fiberAction_smooth := hσ
    fiberTargetAction_smooth := hσ'
    fiberSymbol := q
    fiberSymbol_elliptic := hqi
    fiberSymbol_equivariant := hqe
    fiberClass_eq := hv
    fiberCotangentMetric := g
    fiberSourceMetric := k
    fiberTargetMetric := k'
    fiberSourceMetric_invariant := hk
    fiberTargetMetric_invariant := hk'
    fiberLength_invariant := hlength
    fiberFullSymbol := qfull
    fiberFullSymbol_invariant := hqfixed
    fiberSymbol_tail := hqtail
    fiberFullSymbol_elliptic := hqfull
    fiberMeasure := ν
    fiberMeasure_smooth := hν
    fiberMeasure_invariant := hνinv
    fiberOperator := Q
    fiberOperator_equivariant := hQ
    fiberOperator_elliptic := hQell
    fiberOperator_principal := hQpr
    fiberOperator_index := hQindex
    sphereSourcePresentation := L₀
    sphereTargetFrame := sphereFrame₁
    sphereTargetFrame_mem := hsphereFrame₁
    sphereTargetFrame_support := hsphereSupport₁
    baseSourcePresentation := Bpres
    baseTargetFrame := frame'
    baseTargetFrame_mem := hframe'
    baseTargetFrame_support := hsframe'
    basePartitionCenter := b
    basePartition_subordinate := hb
    basePartition_sum := hcommonData.2 }⟩

/-- The designated common seed used by all positive-dimensional comparison stages. -/
def associatedSpherePositiveSeed (hn : 0 < n) (hr : 0 < r)
    (u : CompactSupportKZero BaseCot) (v : EquivariantSupportTripleKZero G SphereCot) :
    AssociatedSpherePositiveSeed S μ u v :=
  Classical.choice (nonempty_associatedSpherePositiveSeed S μ hn hr u v)

end SeedProduction

end AtiyahSinger
